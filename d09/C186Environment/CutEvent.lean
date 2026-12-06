module
public import C186Environment.Chronology

@[expose] public section

/-! Actual padded finite windows, charging only altered source layers.
The rare-contact and branch-replacement events are deliberately different. -/
noncomputable section
namespace C186Environment
open Set Finset MeasureTheory ProbabilityTheory C186AR C186AS C186AT C186AV C186BD C186Mixed C186DenseCost
open scoped Classical ENNReal C186AR C186AS
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3900000

namespace Attached
variable {b₀ bstar ξ : ℝ} (b0 : 0<b₀) (b1 : b₀<1)
  (bs : bstar∈Icc (0:ℝ) 1) (hξ : 0≤ξ)

def actualWindowMismatch (D : ℕ) (a : ℤ) (M : ℕ) : Set (CutWorld b0 b1 ξ) :=
  {w | ∃ i : Fin M, materialCut b0 b1 ξ D true w (a+(i.val:ℤ)) ≠
    materialCut b0 b1 ξ D false w (a+(i.val:ℤ))}

def changedSource (D : ℕ) (a : ℤ) (M : ℕ) (k : ℕ×ℕ) : Set (CutWorld b0 b1 ξ) :=
  if k.2∈positiveDepths (originalDepth k.1) ∧ D<(sparseC b0 b1 ξ k).width then
    (fun w=>w.2.2 k) ⁻¹' prefixMismatch (sparseC b0 b1 ξ k) a M
  else ∅

def denseContact (D : ℕ) (a : ℤ) (M j : ℕ) : Set (CutWorld b0 b1 ξ) :=
  if D<denseWidth j then
    (fun w=>markDense (denseWidth j) (w.2.1 j)) ⁻¹' windowHit a M
  else ∅

def sparseContact (D : ℕ) (a : ℤ) (M : ℕ) (k : ℕ×ℕ) : Set (CutWorld b0 b1 ξ) :=
  if k.2∈positiveDepths (originalDepth k.1) ∧ D<(sparseC b0 b1 ξ k).width then
    (fun w=>renderSparse (sparseC b0 b1 ξ k) (w.2.2 k).1) ⁻¹' windowHit a M
  else ∅

def longContact (D : ℕ) (a : ℤ) (M : ℕ) : Set (CutWorld b0 b1 ξ) :=
  (⋃ j : ℕ,denseContact (ξ:=ξ) b0 b1 D a M j) ∪
    (⋃ k : ℕ×ℕ,sparseContact (ξ:=ξ) b0 b1 D a M k)

private theorem scale_agree {depth : ℕ} {d : MarkedLine} {s t : ℕ→MarkedLine} {x : ℤ}
    (h : ∀ R∈positiveDepths depth,s R x=t R x) :
    scaleMerge depth (d,s) x=scaleMerge depth (d,t) x := by
  induction depth with
  | zero => rfl
  | succ n ih =>
    have prior (k) (hk : k∈positiveDepths n) : k∈positiveDepths (n+1) := by
      unfold positiveDepths at *
      exact Finset.map_subset_map.mpr ((Finset.range_mono (Nat.le_succ n))) hk
    have next : n+1∈positiveDepths (n+1) := by
      apply Finset.mem_map.mpr
      exact ⟨n,Finset.mem_range.mpr (Nat.lt_succ_self n),rfl⟩
    simp only [scaleMerge,mergeMark,mergeMarkAt]
    rw [ih (fun k hk=>h k (prior k hk)),h _ next]

private theorem settled_agree {u v : StackWorld} {x : ℤ} (base : u.1 x=v.1 x)
    (layers : ∀ j,u.2 j x=v.2 j x) : settled u x=settled v x := by
  have E (n : ℕ) : stagePaint n u x=stagePaint n v x := by
    induction n with
    | zero => exact base
    | succ n ih => simp only [stagePaint,ih,layers]
  simp only [settled,E]

theorem native_window_mismatch_sources (D : ℕ) (a : ℤ) (M : ℕ) :
    actualWindowMismatch (ξ:=ξ) b0 b1 D a M ⊆ ⋃ k : ℕ×ℕ,changedSource (ξ:=ξ) b0 b1 D a M k := by
  intro w hw
  by_contra h
  obtain ⟨i,hi⟩:=hw
  apply hi
  unfold materialCut
  refine settled_agree
    (u:=splitGroup originalDepth (cutCharts b0 b1 ξ D true w))
    (v:=splitGroup originalDepth (cutCharts b0 b1 ξ D false w))
    (x:=a+(i.val:ℤ)) rfl ?_
  intro j
  apply scale_agree
  intro R hR
  let k := (j,R)
  let C := sparseC b0 b1 ξ k
  by_cases d : D<C.width
  · have z : w∉changedSource (ξ:=ξ) b0 b1 D a M k := fun H=>h (Set.mem_iUnion.mpr ⟨k,H⟩)
    have no : w.2.2 k∉prefixMismatch C a M := by
      simpa [changedSource,k,C,hR,d] using z
    have same : auxiliarySparse C (w.2.2 k) (a+(i.val:ℤ))=
        renderSparse C (w.2.2 k).1 (a+(i.val:ℤ)) :=
      not_ne_iff.mp (fun bad=>no ⟨i,bad⟩)
    simpa [cutCharts,markCutSparse,C,k,d] using same
  · simp [cutCharts,markCutSparse,C,k,d]

private theorem tape_marginal (k : ℕ×ℕ) :
    (cutWorldLaw b0 b1 bs hξ).map (fun w=>w.2.2 k)=fixedCutLayer b0 b1 ξ k := by
  let A := Measure.infinitePi (fun j=>dTapeLaw bs hξ originalDensePayload j)
  let B := Measure.infinitePi (fixedCutLayer b0 b1 ξ)
  change ((iid ℤ fairCoin).prod (A.prod B)).map
    (((fun v : ∀ k : ℕ×ℕ,SparseCutWorld (sparseC b0 b1 ξ k)=>v k) ∘ Prod.snd) ∘ Prod.snd)=_
  rw [←Measure.map_map ((measurable_pi_apply k).comp measurable_snd) measurable_snd,
    Measure.map_snd_prod,measure_univ,one_smul,←Measure.map_map (measurable_pi_apply k) measurable_snd,
    Measure.map_snd_prod,measure_univ,one_smul]
  exact Measure.infinitePi_map_eval _ _

private theorem literal_branch_calibration (k : ℕ×ℕ) :
    flagP (sparseC b0 b1 ξ k).s=(sparseC b0 b1 ξ k).delta*(zeroBranch (nativeDegree k.1):ℝ) := by
  have W := native_configs_width b0 b1 (mixEta_nonneg ξ) k.1 k.2
  rw [zero_branch_rate (native_degree_pos _) W]
  have h := (epsilon_spec b0 b1 (mixEta_nonneg ξ) (sourceIndex k.1) k.2).1
  change flagP (sparseC b0 b1 ξ k).s= (sparseC b0 b1 ξ k).delta*(1/((sparseC b0 b1 ξ k).width:ℝ)^3)
  simpa only [sparseC,nativeConfigs,protoConfigs,originalConfig,mul_one_div] using h

/-- Cost on the actual original mixed chronology, before short/long
integration. The sum is over native emission spans, not parent cell spans. -/
theorem native_material_same_mask_mismatch_bound (D : ℕ) (a : ℤ) (M : ℕ) :
    cutWorldLaw b0 b1 bs hξ (actualWindowMismatch (ξ:=ξ) b0 b1 D a M) ≤
      ∑' k : ℕ×ℕ,
        if k.2∈positiveDepths (originalDepth k.1) ∧ D<(sparseC b0 b1 ξ k).width then
          ENNReal.ofReal (2*((sparseC b0 b1 ξ k).delta:ℝ)*
            (zeroBranch (nativeDegree k.1):ℝ)*(1+((M-1:ℕ):ℝ)/(sparseC b0 b1 ξ k).width))
        else 0 := by
  let μ := cutWorldLaw b0 b1 bs hξ
  refine (measure_mono (native_window_mismatch_sources (ξ:=ξ) b0 b1 D a M)).trans
    ((measure_iUnion_le (μ:=μ) _).trans ?_)
  refine tsum_le_tsum (fun k=>?_)
  by_cases ok : k.2∈positiveDepths (originalDepth k.1) ∧ D<(sparseC b0 b1 ξ k).width
  · have proj : Measurable (fun w : CutWorld b0 b1 ξ=>w.2.2 k) :=
      (measurable_pi_apply k).comp (measurable_snd.comp measurable_snd)
    rw [changedSource,ite_eq_left ok,ite_eq_left ok,
      ←Measure.map_apply (μ:=μ) proj (prefix_mismatch_measurable _ _ _)]
    dsimp only [μ]
    rw [tape_marginal b0 b1 bs hξ]
    rw [←ENNReal.ofReal_toReal (measure_ne_top _ _)]
    exact ENNReal.ofReal_le_ofReal
      (native_sparse_prefix_mismatch_bound _ _ _ _ (literal_branch_calibration b0 b1 k) a M)
  · simp [changedSource,ok]

private theorem changed_is_long_contact (D : ℕ) (a : ℤ) (M : ℕ) (k : ℕ×ℕ) :
    changedSource (ξ:=ξ) b0 b1 D a M k ⊆ sparseContact (ξ:=ξ) b0 b1 D a M k := by
  intro w hw
  by_cases h : k.2∈positiveDepths (originalDepth k.1) ∧ D<(sparseC b0 b1 ξ k).width
  · rw [sparseContact,ite_eq_left h]
    rw [changedSource,ite_eq_left h] at hw
    obtain ⟨i,ne⟩:=hw
    refine ⟨i,fun empty=>?_⟩
    apply ne
    have H := auxiliary_sparse_same_mask (sparseC b0 b1 ξ k) (w.2.2 k) (a+(i.val:ℤ))
    rw [show renderSparse (sparseC b0 b1 ξ k) (w.2.2 k).1 (a+(i.val:ℤ))=none from empty] at H ⊢
    cases x : auxiliarySparse (sparseC b0 b1 ξ k) (w.2.2 k) (a+(i.val:ℤ)) with
    | none => rfl
    | some b => simp [x] at H
  · simp [changedSource,h] at hw

/-- Off long contact the old and auxiliary fields literally agree on
the whole observed window, not merely in probability or in moments. -/
theorem native_window_equal_off_long_contact (D : ℕ) (a : ℤ) (M : ℕ)
    (w : CutWorld b0 b1 ξ) (off : w∉longContact (ξ:=ξ) b0 b1 D a M) :
    view a M (materialCut b0 b1 ξ D true w) =
      view a M (materialCut b0 b1 ξ D false w) := by
  funext i
  by_contra neq
  have bad : w∈actualWindowMismatch (ξ:=ξ) b0 b1 D a M := ⟨i,neq⟩
  obtain ⟨k,kb⟩ := Set.mem_iUnion.mp (native_window_mismatch_sources b0 b1 D a M bad)
  exact off (Or.inr (Set.mem_iUnion.mpr ⟨k,changed_is_long_contact b0 b1 D a M k kb⟩))


private theorem dense_tape_marginal (j : ℕ) :
    (cutWorldLaw b0 b1 bs hξ).map (fun w=>w.2.1 j)=dTapeLaw bs hξ originalDensePayload j := by
  let A := Measure.infinitePi (fun j=>dTapeLaw bs hξ originalDensePayload j)
  let B := Measure.infinitePi (fixedCutLayer b0 b1 ξ)
  change ((iid ℤ fairCoin).prod (A.prod B)).map
    (((fun v : ∀ j,DenseTape j=>v j) ∘ Prod.fst) ∘ Prod.snd)=_
  rw [←Measure.map_map ((measurable_pi_apply j).comp measurable_fst) measurable_snd,
    Measure.map_snd_prod,measure_univ,one_smul,←Measure.map_map (measurable_pi_apply j) measurable_fst,
    Measure.map_fst_prod,measure_univ,one_smul]
  exact Measure.infinitePi_map_eval _ _

theorem native_long_contact_budget (D : ℕ) (a : ℤ) (M : ℕ) :
    cutWorldLaw b0 b1 bs hξ (longContact (ξ:=ξ) b0 b1 D a M) ≤
      (∑' j : ℕ, if D<denseWidth j then (denseSchedule bs hξ originalDensePayload j).risk M else 0) +
      (∑' k : ℕ×ℕ, if k.2∈positiveDepths (originalDepth k.1) ∧ D<(sparseC b0 b1 ξ k).width
        then (literalSparse b0 b1 ξ k.1 k.2).risk M else 0) := by
  let μ := cutWorldLaw b0 b1 bs hξ
  have H (j : ℕ) : μ (denseContact (ξ:=ξ) b0 b1 D a M j) ≤
      if D<denseWidth j then (denseSchedule bs hξ originalDensePayload j).risk M else 0 := by
    by_cases p : D<denseWidth j
    · have f : Measurable (fun w : CutWorld b0 b1 ξ=>w.2.1 j) :=
        (measurable_pi_apply j).comp (measurable_fst.comp measurable_snd)
      rw [denseContact,ite_eq_left p,ite_eq_left p]
      change μ ((fun w : CutWorld b0 b1 ξ=>w.2.1 j) ⁻¹'
        (markDense (denseWidth j) ⁻¹' windowHit a M)) ≤ _
      rw [←Measure.map_apply f ((markDense_measurable _) (windowHit_measurable _ _))]
      dsimp only [μ]
      rw [dense_tape_marginal b0 b1 bs hξ,
        ←Measure.map_apply (markDense_measurable _) (windowHit_measurable _ _)]
      exact (denseSchedule bs hξ originalDensePayload j).touch a M
    · simp [denseContact,p]
  have K (k : ℕ×ℕ) : μ (sparseContact (ξ:=ξ) b0 b1 D a M k) ≤
      if k.2∈positiveDepths (originalDepth k.1) ∧ D<(sparseC b0 b1 ξ k).width
        then (literalSparse b0 b1 ξ k.1 k.2).risk M else 0 := by
    by_cases p : k.2∈positiveDepths (originalDepth k.1) ∧ D<(sparseC b0 b1 ξ k).width
    · let C := sparseC b0 b1 ξ k
      let f := fun w : CutWorld b0 b1 ξ=>w.2.2 k
      have mf : Measurable f :=
        (measurable_pi_apply k).comp (measurable_snd.comp measurable_snd)
      rw [sparseContact,ite_eq_left p,ite_eq_left p]
      change μ (f ⁻¹' (Prod.fst ⁻¹' (renderSparse C ⁻¹' windowHit a M)))≤_
      rw [←Measure.map_apply mf (measurable_fst ((renderSparse_measurable _)
        (windowHit_measurable _ _)))]
      dsimp only [μ,f]
      rw [tape_marginal b0 b1 bs hξ,
        ←Measure.map_apply measurable_fst ((renderSparse_measurable _)
        (windowHit_measurable _ _))]
      unfold fixedCutLayer sparseCutLaw
      rw [Measure.map_fst_prod,measure_univ,one_smul,
        ←Measure.map_apply (renderSparse_measurable _) (windowHit_measurable _ _)]
      exact (literalSparse b0 b1 ξ k.1 k.2).touch a M
    · simp [sparseContact,p]
  exact (measure_union_le _ _).trans (add_le_add
    ((measure_iUnion_le _).trans (tsum_le_tsum H))
    ((measure_iUnion_le _).trans (tsum_le_tsum K)))

end Attached
end C186Environment
