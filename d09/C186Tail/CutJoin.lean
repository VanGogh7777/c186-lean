module
public import C186Tail.RowTail
public import C186Tail.ShortGroups
public import C186DenseCost.DensePhysical

@[expose] public section

/-! Coupling and sections for the native environmental event on exactly
the padded count word. Full mask mixtures are retained throughout. -/
noncomputable section
namespace C186Tail
open Classical Finset MeasureTheory C186AR C186AT C186AS C186DenseCost C186Environment
open scoped ENNReal C186AR C186AS
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000

def supportsPad (a : ℤ) (M : ℕ) (S : Set BinaryLine) : Prop :=
  ∀ y z,C186AR.view a M y=C186AR.view a M z→(y∈S↔z∈S)

def completion (a : ℤ) (M : ℕ) (w : Fin M→Bool) (x : ℤ) : Bool :=
  if h : (x-a).toNat<M then w ⟨(x-a).toNat,h⟩ else false

private theorem completion_matches (a : ℤ) (M : ℕ) (x : BinaryLine) :
    C186AR.view a M (completion a M (C186AR.view a M x))=C186AR.view a M x := by
  funext i
  unfold C186AR.view completion
  have c : (a+(i.val:ℤ)-a).toNat=i.val := by rw [add_sub_cancel_left]; simp
  rw [dite_eq_left (c.symm ▸ i.isLt)]
  change x (a+((a+(i.val:ℤ)-a).toNat:ℤ))=x (a+(i.val:ℤ))
  rw [c]

theorem pad_event_measurable {a : ℤ} {M : ℕ} {S : Set BinaryLine}
    (lim : supportsPad a M S) : MeasurableSet S := by
  let T : Set (Fin M→Bool) := completion a M ⁻¹' S
  have m : MeasurableSet T := (Set.toFinite T).measurableSet
  have e : S=(C186AR.view a M)⁻¹'T := by
    ext y
    exact lim y (completion a M (C186AR.view a M y)) (completion_matches a M y).symm
  rw [e]
  exact C186AR.view_measurable a M m

theorem one_scale_pad_support (a : ℤ) (N k : ℕ) (t s : ℝ) (U : Finset ℕ)
    (hk : k∈C186Pivot.scales N) :
    supportsPad a (4*N) (manyBad a N k t s U) := by
  intro y z agree
  have e : badLabels a N k t y=badLabels a N k t z := by
    ext b
    by_cases bH : b∈starts N k
    · rw [badLabels,badLabels,Finset.mem_filter,Finset.mem_filter]
      rw [local_word_is_actual_padded_label bH hk a y,local_word_is_actual_padded_label bH hk a z,agree]
    · simp [badLabels,bH]
  change s*(U.card:ℝ)<((U∩badLabels a N k t y).card:ℝ) ↔
    s*(U.card:ℝ)<((U∩badLabels a N k t z).card:ℝ)
  rw [e]

theorem full_scale_is_manyBad {a : ℤ} {N k : ℕ} {t s : ℝ} (s0 : 0≤s) :
    {y | s<badFraction a N k t y}=manyBad a N k t s (starts N k) := by
  ext y
  let V := starts N k
  let Y := badLabels a N k t y
  have sy : Y⊆V := Finset.filter_subset _ _
  have E : V∩Y=Y := Finset.inter_eq_right.mpr sy
  change s < (Y.card:ℝ)/(V.card:ℝ) ↔ s*(V.card:ℝ)<((V∩Y).card:ℝ)
  rw [E]
  by_cases v : V.card=0
  · have m := Finset.card_le_card sy
    have z : Y.card=0 := by omega
    simp [v,z,not_lt.mpr s0]
  · exact lt_div_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero v)

theorem all_middle_bad_event {a : ℤ} {N : ℕ} {lo hi t s : ℝ} (s0 : 0≤s) :
    {y | s<nativeB a N lo hi t y}=
      ⋃ k∈middleScales N lo hi t,manyBad a N k t s (starts N k) := by
  ext y
  simp only [Set.mem_iUnion,Set.mem_ofPred_eq,nativeB_excess s0]
  refine exists_congr (fun k=>?_ )
  have E := Set.ext_iff.mp (full_scale_is_manyBad (a:=a) (N:=N) (k:=k) (t:=t) s0) y
  simp only [Set.mem_ofPred_eq] at E
  constructor
  · exact fun h=>⟨h.1,E.mp h.2⟩
  · rintro ⟨h1,h2⟩
    exact ⟨h1,E.mpr h2⟩

section
variable {b₀ bstar ξ : ℝ} (b0 : 0<b₀) (b1 : b₀<1)
  (bs : bstar∈Set.Icc (0:ℝ) 1) (hξ : 0≤ξ)

include bs hξ in
/-- The conditional auxiliary on the entire native long-contact event
is exactly eight-site fair, without any structural assumption on the
unneutralized field given that event. -/
theorem native_rare_auxiliary_law (D : ℕ) (a : ℤ) (M : ℕ) :
    let ν := cutWorldLaw b0 b1 bs hξ
    let E := Attached.longContact (ξ:=ξ) b0 b1 D a M
    let Y := materialCut b0 b1 ξ D true
    ∃ μ : Measure BinaryLine,IsProbabilityMeasure μ ∧ C186AJ.FairK μ 8 ∧
      ∀ S : Set BinaryLine,MeasurableSet S→ν (E∩Y⁻¹'S)=ν E*μ S := by
  let ν := cutWorldLaw b0 b1 bs hξ
  let E := Attached.longContact (ξ:=ξ) b0 b1 D a M
  let Y := materialCut b0 b1 ξ D true
  have Yme : Measurable Y := material_cut_measurable b0 b1 ξ D true
  by_cases empty : ν E=0
  · refine ⟨C186AJ.fairIID,inferInstance,C186AJ.iid_fairK _,?_⟩
    intro S _
    rw [empty,zero_mul]
    exact le_antisymm ((measure_mono Set.inter_subset_left).trans_eq empty) zero_le
  let μ := (ν E)⁻¹ • ((ν.restrict E).map Y)
  have scale (S : Set BinaryLine) (me : MeasurableSet S) :
      μ S=(ν E)⁻¹*ν (E∩Y⁻¹'S) := by
    unfold μ
    rw [smul_apply,smul_eq_mul,Measure.map_apply Yme me,Measure.restrict_apply (Yme me),Set.inter_comm]
  have finite : ν E≠⊤ := measure_ne_top _ _
  have one : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    rw [scale _ MeasurableSet.univ,Set.preimage_univ,Set.inter_univ,ENNReal.inv_mul_cancel empty finite]
  refine ⟨μ,one,?_,?_⟩
  · intro s v h8
    rw [scale _ (MeasurableSet.pi s.countable_toSet (fun _ _=>measurableSet_singleton _))]
    rw [native_long_contact_joint_cylinder b0 b1 bs hξ D a M s v h8,←mul_assoc,
      ENNReal.inv_mul_cancel empty finite,one_mul]
  · intro S m
    rw [scale S m,←mul_assoc,ENNReal.mul_inv_cancel empty finite,one_mul]

theorem cut_old_off_mask_iff {D M : ℕ} {a : ℤ} (m : MaskGrid b0 b1 ξ) (w : FrozenFill b0 b1 ξ) :
    frozenOldWorld b0 b1 m w∉Attached.longContact (ξ:=ξ) b0 b1 D a M ↔
      m∉nativeLongMaskEvent b0 b1 D a M := by
  apply not_congr
  unfold nativeLongMaskEvent frozenOldWorld
  exact native_long_contact_depends_only_long_masks b0 b1 D a M m m w.2 _ w.1 _
    (fun _ _=>rfl) (fun _ _=>rfl)

include bs hξ in
theorem off_section_integrate {D M : ℕ} {a : ℤ} {S : Set BinaryLine}
    (ms : MeasurableSet S) (s : ℝ≥0∞)
    (bound : ∀ m,m∉nativeLongMaskEvent b0 b1 D a M→
      frozenFillLaw b0 b1 (ξ:=ξ) ((oldFill b0 b1 D m)⁻¹'S)≤s) :
    cutWorldLaw b0 b1 bs hξ ((Attached.longContact (ξ:=ξ) b0 b1 D a M)ᶜ∩
      (materialCut b0 b1 ξ D false)⁻¹'S)≤s := by
  let V := maskGridLaw b0 b1 bs hξ
  let F := frozenFillLaw b0 b1 (ξ:=ξ)
  let E := Attached.longContact (ξ:=ξ) b0 b1 D a M
  let B := Eᶜ∩(materialCut b0 b1 ξ D false)⁻¹'S
  let C (w : MaskGrid b0 b1 ξ×FrozenFill b0 b1 ξ) := frozenOldWorld b0 b1 w.1 w.2
  have me : MeasurableSet E := raw_long_contact_measurable _ _ _ _ _
  have mB : MeasurableSet B := me.compl.inter ((material_cut_measurable _ _ _ _ _) ms)
  let G := native_full_frozen_chart b0 b1 bs hξ
  have mg : Measurable C := G.measurable
  change cutWorldLaw b0 b1 bs hξ B≤s
  rw [←G.map_eq,Measure.map_apply mg mB,Measure.prod_apply (mg mB)]
  calc
    _ ≤ ∫⁻ m, s ∂V := by
      apply lintegral_mono
      intro m
      change F (Prod.mk m⁻¹'(C⁻¹'B))≤s
      by_cases h : m∈nativeLongMaskEvent b0 b1 D a M
      · have e : Prod.mk m⁻¹'(C⁻¹'B)=∅ := by
          ext w
          have q := cut_old_off_mask_iff b0 b1 (D:=D) (M:=M) (a:=a) m w
          exact ⟨fun k=>(q.1 k.1 h).elim,False.elim⟩
        rw [e,measure_empty]
        exact zero_le
      · have e : Prod.mk m⁻¹'(C⁻¹'B)=(oldFill b0 b1 D m)⁻¹'S := by
          ext w
          have q := (cut_old_off_mask_iff b0 b1 (D:=D) (M:=M) (a:=a) m w).2 h
          exact ⟨fun k=>k.2,fun k=>⟨q,k⟩⟩
        rw [e]
        exact bound m h
    _ = _ := by simp [V]

include bs in
/-- Exact quantitative decomposition on the unchanged fixed Q-star.
The mismatch applies to real grid events, because their complete
padded readout word is retained. -/
theorem original_environment_cut_bound (ξ1 : 1≤ξ) {D M : ℕ} {a : ℤ} {S : Set BinaryLine}
    (within : supportsPad a M S) (rare short : ℝ≥0∞)
    (rareBound : ∀ μ : Measure BinaryLine,[IsProbabilityMeasure μ]→C186AJ.FairK μ 8→μ S≤rare)
    (shortBound : ∀ m,m∉nativeLongMaskEvent b0 b1 D a M→
      frozenFillLaw b0 b1 (ξ:=ξ) ((oldFill b0 b1 D m)⁻¹'S)≤short) :
    let P := cutWorldLaw b0 b1 bs (zero_le_one.trans ξ1)
    denseMixedMaterial b0 b1 ξ1 bs S≤
      P (Attached.actualWindowMismatch (ξ:=ξ) b0 b1 D a M)+
        P (Attached.longContact (ξ:=ξ) b0 b1 D a M)*rare+short := by
  let ξ0 : 0≤ξ := zero_le_one.trans ξ1
  let P := cutWorldLaw b0 b1 bs ξ0
  let F := materialCut b0 b1 ξ D false
  let G := materialCut b0 b1 ξ D true
  let B := Attached.actualWindowMismatch (ξ:=ξ) b0 b1 D a M
  let E := Attached.longContact (ξ:=ξ) b0 b1 D a M
  have ms : MeasurableSet S := pad_event_measurable within
  have f : Measurable F := material_cut_measurable _ _ _ _ _
  obtain ⟨R,pr,fair,law⟩ := native_rare_auxiliary_law b0 b1 bs ξ0 D a M
  let : IsProbabilityMeasure R := pr
  have room : F⁻¹'S⊆(B∪(E∩G⁻¹'S))∪(Eᶜ∩F⁻¹'S) := by
    intro w wF
    by_cases hE : w∈E
    · left
      by_cases bad : w∈B
      · exact Or.inl bad
      · right
        refine ⟨hE,(within (F w) (G w) ?_).1 wF⟩
        funext i
        by_contra ne
        exact bad ⟨i,Ne.symm ne⟩
    · exact Or.inr ⟨hE,wF⟩
  dsimp only
  rw [←native_environment_original_marginal b0 b1 ξ1 bs D,Measure.map_apply f ms]
  change P (F⁻¹'S)≤P B+P E*rare+short
  apply (measure_mono room).trans
  apply (measure_union_le _ _).trans
  apply add_le_add
  · apply (measure_union_le _ _).trans
    apply add_le_add le_rfl
    change cutWorldLaw b0 b1 bs ξ0 (_∩_⁻¹'S)≤_
    rw [law S ms]
    have HR := rareBound R fair
    gcongr
  · exact off_section_integrate b0 b1 bs ξ0 ms short shortBound

end
end C186Tail
