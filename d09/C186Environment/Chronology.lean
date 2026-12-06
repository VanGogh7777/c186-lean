module
public import C186Environment.Section
public import C186Mixed.NativeProduct
public import C186DenseCost.DensePhysical

@[expose] public section

/-! The coupled windows use the same literal fixed material and render
in its checked chronological order. No new independent-material law
can be substituted for the original marginal. -/
noncomputable section
namespace C186Environment
open Set Finset MeasureTheory ProbabilityTheory C186AR C186AS C186AT C186AV C186BD C186Mixed C186DenseCost
open scoped Classical ENNReal C186AR C186AS
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

abbrev CutWorld {b₀ : ℝ} (b0 : 0<b₀) (b1 : b₀<1) (ξ : ℝ) :=
  BinaryLine × ((∀ j, DenseTape j) ×
    (∀ k : ℕ×ℕ, SparseCutWorld (sparseC b0 b1 ξ k)))

abbrev fixedCutLayer {b₀ : ℝ} (b0 : 0<b₀) (b1 : b₀<1) (ξ : ℝ) (k : ℕ×ℕ) :=
  sparseCutLaw (sparseC b0 b1 ξ k) (zeroBranch (nativeDegree k.1))
    (sparseUpper b0 b1 ξ k) (sparseLower b0 b1 ξ k)

def cutWorldLaw {b₀ bstar ξ : ℝ} (b0 : 0<b₀) (b1 : b₀<1)
    (bs : bstar∈Icc (0:ℝ) 1) (hξ : 0≤ξ) : Measure (CutWorld b0 b1 ξ) :=
  (iid ℤ fairCoin).prod
    ((Measure.infinitePi (fun j=>dTapeLaw bs hξ originalDensePayload j)).prod
     (Measure.infinitePi (fixedCutLayer b0 b1 ξ)))

instance cutWorldLaw_prob {b₀ bstar ξ : ℝ} (b0 : 0<b₀) (b1 : b₀<1)
    (bs : bstar∈Icc (0:ℝ) 1) (hξ : 0≤ξ) :
    IsProbabilityMeasure (cutWorldLaw b0 b1 bs hξ) := by unfold cutWorldLaw; infer_instance

def markCutSparse {R : ℕ} (C : Config R) (D : ℕ) (aux : Bool) (w : SparseCutWorld C) :
    MarkedLine :=
  if aux ∧ D<C.width then auxiliarySparse C w else renderSparse C w.1

theorem mark_cut_sparse_measurable {R : ℕ} (C : Config R) (D : ℕ) (aux : Bool) :
    Measurable (markCutSparse C D aux) := by
  by_cases q : aux ∧ D<C.width
  · have e : markCutSparse C D aux=auxiliarySparse C := funext fun x=>ite_eq_left q
    rw [e]
    exact auxiliary_sparse_measurable C
  · have e : markCutSparse C D aux=renderSparse C ∘ Prod.fst :=
      funext fun x=>ite_eq_right q
    rw [e]
    exact (renderSparse_measurable C).comp measurable_fst

theorem mark_cut_sparse_same_mask {R : ℕ} (C : Config R) (D : ℕ)
    (w : SparseCutWorld C) (x : ℤ) :
    (markCutSparse C D true w x).isSome=(markCutSparse C D false w x).isSome := by
  by_cases h : D<C.width
  · simpa [markCutSparse,h] using auxiliary_sparse_same_mask C w x
  · simp [markCutSparse,h]

def cutCharts {b₀ : ℝ} (b0 : 0<b₀) (b1 : b₀<1) (ξ : ℝ) (D : ℕ) (aux : Bool)
    (w : CutWorld b0 b1 ξ) : StackWorld×SparseSequence :=
  ((w.1,fun j=>markDense (denseWidth j) (w.2.1 j)),
    fun k=>markCutSparse (sparseC b0 b1 ξ k) D aux (w.2.2 k))

theorem cut_charts_measurable {b₀ : ℝ} (b0 : 0<b₀) (b1 : b₀<1) (ξ : ℝ)
    (D : ℕ) (aux : Bool) : Measurable (cutCharts b0 b1 ξ D aux) := by
  have md : Measurable (fun (v : ∀ j,DenseTape j) j=>markDense (denseWidth j) (v j)) :=
    Measurable.of_eval fun j=>(markDense_measurable _).comp (measurable_pi_apply j)
  have ms : Measurable (fun (v : ∀ k : ℕ×ℕ,SparseCutWorld (sparseC b0 b1 ξ k)) k =>
      markCutSparse (sparseC b0 b1 ξ k) D aux (v k)) :=
    Measurable.of_eval fun k=>(mark_cut_sparse_measurable _ _ _).comp (measurable_pi_apply k)
  exact (measurable_fst.prodMk (md.comp (measurable_fst.comp measurable_snd))).prodMk
    (ms.comp (measurable_snd.comp measurable_snd))

private theorem cut_sparse_old_law {b₀ : ℝ} (b0 : 0<b₀) (b1 : b₀<1) (ξ : ℝ)
    (D : ℕ) (k : ℕ×ℕ) :
    (fixedCutLayer b0 b1 ξ k).map (markCutSparse (sparseC b0 b1 ξ k) D false) =
      (literalSparse b0 b1 ξ k.1 k.2).law := by
  let C := sparseC b0 b1 ξ k
  have eq : markCutSparse C D false=renderSparse C ∘ Prod.fst := by
    funext w
    simp [markCutSparse]
  rw [eq,←Measure.map_map (renderSparse_measurable _) measurable_fst]
  unfold fixedCutLayer sparseCutLaw
  rw [Measure.map_fst_prod,measure_univ,one_smul]
  rfl

private theorem old_charts_exact {b₀ bstar ξ : ℝ} (b0 : 0<b₀) (b1 : b₀<1)
    (bs : bstar∈Icc (0:ℝ) 1) (hξ : 0≤ξ) (D : ℕ) :
    (cutWorldLaw b0 b1 bs hξ).map (cutCharts b0 b1 ξ D false) =
      (stackLaw (denseSchedule bs hξ originalDensePayload)).prod
        (sparseGridLaw (literalSparse b0 b1 ξ)) := by
  let μ := iid ℤ fairCoin
  let A := Measure.infinitePi (fun j=>dTapeLaw bs hξ originalDensePayload j)
  let B := Measure.infinitePi (fixedCutLayer b0 b1 ξ)
  let d := fun (v : ∀ j, DenseTape j) j => markDense (denseWidth j) (v j)
  let s := fun (v : ∀ k : ℕ×ℕ,SparseCutWorld (sparseC b0 b1 ξ k)) k=>
    markCutSparse (sparseC b0 b1 ξ k) D false (v k)
  have md : Measurable d := Measurable.of_eval fun j=>
    (markDense_measurable _).comp (measurable_pi_apply j)
  have ms : Measurable s := Measurable.of_eval fun k=>
    (mark_cut_sparse_measurable _ _ _).comp (measurable_pi_apply k)
  let e : (BinaryLine×(ℕ→MarkedLine))×SparseSequence ≃ᵐ
      BinaryLine×((ℕ→MarkedLine)×SparseSequence) := MeasurableEquiv.prodAssoc
  have t : cutCharts b0 b1 ξ D false = e.symm ∘ Prod.map id (Prod.map d s) := rfl
  change (μ.prod (A.prod B)).map (cutCharts b0 b1 ξ D false)=_
  rw [t,←Measure.map_map e.symm.measurable (measurable_id.prodMap (md.prodMap ms)),
    ←Measure.map_prod_map _ _ measurable_id (md.prodMap ms),Measure.map_id,
    ←Measure.map_prod_map _ _ md ms,
    show A.map d=Measure.infinitePi (fun j=>(denseSchedule bs hξ originalDensePayload j).law) by
      unfold A d
      rw [Measure.infinitePi_map_pi _ (fun j=>markDense_measurable _)]
      rfl,
    show B.map s=sparseGridLaw (literalSparse b0 b1 ξ) by
      unfold B s sparseGridLaw
      rw [Measure.infinitePi_map_pi _ (fun k=>mark_cut_sparse_measurable _ _ _)]
      simp_rw [cut_sparse_old_law]]
  exact (measurePreserving_prodAssoc _ _ _).symm.map_eq

def materialCut {b₀ : ℝ} (b0 : 0<b₀) (b1 : b₀<1) (ξ : ℝ) (D : ℕ) (aux : Bool)
    (w : CutWorld b0 b1 ξ) : BinaryLine :=
  settled (splitGroup originalDepth (cutCharts b0 b1 ξ D aux w))

theorem material_cut_measurable {b₀ : ℝ} (b0 : 0<b₀) (b1 : b₀<1) (ξ : ℝ)
    (D : ℕ) (aux : Bool) : Measurable (materialCut b0 b1 ξ D aux) :=
  settled_measurable.comp ((splitGroup_measurable _).comp
    (cut_charts_measurable b0 b1 ξ D aux))

private theorem material_eta_congr {b₀ bstar ξ η η₂ : ℝ} (b0 : 0<b₀) (b1 : b₀<1)
    (hη : 0≤η) (hη₂ : 0≤η₂) (bs : bstar∈Icc (0:ℝ) 1) (hξ : 0≤ξ)
    (same : η=η₂) :
    nativeMaterial b0 b1 hη bs hξ originalDensePayload =
      nativeMaterial b0 b1 hη₂ bs hξ originalDensePayload := by
  subst η₂
  rfl

/-- Old marginal of the exact coupled construction is the same fixed
Q-star used by the three native spectral lower-probability arms. -/
theorem native_environment_original_marginal {b₀ bstar ξ : ℝ} (b0 : 0<b₀) (b1 : b₀<1)
    (ξ1 : 1≤ξ) (bs : bstar∈Icc (0:ℝ) 1) (D : ℕ) :
    (cutWorldLaw b0 b1 bs (zero_le_one.trans ξ1)).map (materialCut b0 b1 ξ D false) =
      denseMixedMaterial b0 b1 ξ1 bs := by
  unfold materialCut
  change (cutWorldLaw _ _ _ _).map (settled ∘ splitGroup originalDepth ∘
    cutCharts b0 b1 ξ D false)=_
  rw [←Measure.map_map settled_measurable
    ((splitGroup_measurable _).comp (cut_charts_measurable _ _ _ _ _)),
    ←Measure.map_map (splitGroup_measurable _) (cut_charts_measurable _ _ _ _ _),
    old_charts_exact,split_group_law]
  change nativeMaterial b0 b1 (mixEta_nonneg ξ) bs (zero_le_one.trans ξ1) originalDensePayload = _
  unfold denseMixedMaterial
  exact material_eta_congr b0 b1 (mixEta_nonneg ξ) (zero_le_one.trans ξ1) bs
    (zero_le_one.trans ξ1) (max_eq_right ξ1)


theorem native_cut_old_grouped_law {b₀ bstar ξ : ℝ} (b0 : 0<b₀) (b1 : b₀<1)
    (bs : bstar∈Icc (0:ℝ) 1) (hξ : 0≤ξ) (D : ℕ) :
    MeasurePreserving (splitGroup originalDepth ∘ cutCharts b0 b1 ξ D false)
      (cutWorldLaw b0 b1 bs hξ)
      (stackLaw (mixedSchedule originalDepth (denseSchedule bs hξ originalDensePayload)
        (literalSparse b0 b1 ξ))) := by
  have m := cut_charts_measurable b0 b1 ξ D false
  refine ⟨(splitGroup_measurable _).comp m,?_⟩
  rw [←Measure.map_map (splitGroup_measurable _) m,old_charts_exact,split_group_law]

end C186Environment
