module
public import C186Environment.LongSection

@[expose] public section

/-! Fold the C186 long-mask section in the existing physical order.
This specialization lets the resulting mark measures be nonstationary
after conditioning on physical geometry. -/
noncomputable section
namespace C186Environment
open Set Finset MeasureTheory ProbabilityTheory C186AR C186AS C186AT C186AV C186BD C186Mixed C186DenseCost
open scoped Classical ENNReal C186AR C186AS
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000

private theorem section_merge_walsh (P Q : Measure MarkedLine)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hp : MarkWalsh8 P) (hq : MarkWalsh8 Q) :
    MarkWalsh8 ((P.prod Q).map mergeMark) := by
  intro s ne hs
  rw [integral_map mergeMark_measurable.aemeasurable (maskedWalsh_measurable s).aestronglyMeasurable]
  have it : Integrable (fun w=>maskedWalsh s (mergeMark w)) (P.prod Q) := by
    apply Integrable.of_bound (C:=1) ((maskedWalsh_measurable s).comp
      mergeMark_measurable).aestronglyMeasurable
    exact ae_of_all _ (fun w=>by
      change ‖maskedWalsh s (mergeMark w)‖ ≤ 1
      rw [Real.norm_eq_abs,maskedWalsh,Finset.abs_prod]
      simpa using Finset.prod_le_prod₀ (s:=s)
        (f:=fun x=>|markSign (mergeMark w x)|) (g:=fun _=>1)
        (fun _ _=>abs_nonneg _) (fun x _=>markSign_abs (mergeMark w x)))
  rw [integral_prod_symm _ it]
  simp_rw [masked_merge_integrate_old P hp s hs]
  exact hq s ne hs

def scaleSectionLaw (d : Measure MarkedLine) (s : ℕ→Measure MarkedLine) (n : ℕ) :=
  ((d.prod (Measure.infinitePi s)).map (scaleMerge n))

instance scale_section_prob (d : Measure MarkedLine) (s : ℕ→Measure MarkedLine)
    [IsProbabilityMeasure d] [∀ j,IsProbabilityMeasure (s j)] (n : ℕ) :
    IsProbabilityMeasure (scaleSectionLaw d s n) :=
  (Measure.isProbabilityMeasure_map_iff (scaleMerge_measurable n).aemeasurable).2 inferInstance

theorem scale_section_walsh (d : Measure MarkedLine) (s : ℕ→Measure MarkedLine)
    [IsProbabilityMeasure d] [∀ j,IsProbabilityMeasure (s j)]
    (hd : MarkWalsh8 d) (hs : ∀ R,MarkWalsh8 (s R)) (n : ℕ) :
    MarkWalsh8 (scaleSectionLaw d s n) := by
  induction n with
  | zero =>
    change MarkWalsh8 ((d.prod (Measure.infinitePi s)).map Prod.fst)
    rw [Measure.map_fst_prod,measure_univ,one_smul]
    exact hd
  | succ n ih =>
    let Q := Measure.infinitePi s
    let V := s (n+1)
    let adjust (w : (MarkedLine×(ℕ→MarkedLine))×MarkedLine) :=
      (w.1.1,Function.update w.1.2 (n+1) w.2)
    let upd (w : MarkedLine×(ℕ→MarkedLine)) := Function.update w.2 (n+1) w.1
    have mu : Measurable upd := measurable_update'.comp (measurable_snd.prodMk measurable_fst)
    have hpres : MeasurePreserving adjust ((d.prod Q).prod V) (d.prod Q) := by
      have e : (V.prod Q).map upd=Q := by
        simpa [upd,V,Q] using independent_update_pi s (n+1) V
      have mp : MeasurePreserving (Prod.map id upd) (d.prod (V.prod Q)) (d.prod Q) :=
        (MeasurePreserving.id d).prod ⟨mu,e⟩
      exact mp.comp (assoc_swap_inner d Q V)
    have lit : scaleMerge (n+1) ∘ adjust = mergeMark ∘ Prod.map (scaleMerge n) id := by
      funext w
      unfold Function.comp adjust scaleMerge Prod.map
      simp only [Function.update_self,id_eq]
      rw [scaleMerge_congr_past n w.1.1 _ w.1.2
        (fun k hk=>Function.update_of_ne (by omega) _ _)]
    change MarkWalsh8 ((d.prod Q).map (scaleMerge (n+1)))
    rw [←hpres.map_eq,Measure.map_map (scaleMerge_measurable _) hpres.measurable,lit,
      ←Measure.map_map mergeMark_measurable ((scaleMerge_measurable _).prodMap measurable_id),
      ←Measure.map_prod_map _ _ (scaleMerge_measurable _) measurable_id,Measure.map_id]
    exact section_merge_walsh (scaleSectionLaw d s n) V ih (hs (n+1))

def groupedSectionLaw (depth : ℕ→ℕ) (d : ℕ→Measure MarkedLine)
    (s : (ℕ×ℕ)→Measure MarkedLine) (j : ℕ) :=
  scaleSectionLaw (d j) (fun R=>s (j,R)) (depth j)

theorem grouped_section_map (depth : ℕ→ℕ) (d : ℕ→Measure MarkedLine)
    (s : (ℕ×ℕ)→Measure MarkedLine)
    [∀ j,IsProbabilityMeasure (d j)] [∀ k,IsProbabilityMeasure (s k)] :
    (((iid ℤ fairCoin).prod (Measure.infinitePi d)).prod (Measure.infinitePi s)).map
      (splitGroup depth) = finiteSectionWorld (groupedSectionLaw depth d s) := by
  let P := iid ℤ fairCoin
  let Q := Measure.infinitePi d
  let V := Measure.infinitePi s
  let B := Measure.infinitePi (fun j=>Measure.infinitePi (fun R=>s (j,R)))
  let curry := MeasurableEquiv.curry ℕ ℕ MarkedLine
  have c : V.map curry=B := by
    exact Measure.infinitePi_map_curry (fun j R=>s (j,R))
  let G := fun w : (ℕ→MarkedLine)×SparseSequence=>rowZip (w.1,curry w.2)
  have mG : Measurable G := rowZip_measurable.comp (measurable_id.prodMap curry.measurable)
  have z : (Q.prod V).map G=Measure.infinitePi
      (fun j=>(d j).prod (Measure.infinitePi (fun R=>s (j,R)))) := by
    change (Q.prod V).map (rowZip ∘ Prod.map id curry)=_
    rw [←Measure.map_map rowZip_measurable (measurable_id.prodMap curry.measurable),
      ←Measure.map_prod_map _ _ measurable_id curry.measurable,Measure.map_id,c]
    exact row_zip_law d (fun j=>Measure.infinitePi (fun R=>s (j,R)))
  let F := fun y : ℕ→MarkedLine×(ℕ→MarkedLine)=>fun j=>scaleMerge (depth j) (y j)
  have mF : Measurable F := Measurable.of_eval fun j=>
    (scaleMerge_measurable (depth j)).comp (measurable_pi_apply j)
  let e := (MeasurableEquiv.prodAssoc :
    ((BinaryLine×(ℕ→MarkedLine))×SparseSequence) ≃ᵐ _)
  have w : splitGroup depth=(Prod.map id F) ∘ (Prod.map id G) ∘ e := rfl
  change ((P.prod Q).prod V).map (splitGroup depth)=P.prod
    (Measure.infinitePi (groupedSectionLaw depth d s))
  rw [w,←Measure.map_map (measurable_id.prodMap mF) ((measurable_id.prodMap mG).comp e.measurable),
    ←Measure.map_map (measurable_id.prodMap mG) e.measurable,
    (measurePreserving_prodAssoc P Q V).map_eq,
    ←Measure.map_prod_map _ _ measurable_id mG,Measure.map_id,z,
    ←Measure.map_prod_map _ _ measurable_id mF,Measure.map_id]
  congr 1
  unfold F
  rw [Measure.infinitePi_map_pi _ (fun j=>scaleMerge_measurable (depth j))]
  rfl


section Literal
variable {b₀ bstar ξ : ℝ} (b0 : 0<b₀) (b1 : b₀<1)
  (bs : bstar∈Icc (0:ℝ) 1) (hξ : 0≤ξ)

def remixedStack (D : ℕ) (m : MaskGrid b0 b1 ξ) (w : FullFillSample b0 b1 ξ) : StackWorld :=
  splitGroup originalDepth (cutCharts b0 b1 ξ D true (longRemix b0 b1 D (m,w)))

def denseSectionLaw (D : ℕ) (m : MaskGrid b0 b1 ξ) (j : ℕ) :=
  (denseRowLaw bs hξ j).map (denseSection b0 b1 D m j)

def sparseSectionLaw (D : ℕ) (m : MaskGrid b0 b1 ξ) (k : ℕ×ℕ) :=
  (sparseRowCutLaw b0 b1 (ξ:=ξ) k).map (sparseSection b0 b1 D m k)

instance dense_section_prob (D : ℕ) (m : MaskGrid b0 b1 ξ) (j : ℕ) :
    IsProbabilityMeasure (denseSectionLaw b0 b1 bs hξ D m j) := by
  have it : IsProbabilityMeasure (denseRowLaw bs hξ j) := by unfold denseRowLaw; infer_instance
  exact (Measure.isProbabilityMeasure_map_iff
    (dense_section_measurable b0 b1 D m j).aemeasurable).2 it

instance sparse_section_prob (D : ℕ) (m : MaskGrid b0 b1 ξ) (k : ℕ×ℕ) :
    IsProbabilityMeasure (sparseSectionLaw b0 b1 D m k) := by
  have it : IsProbabilityMeasure (sparseRowCutLaw b0 b1 (ξ:=ξ) k) := by
    unfold sparseRowCutLaw
    infer_instance
  exact (Measure.isProbabilityMeasure_map_iff
    (sparse_section_measurable b0 b1 D m k).aemeasurable).2 it

def remixedLayerLaws (D : ℕ) (m : MaskGrid b0 b1 ξ) : ℕ→Measure MarkedLine :=
  groupedSectionLaw originalDepth (denseSectionLaw b0 b1 bs hξ D m) (sparseSectionLaw b0 b1 D m)

instance remixed_layer_prob (D : ℕ) (m : MaskGrid b0 b1 ξ) (j : ℕ) :
    IsProbabilityMeasure (remixedLayerLaws b0 b1 bs hξ D m j) := by
  unfold remixedLayerLaws groupedSectionLaw
  infer_instance

theorem native_fixed_outer_layer_walsh (D : ℕ) (m : MaskGrid b0 b1 ξ) (j : ℕ) :
    MarkWalsh8 (remixedLayerLaws b0 b1 bs hξ D m j) := by
  apply scale_section_walsh
  · exact native_dense_rare_section_eight b0 b1 bs hξ D m j
  · exact fun k=>native_sparse_rare_section_eight b0 b1 D m (j,k)

private def fixedOuterCharts (D : ℕ) (m : MaskGrid b0 b1 ξ)
    (w : FullFillSample b0 b1 ξ) : StackWorld×SparseSequence :=
  ((w.1,fun j=>denseSection b0 b1 D m j (w.2.1.1 j,w.2.2.1 j)),
    fun k=>sparseSection b0 b1 D m k (w.2.1.2 k,w.2.2.2 k))

private theorem fixed_outer_charts_literal (D : ℕ) (m : MaskGrid b0 b1 ξ) :
    fixedOuterCharts b0 b1 D m = cutCharts b0 b1 ξ D true ∘
      (fun w=>longRemix b0 b1 D (m,w)) := by
  funext w
  apply Prod.ext
  · apply Prod.ext
    · rfl
    · funext j
      rfl
  · funext k
    let C := sparseC b0 b1 ξ k
    by_cases p : D<C.width <;>
      simp [fixedOuterCharts,cutCharts,longRemix,joinLiteralGrid,markCutSparse,
        sparseSection,replaceShortMasks,C,p]

theorem native_fixed_outer_chronology_law (D : ℕ) (m : MaskGrid b0 b1 ξ) :
    MeasurePreserving (remixedStack b0 b1 D m) (fullFillSampleLaw b0 b1 bs hξ)
      (finiteSectionWorld (remixedLayerLaws b0 b1 bs hξ D m)) := by
  let B := iid ℤ fairCoin
  let _ (j : ℕ) : IsProbabilityMeasure (denseRowLaw bs hξ j) := by
    unfold denseRowLaw
    infer_instance
  let _ (k : ℕ×ℕ) : IsProbabilityMeasure (sparseRowCutLaw b0 b1 (ξ:=ξ) k) := by
    unfold sparseRowCutLaw
    infer_instance
  let dm := Measure.infinitePi (denseRowLaw bs hξ)
  let sm := Measure.infinitePi (sparseRowCutLaw b0 b1 (ξ:=ξ))
  let d := fun (w : ∀ j,DenseRow j) j=>denseSection b0 b1 D m j (w j)
  let s := fun (w : ∀ k,SparseRow b0 b1 (ξ:=ξ) k) k=>sparseSection b0 b1 D m k (w k)
  have md : Measurable d := Measurable.of_eval fun j=>
    (dense_section_measurable b0 b1 D m j).comp (measurable_pi_apply j)
  have ms : Measurable s := Measurable.of_eval fun k=>
    (sparse_section_measurable b0 b1 D m k).comp (measurable_pi_apply k)
  have a := (MeasurePreserving.id B).prod (native_raw_section_rows_exact b0 b1 bs hξ)
  have b : MeasurePreserving (Prod.map (@id BinaryLine) (Prod.map d s))
      (B.prod (dm.prod sm))
      (B.prod ((Measure.infinitePi (denseSectionLaw b0 b1 bs hξ D m)).prod
        (Measure.infinitePi (sparseSectionLaw b0 b1 D m)))) := by
    apply (MeasurePreserving.id B).prod
    apply MeasurePreserving.prod
    · exact ⟨md,Measure.infinitePi_map_pi _ (fun j=>dense_section_measurable b0 b1 D m j)⟩
    · exact ⟨ms,Measure.infinitePi_map_pi _ (fun k=>sparse_section_measurable b0 b1 D m k)⟩
  have c := (measurePreserving_prodAssoc B (Measure.infinitePi (denseSectionLaw b0 b1 bs hξ D m))
      (Measure.infinitePi (sparseSectionLaw b0 b1 D m))).symm MeasurableEquiv.prodAssoc
  have e : MeasurePreserving (fixedOuterCharts b0 b1 D m) (fullFillSampleLaw b0 b1 bs hξ)
      ((B.prod (Measure.infinitePi (denseSectionLaw b0 b1 bs hξ D m))).prod
        (Measure.infinitePi (sparseSectionLaw b0 b1 D m))) := c.comp (b.comp a)
  have Z :
      MeasurePreserving (splitGroup originalDepth)
        ((B.prod (Measure.infinitePi (denseSectionLaw b0 b1 bs hξ D m))).prod
          (Measure.infinitePi (sparseSectionLaw b0 b1 D m)))
        (finiteSectionWorld (remixedLayerLaws b0 b1 bs hξ D m)) :=
    ⟨splitGroup_measurable _,
      grouped_section_map originalDepth (denseSectionLaw b0 b1 bs hξ D m)
       (sparseSectionLaw b0 b1 D m)⟩
  have t : remixedStack b0 b1 D m=splitGroup originalDepth ∘ fixedOuterCharts b0 b1 D m := by
    rw [fixed_outer_charts_literal]
    rfl
  rw [t]
  exact Z.comp e

end Literal

end C186Environment
