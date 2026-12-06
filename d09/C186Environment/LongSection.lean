module
public import C186Environment.ContactSections

@[expose] public section

/-! The long-mask conditioning sample keeps the owner’s original long
families and samples only the short masks independently. In this chart
each input layer has the original or mask-neutralized physical law. -/
noncomputable section
namespace C186Environment
open Set Finset MeasureTheory ProbabilityTheory C186AR C186AS C186AT C186AV C186BD C186Mixed C186DenseCost
open scoped Classical ENNReal C186AR C186AS
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4300000
local instance : Fact (Nat.Prime 2) := ⟨by decide⟩

section
variable {b₀ bstar ξ : ℝ} (b0 : 0<b₀) (b1 : b₀<1)
  (bs : bstar∈Icc (0:ℝ) 1) (hξ : 0≤ξ)

abbrev FullFillSample (b0 : 0<b₀) (b1 : b₀<1) (ξ : ℝ) :=
  BinaryLine×(MaskGrid b0 b1 ξ×PayloadGrid b0 b1 ξ)

def fullFillSampleLaw : Measure (FullFillSample b0 b1 ξ) :=
  (iid ℤ fairCoin).prod ((maskGridLaw b0 b1 bs hξ).prod (payloadGridLaw b0 b1 (ξ:=ξ)))

def longRemix (D : ℕ) (w : MaskGrid b0 b1 ξ×FullFillSample b0 b1 ξ) :
    CutWorld b0 b1 ξ :=
  joinLiteralGrid b0 b1 (w.2.1,(replaceShortMasks b0 b1 D (w.1,w.2.2.1),w.2.2.2))

theorem native_long_remix_original_law (D : ℕ) :
    MeasurePreserving (longRemix b0 b1 (ξ:=ξ) D)
      ((maskGridLaw b0 b1 bs hξ).prod (fullFillSampleLaw b0 b1 bs hξ))
      (cutWorldLaw b0 b1 bs hξ) := by
  let B := iid ℤ fairCoin
  let M := maskGridLaw b0 b1 bs hξ
  let P := payloadGridLaw b0 b1 (ξ:=ξ)
  have a : MeasurePreserving
      (fun w : MaskGrid b0 b1 ξ×(BinaryLine×(MaskGrid b0 b1 ξ×PayloadGrid b0 b1 ξ))=>
        (w.2.1,(w.1,w.2.2)))
      (M.prod (B.prod (M.prod P))) (B.prod (M.prod (M.prod P))) :=
    (measurePreserving_prodAssoc B M (M.prod P)).comp
      ((Measure.measurePreserving_swap (μ:=M) (ν:=B)).prod (MeasurePreserving.id (M.prod P)) |>.comp
        ((measurePreserving_prodAssoc M B (M.prod P)).symm MeasurableEquiv.prodAssoc))
  have b := (MeasurePreserving.id B).prod
    (((native_short_masks_resample b0 b1 bs hξ D).prod (MeasurePreserving.id P)).comp
      ((measurePreserving_prodAssoc M M P).symm MeasurableEquiv.prodAssoc))
  exact (native_full_raw_mask_payload_chart b0 b1 bs hξ).comp (b.comp a)

theorem native_long_remix_event (D : ℕ) (a : ℤ) (M : ℕ)
    (w : MaskGrid b0 b1 ξ×FullFillSample b0 b1 ξ) :
    longRemix b0 b1 D w∈Attached.longContact (ξ:=ξ) b0 b1 D a M ↔
      w.1∈nativeLongMaskEvent b0 b1 D a M :=
  native_long_contact_remix_iff b0 b1 D a M w.1 w.2.2.1 w.2.2.2 w.2.1

abbrev DenseRow (j : ℕ) := BinaryLine×(ℤ→Grain (denseWidth j))
abbrev SparseRow (k : ℕ×ℕ) :=
  MaskInput (sparseC b0 b1 ξ k)×(LeafPayloadField (sparseC b0 b1 ξ k).width×BinaryLine)

def denseRowLaw (j : ℕ) : Measure (DenseRow j) :=
  (iid ℤ (startCoin (denseTheta bs hξ j))).prod (iid ℤ (originalDensePayload j))

def sparseRowCutLaw (k : ℕ×ℕ) : Measure (SparseRow b0 b1 (ξ:=ξ) k) :=
  (nativeSparseMaskInputLaw (sparseC b0 b1 ξ k)).prod (sparseFillLaw b0 b1 k)

def denseSection (D : ℕ) (m : MaskGrid b0 b1 ξ) (j : ℕ) (x : DenseRow j) :
    MarkedLine := markDense (denseWidth j) (zipper (if D<denseWidth j then m.1 j else x.1,x.2))

def sparseSection (D : ℕ) (m : MaskGrid b0 b1 ξ) (k : ℕ×ℕ)
    (x : SparseRow b0 b1 (ξ:=ξ) k) : MarkedLine :=
  let C := sparseC b0 b1 ξ k
  if D<C.width then auxiliarySparse C (joinSparseInputs C (m.2 k,x.2.1),x.2.2)
  else renderSparse C (joinSparseInputs C (x.1,x.2.1))

theorem dense_section_measurable (D : ℕ) (m : MaskGrid b0 b1 ξ) (j : ℕ) :
    Measurable (denseSection b0 b1 D m j) := by
  apply (markDense_measurable _).comp
  apply zipper_measurable.comp
  by_cases h : D<denseWidth j
  · exact (show Measurable (fun x : DenseRow j=>(if D<denseWidth j then m.1 j else x.1)) by
      simp only [ite_eq_left h]; exact measurable_const).prodMk measurable_snd
  · exact (show Measurable (fun x : DenseRow j=>(if D<denseWidth j then m.1 j else x.1)) by
      simp only [ite_eq_right h]; exact measurable_fst).prodMk measurable_snd

theorem sparse_section_measurable (D : ℕ) (m : MaskGrid b0 b1 ξ) (k : ℕ×ℕ) :
    Measurable (sparseSection b0 b1 D m k) := by
  let C := sparseC b0 b1 ξ k
  have mj := (original_sparse_inputs_exact C (sparseUpper b0 b1 ξ k)
    (sparseLower b0 b1 ξ k)).measurable
  by_cases h : D<C.width
  · have e : sparseSection b0 b1 D m k =
      auxiliarySparse C ∘ (fun x=>(joinSparseInputs C (m.2 k,x.2.1),x.2.2)) := by
      funext x
      exact ite_eq_left h
    rw [e]
    exact (auxiliary_sparse_measurable C).comp
      ((mj.comp (measurable_const.prodMk (measurable_fst.comp measurable_snd))).prodMk
         (measurable_snd.comp measurable_snd))
  · have e : sparseSection b0 b1 D m k =
      renderSparse C ∘ (fun x=>joinSparseInputs C (x.1,x.2.1)) := by
      funext x
      exact ite_eq_right h
    rw [e]
    exact (renderSparse_measurable C).comp
      (mj.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))

theorem native_dense_rare_section_eight (D : ℕ) (m : MaskGrid b0 b1 ξ) (j : ℕ) :
    MarkWalsh8 ((denseRowLaw bs hξ j).map (denseSection b0 b1 D m j)) := by
  let Q := originalDensePayload j
  have fair := originalDensePayload_eight j
  by_cases h : D<denseWidth j
  · have e : denseSection b0 b1 D m j =
      frozenMaskPaint (S:=denseWidth j) (m.1 j) (fun _=>true) ∘ Prod.snd := by
      funext x
      unfold denseSection
      rw [ite_eq_left h]
      rfl
    rw [e,←Measure.map_map
      (frozen_mask_paint_measurable (m.1 j) (fun _=>true)) measurable_snd]
    unfold denseRowLaw
    rw [Measure.map_snd_prod,measure_univ,one_smul]
    exact frozen_mask_walsh Q fair (m.1 j) _
  · have e : denseSection b0 b1 D m j = markDense (denseWidth j) ∘ zipper := by
      funext x
      simp [denseSection,h]
    rw [e,←Measure.map_map (markDense_measurable _) zipper_measurable]
    unfold denseRowLaw
    rw [zipper_iid]
    exact native_dense_eight_marked _ _ Q fair

theorem native_sparse_rare_section_eight (D : ℕ) (m : MaskGrid b0 b1 ξ) (k : ℕ×ℕ) :
    MarkWalsh8 ((sparseRowCutLaw b0 b1 (ξ:=ξ) k).map (sparseSection b0 b1 D m k)) := by
  let C := sparseC b0 b1 ξ k
  let a := leafFields b0 b1 ξ k
  let bit := nativeBinaryRead (nativeDegree k.1) (native_degree_pos k.1)
  let L := iid ℤ ((sparseUpper b0 b1 ξ k).prod (sparseLower b0 b1 ξ k))
  let R := iid ℤ (startCoin (zeroBranch (nativeDegree k.1)))
  by_cases h : D<C.width
  · let F := frozenMaskPaint (bottomMark C (m.2 k).1) (frozenCode C (m.2 k)) ∘
      (payloadTape (S:=C.width))
    have mF : Measurable F := (frozen_mask_paint_measurable _ _).comp payload_tape_measurable
    have e : sparseSection b0 b1 D m k = (F ∘ Prod.swap) ∘ Prod.snd := by
      funext x
      unfold sparseSection
      rw [ite_eq_left h,frozen_paint_is_auxiliary]
      rfl
    rw [e,←Measure.map_map (mF.comp measurable_swap) measurable_snd]
    unfold sparseRowCutLaw sparseFillLaw
    rw [Measure.map_snd_prod,measure_univ,one_smul,←Measure.map_map mF measurable_swap]
    change MarkWalsh8 (((L.prod R).map Prod.swap).map F)
    rw [(Measure.measurePreserving_swap (μ:=L) (ν:=R)).map_eq]
    exact native_long_frozen_mask_eight a bit (nativeBinaryRead_nonzero _ _) _ _
  · let A := nativeSparseMaskInputLaw C
    let U := sparseUpper b0 b1 ξ k
    let V := sparseLower b0 b1 ξ k
    let chart := Prod.map (id : MaskInput C→MaskInput C)
      (Prod.fst : (LeafPayloadField C.width×BinaryLine)→LeafPayloadField C.width)
    have mChart : Measurable chart := measurable_id.prodMap measurable_fst
    have e : sparseSection b0 b1 D m k = (renderSparse C ∘ joinSparseInputs C) ∘ chart := by
      funext x
      unfold sparseSection
      rw [ite_eq_right h]
      rfl
    rw [e,←Measure.map_map ((renderSparse_measurable C).comp
      (original_sparse_inputs_exact C U V).measurable) mChart]
    change MarkWalsh8 (((A.prod (L.prod R)).map chart).map (renderSparse C ∘ joinSparseInputs C))
    unfold chart
    rw [←Measure.map_prod_map _ _ measurable_id measurable_fst,Measure.map_id,
      Measure.map_fst_prod,measure_univ,one_smul,
      ←Measure.map_map (renderSparse_measurable C) (original_sparse_inputs_exact C U V).measurable,
      (original_sparse_inputs_exact C U V).map_eq]
    have ca := (epsilon_spec b0 b1 (mixEta_nonneg ξ) (sourceIndex k.1) k.2).1
    have W := native_configs_width b0 b1 (mixEta_nonneg ξ) k.1 k.2
    have cal : flagP C.s=(C.delta:ℝ)/(C.width:ℝ)^3 := ca
    exact actual_sparse_eight_marked C (nativeDegree k.1) (native_degree_pos k.1) W
      bit (nativeBinaryRead_nonzero _ _) cal

end
end C186Environment
