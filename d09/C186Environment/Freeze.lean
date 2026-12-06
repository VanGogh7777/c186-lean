module
public import C186Environment.ShortSupport

@[expose] public section

/-! Actual raw sparse tape disintegration as a product joining the
unchanged geometry/register/extra-coin mask to independent payloads.
This is an exact pushforward of the original tape, not a new law. -/
noncomputable section
namespace C186Environment
open Set Finset MeasureTheory ProbabilityTheory C186AR C186AS C186AT
open scoped Classical ENNReal C186AR C186AS
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3400000

abbrev MaskInput (C : Config D) := Geometry×(RootField C×BinaryLine)
abbrev LeafPayloadField (S : ℕ) := ℤ→Grain S×Grain S

def nativeSparseMaskInputLaw (C : Config D) : Measure (MaskInput C) :=
  uniformLine.prod ((tapedRoots C).prod (iid ℤ (startCoin (extraRate C))))

instance native_sparse_mask_prob (C : Config D) :
    IsProbabilityMeasure (nativeSparseMaskInputLaw C) := by
  unfold nativeSparseMaskInputLaw
  infer_instance

def joinSparseInputs (C : Config D) (z : MaskInput C×LeafPayloadField C.width) :
    SparseWorld C :=
  (z.1.1,(z.1.2.1,zipper (z.1.2.2,z.2)))

/-- Root flags, original code-selection coins and geometry are genuinely
independent of both payload tapes; conditioning does not charge an
assumed relationship between the neighboring flags. -/
theorem original_sparse_inputs_exact (C : Config D) (Q₁ Q₀ : Measure (Grain C.width))
    [IsProbabilityMeasure Q₁] [IsProbabilityMeasure Q₀] :
    MeasurePreserving (joinSparseInputs C)
      ((nativeSparseMaskInputLaw C).prod (iid ℤ (Q₁.prod Q₀))) (sparseWorldLaw C Q₁ Q₀) := by
  let G := uniformLine
  let R := tapedRoots C
  let E := iid ℤ (startCoin (extraRate C))
  let P := iid ℤ (Q₁.prod Q₀)
  let Pz : Measure (LeafField C) := leafFieldLaw C Q₁ Q₀
  have Z : MeasurePreserving zipper (E.prod P) Pz :=
    ⟨zipper_measurable,zipper_iid _ _⟩
  let e₁ : ((Geometry×(RootField C×BinaryLine))×LeafPayloadField C.width) ≃ᵐ
      Geometry×((RootField C×BinaryLine)×LeafPayloadField C.width) := MeasurableEquiv.prodAssoc
  let e₂ : ((RootField C×BinaryLine)×LeafPayloadField C.width) ≃ᵐ
      RootField C×(BinaryLine×LeafPayloadField C.width) := MeasurableEquiv.prodAssoc
  have a : MeasurePreserving e₁ ((G.prod (R.prod E)).prod P) (G.prod ((R.prod E).prod P)) :=
    measurePreserving_prodAssoc G (R.prod E) P
  have b : MeasurePreserving (Prod.map id e₂) (G.prod ((R.prod E).prod P))
      (G.prod (R.prod (E.prod P))) := by
    exact (MeasurePreserving.id G).prod (measurePreserving_prodAssoc R E P)
  have c : MeasurePreserving (Prod.map id (Prod.map id zipper)) (G.prod (R.prod (E.prod P)))
      (G.prod (R.prod Pz)) := (MeasurePreserving.id G).prod ((MeasurePreserving.id R).prod Z)
  exact c.comp (b.comp a)

def frozenFlag (C : Config D) (m : MaskInput C) (k : ℤ) : Bool :=
  anchoredFlag C m.1 m.2.1 k

def frozenCode (C : Config D) (m : MaskInput C) (k : ℤ) : Bool :=
  frozenFlag C m k || m.2.2 k

theorem frozen_paint_is_original (C : Config D) (m : MaskInput C)
    (w : LeafPayloadField C.width) :
    renderSparse C (joinSparseInputs C (m,w)) =
      frozenMaskPaint (bottomMark C m.1) (frozenCode C m) (oldPayloadTape (frozenFlag C m) w) := rfl

theorem frozen_paint_is_auxiliary (C : Config D) (m : MaskInput C)
    (w : LeafPayloadField C.width) (z : BinaryLine) :
    auxiliarySparse C (joinSparseInputs C (m,w),z) =
      frozenMaskPaint (bottomMark C m.1) (frozenCode C m) (payloadTape (z,w)) := rfl

theorem frozen_sparse_original_section {D : ℕ} (C : Config D) (m : MaskInput C)
    (Q₁ Q₀ : Measure (Grain C.width))
    [IsProbabilityMeasure Q₁] [IsProbabilityMeasure Q₀] :
    (iid ℤ (Q₁.prod Q₀)).map (fun w=>renderSparse C (joinSparseInputs C (m,w))) =
      (shortTapeLaw (frozenFlag C m) Q₁ Q₀).map
        (frozenMaskPaint (bottomMark C m.1) (frozenCode C m)) := by
  have meas : Measurable (oldPayloadTape (S:=C.width) (frozenFlag C m)) :=
    Measurable.of_eval fun k=>(measurable_of_finite (choosePayload (frozenFlag C m k))).comp
      (measurable_pi_apply k)
  rw [←native_frozen_short_payload_law,Measure.map_map
    (frozen_mask_paint_measurable _ _) meas]
  rfl

end C186Environment
