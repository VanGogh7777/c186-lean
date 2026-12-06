module
public import ModelPreview

/-! Private renderer transfer only, not a provisionally accepted native law. No
    marked theorem or native model import. The carrier R is the historical root
    register cut; the geometry, calibrated width, and leaf laws are common. -/
@[expose] public section
noncomputable section
open MeasureTheory
open scoped Classical
namespace D09SparseRenderAudit
open D09Standalone.C186AR D09Standalone.C186AS
open scoped D09Standalone.C186AR D09Standalone.C186AS

variable {D : ℕ} (C : Config D)
variable {R : Shape D → Type}

abbrev LegacyWorld (R : Shape D → Type) (W : ℕ) :=
  Geometry × ((ℤ → (∀ c, R c)) × (ℤ → LeafSample W))

def worldMap (f : ∀ c, RootRegister C c → R c) (w : SparseWorld C) :
    LegacyWorld R C.width :=
  (w.1, (fun z c => f c (w.2.1 z c)), w.2.2)

def legacyReadTapeAt (reader : ∀ c, ℕ → R c → Bool) (t : ℤ → (∀ c, R c))
    (l : ℤ) (c : Shape D) (off : ℕ) : Bool :=
  reader c off (t l c)

def legacyAnchoredFlag (reader : ∀ c, ℕ → R c → Bool)
    (u : Geometry) (t : ℤ → (∀ c, R c)) (x : ℤ) : Bool :=
  match rootAt C u x with
  | none => false
  | some (l,r) => legacyReadTapeAt reader t l (shapeOf C.rates u l r) (offset x l)

def legacyCodeAt (reader : ∀ c, ℕ → R c → Bool) (w : LegacyWorld R C.width) (x : ℤ) :
    Bool :=
  legacyAnchoredFlag C reader w.1 w.2.1 x || (w.2.2 x).1

def legacyPayloadAt (reader : ∀ c, ℕ → R c → Bool)
    (w : LegacyWorld R C.width) (x : ℤ) (i : ℕ) : Bool :=
  valueAt (if legacyAnchoredFlag C reader w.1 w.2.1 x then (w.2.2 x).2.1 else (w.2.2 x).2.2) i

def legacyRender (reader : ∀ c, ℕ → R c → Bool)
    (w : LegacyWorld R C.width) (x : ℤ) : Option Bool :=
  paintZ C.width (bottomMark C w.1) (legacyCodeAt C reader w) (legacyPayloadAt C reader w) x

lemma anchoredFlag_pair (f : ∀ c, RootRegister C c → R c)
    (reader : ∀ c, ℕ → R c → Bool)
    (read_agree : ∀ c k t, reader c k (f c t) = readRegister C c k t)
    (u : Geometry) (t : RootField C) (x : ℤ) :
    legacyAnchoredFlag C reader u (fun z c => f c (t z c)) x = anchoredFlag C u t x := by
  cases h : rootAt C u x with
  | none => simp only [legacyAnchoredFlag, anchoredFlag, h]
  | some b =>
    rcases b with ⟨l, r⟩
    simpa only [legacyAnchoredFlag, anchoredFlag, h, legacyReadTapeAt, readTapeAt] using
      read_agree (shapeOf C.rates u l r) (offset x l) (t l (shapeOf C.rates u l r))

lemma render_pair (f : ∀ c, RootRegister C c → R c) (reader : ∀ c, ℕ → R c → Bool)
    (read_agree : ∀ c k t, reader c k (f c t) = readRegister C c k t) :
    legacyRender C reader ∘ worldMap C f = renderSparse C := by
  funext w x
  have hcode : legacyCodeAt C reader (worldMap C f w) = codeAt C w := by
    funext z
    simp only [legacyCodeAt, codeAt, worldMap, anchoredFlag_pair C f reader read_agree]
  have hp : legacyPayloadAt C reader (worldMap C f w) = payloadAt C w := by
    funext z i
    simp only [legacyPayloadAt, payloadAt, worldMap, anchoredFlag_pair C f reader read_agree]
  change paintZ C.width (bottomMark C w.1) (legacyCodeAt C reader (worldMap C f w))
    (legacyPayloadAt C reader (worldMap C f w)) x =
      paintZ C.width (bottomMark C w.1) (codeAt C w) (payloadAt C w) x
  rw [hcode, hp]

variable [∀ c, MeasurableSpace (R c)]

def legacyTapeLaw (μ : ∀ c, Measure (R c)) : Measure (∀ c, R c) :=
  Measure.infinitePi μ

def legacyRootsLaw (μ : ∀ c, Measure (R c)) : Measure (ℤ → (∀ c, R c)) :=
  Measure.infinitePi fun _ : ℤ => legacyTapeLaw μ

def legacyWorldLaw (μ : ∀ c, Measure (R c)) (φ : Measure (ℤ → LeafSample C.width)) :
    Measure (LegacyWorld R C.width) :=
  uniformLine.prod ((legacyRootsLaw μ).prod φ)

/-- The full marked-line measure transports, not just a per-site marginal.
    Only the exactly matching old register coordinates and reader are supplied;
    neither the conclusion nor equality of whole worlds is an input. -/
theorem markedLaw_transport (μ : ∀ c, Measure (R c))
    [∀ c, IsProbabilityMeasure (rootRegisterLaw C c)]
    (f : ∀ c, RootRegister C c → R c) (hf : ∀ c, Measurable (f c))
    (reg_law : ∀ c, (rootRegisterLaw C c).map (f c) = μ c)
    (reader : ∀ c, ℕ → R c → Bool)
    (read_agree : ∀ c k t, reader c k (f c t) = readRegister C c k t)
    (meas_old : Measurable (legacyRender C reader))
    (Q₁ Q₀ : Measure (Grain C.width)) [IsProbabilityMeasure Q₁] [IsProbabilityMeasure Q₀] :
    sparseLaw C Q₁ Q₀ =
      (legacyWorldLaw C μ (leafFieldLaw C Q₁ Q₀)).map (legacyRender C reader) := by
  let G : RootTape C → (∀ c, R c) := fun t c => f c (t c)
  have hG : Measurable G :=
    Measurable.of_eval fun c => (hf c).comp (measurable_pi_apply c)
  have tape_map : (rootTapeLaw C).map G = legacyTapeLaw μ := by
    unfold rootTapeLaw legacyTapeLaw G
    rw [Measure.infinitePi_map_pi _ hf]
    simp only [reg_law]
  let F : RootField C → (ℤ → (∀ c, R c)) := fun t z => G (t z)
  have hF : Measurable F :=
    Measurable.of_eval fun z => hG.comp (measurable_pi_apply z)
  have hn : IsProbabilityMeasure (rootTapeLaw C) := by unfold rootTapeLaw; infer_instance
  have _hnBySite : ∀ _z : ℤ, IsProbabilityMeasure (rootTapeLaw C) := fun _ => hn
  have roots_map : (tapedRoots C).map F = legacyRootsLaw μ := by
    unfold tapedRoots legacyRootsLaw F
    rw [Measure.infinitePi_map_pi _ (fun _ => hG)]
    simp only [tape_map]
  let φ := leafFieldLaw C Q₁ Q₀
  have : IsProbabilityMeasure φ := by unfold φ leafFieldLaw; infer_instance
  have : IsProbabilityMeasure (tapedRoots C) := by unfold tapedRoots; infer_instance
  have hPhi : Measurable (id : (ℤ → LeafSample C.width) → _) := measurable_id
  have hSplit : Measurable (Prod.map F (id : (ℤ → LeafSample C.width) → _)) := hF.prodMap hPhi
  have hwDef : worldMap C f = Prod.map id (Prod.map F id) := rfl
  have hw : Measurable (worldMap C f) := hwDef ▸ measurable_id.prodMap hSplit
  have world_map : (sparseWorldLaw C Q₁ Q₀).map (worldMap C f) = legacyWorldLaw C μ φ := by
    unfold sparseWorldLaw innovationLaw legacyWorldLaw
    change (uniformLine.prod ((tapedRoots C).prod φ)).map (worldMap C f) = _
    rw [hwDef, ← Measure.map_prod_map _ _ measurable_id hSplit,
      ← Measure.map_prod_map _ _ hF hPhi, Measure.map_id, Measure.map_id, roots_map]
  unfold sparseLaw
  rw [← world_map, Measure.map_map meas_old hw, render_pair C f reader read_agree]

#print axioms render_pair
#print axioms markedLaw_transport
end D09SparseRenderAudit
end
end
