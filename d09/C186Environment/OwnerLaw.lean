module
public import C186Environment.Short

@[expose] public section

/-! Conditional on literal raw masks, the physical payloads (one tape
per distinct actual source) are independent. Coordinates *within* a
leaf retain its two-branch code law, not an independent bit proxy. -/
noncomputable section
namespace C186Environment
open Set Finset MeasureTheory MeasurableSpace ProbabilityTheory C186AR C186AS C186AT C186AV C186BD C186Mixed C186DenseCost
open scoped Classical ENNReal C186AR C186AS
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000

private theorem native_pi_sum_join {I J X : Type*} [MeasurableSpace X]
    (A : I⊕J→Measure X) [∀ i,IsProbabilityMeasure (A i)] :
    MeasurePreserving (MeasurableEquiv.sumPiEquivProdPi (fun _ : I⊕J=>X)).symm
      ((Measure.infinitePi (fun i=>A (.inl i))).prod (Measure.infinitePi (fun j=>A (.inr j))))
      (Measure.infinitePi A) := by
  let e := (MeasurableEquiv.sumPiEquivProdPi (fun _ : I⊕J=>X)).symm
  refine ⟨e.measurable,?_⟩
  apply Measure.eq_infinitePi
  intro s t ht
  have h (i : I) (hi : i∈s.toLeft) : MeasurableSet (t (.inl i)) :=
    ht (.inl i)
  have k (j : J) (hj : j∈s.toRight) : MeasurableSet (t (.inr j)) :=
    ht (.inr j)
  have pre :
      e ⁻¹' ((s:Set (I⊕J)).pi t) =
        ((s.toLeft:Set I).pi (fun i=>t (.inl i))) ×ˢ
          ((s.toRight:Set J).pi (fun j=>t (.inr j))) := by
    ext w
    change (∀ i∈s, e w i∈t i) ↔
      ((∀ i∈s.toLeft,w.1 i∈t (.inl i)) ∧ (∀ j∈s.toRight,w.2 j∈t (.inr j)))
    constructor
    · exact fun q=>⟨fun i hi=>q _ (Finset.mem_toLeft.mp hi),
        fun j hj=>q _ (Finset.mem_toRight.mp hj)⟩
    · rintro ⟨u,v⟩ (i|j) hi
      · exact u i (Finset.mem_toLeft.mpr hi)
      · exact v j (Finset.mem_toRight.mpr hi)
  rw [Measure.map_apply e.measurable (MeasurableSet.pi s.countable_toSet (fun i _=>ht i)),pre,
    Measure.prod_prod,Measure.infinitePi_pi _ h,Measure.infinitePi_pi _ k]
  conv_rhs => rw [←Finset.toLeft_disjSum_toRight (u:=s),Finset.prod_disjSum]

abbrev PhysicalPayload := ℕ→Bool

def pointPayload (b : Bool) : PhysicalPayload := fun _=>b
def cellPayload {S : ℕ} (w : Grain S) : PhysicalPayload := fun i=>valueAt w i

section Native
variable {b₀ ξ : ℝ} (b0 : 0<b₀) (b1 : b₀<1)

def denseOwnerLaw (j : ℕ) : Measure PhysicalPayload :=
  (originalDensePayload j).map cellPayload

def leafOwnerLaw (m : MaskGrid b0 b1 ξ) (j : ℕ×ℕ) (k : ℤ) : Measure PhysicalPayload :=
  ((sparseUpper b0 b1 ξ j).prod (sparseLower b0 b1 ξ j)).map
    (cellPayload ∘ choosePayload (frozenFlag (sparseC b0 b1 ξ j) (m.2 j) k))

def ownerLaw (m : MaskGrid b0 b1 ξ) : Owner→Measure PhysicalPayload
  | .inl _ => fairCoin.map pointPayload
  | .inr (.inl (j,_)) => denseOwnerLaw j
  | .inr (.inr (j,k)) => leafOwnerLaw b0 b1 m j k

instance owner_law_prob (m : MaskGrid b0 b1 ξ) (o : Owner) :
    IsProbabilityMeasure (ownerLaw b0 b1 m o) := by
  rcases o with x|⟨j,k⟩|⟨j,k⟩
  · exact (Measure.isProbabilityMeasure_map_iff (measurable_of_finite pointPayload).aemeasurable).2
      inferInstance
  · exact (Measure.isProbabilityMeasure_map_iff (measurable_of_finite
      (cellPayload (S:=denseWidth j))).aemeasurable).2 inferInstance
  · exact (Measure.isProbabilityMeasure_map_iff (measurable_of_finite
      (cellPayload ∘ choosePayload (frozenFlag (sparseC b0 b1 ξ j) (m.2 j) k))).aemeasurable).2
      inferInstance

def packOwners (m : MaskGrid b0 b1 ξ) (w : FrozenFill b0 b1 ξ) : Owner→PhysicalPayload
  | .inl k => pointPayload (w.1 k)
  | .inr (.inl (j,k)) => cellPayload (w.2.1 j k)
  | .inr (.inr (j,k)) => cellPayload
      (choosePayload (frozenFlag (sparseC b0 b1 ξ j) (m.2 j) k) ((w.2.2 j).1 k))

def physicalOffset : Owner→ℤ→ℕ
  | .inl _,_ => 0
  | .inr (.inl (_,k)),x => offset x k
  | .inr (.inr (_,k)),x => offset x k

theorem read_owner_exact (m : MaskGrid b0 b1 ξ) (w : FrozenFill b0 b1 ξ) (x : ℤ) (o : Owner) :
    readFrozenOwner b0 b1 m w x o=packOwners b0 b1 m w o (physicalOffset o x) := by
  rcases o with a|⟨b,k⟩|⟨c,k⟩ <;> rfl

theorem native_frozen_owner_chart (m : MaskGrid b0 b1 ξ) :
    MeasurePreserving (packOwners b0 b1 m) (frozenFillLaw b0 b1 (ξ:=ξ))
      (Measure.infinitePi (ownerLaw b0 b1 m)) := by
  let B := fun (_ : ℤ)=>fairCoin.map pointPayload
  let D := fun (j : ℕ) (_ : ℤ)=>denseOwnerLaw j
  let S := leafOwnerLaw b0 b1 m
  let jD := (MeasurableEquiv.curry ℕ ℤ PhysicalPayload).symm
  let jS := (MeasurableEquiv.curry (ℕ×ℕ) ℤ PhysicalPayload).symm
  have a : MeasurePreserving (fun (w : BinaryLine) k=>pointPayload (w k))
      (iid ℤ fairCoin) (Measure.infinitePi B) :=
    ⟨Measurable.of_eval fun i=>(measurable_of_finite pointPayload).comp (measurable_pi_apply i),
      Measure.infinitePi_map_pi _ (fun _=>measurable_of_finite pointPayload)⟩
  let df := fun (w : DenseFills) j k=>cellPayload (w j k)
  have d : MeasurePreserving df
      (Measure.infinitePi (fun j=>iid ℤ (originalDensePayload j)))
      (Measure.infinitePi (fun j=>Measure.infinitePi (D j))) := by
    have mf (j : ℕ) : Measurable (fun (w : ℤ→Grain (denseWidth j)) k=>cellPayload (w k)) :=
      Measurable.of_eval fun k=>(measurable_of_finite (cellPayload (S:=denseWidth j))).comp
        (measurable_pi_apply k)
    refine ⟨Measurable.of_eval fun j=>(mf j).comp (measurable_pi_apply j),?_⟩
    rw [Measure.infinitePi_map_pi _ mf]
    congr 1
    funext j
    exact Measure.infinitePi_map_pi _ (fun _=>measurable_of_finite cellPayload)
  let sf := fun (w : SparseFills b0 b1 ξ) j k=>cellPayload
    (choosePayload (frozenFlag (sparseC b0 b1 ξ j) (m.2 j) k) ((w j).1 k))
  have s : MeasurePreserving sf
      (Measure.infinitePi (sparseFillLaw b0 b1 (ξ:=ξ)))
      (Measure.infinitePi (fun j=>Measure.infinitePi (S j))) := by
    let f (j : ℕ×ℕ) (k : ℤ) := cellPayload (S:=(sparseC b0 b1 ξ j).width) ∘
      choosePayload (frozenFlag (sparseC b0 b1 ξ j) (m.2 j) k)
    let g (j : ℕ×ℕ) := fun (p : LeafPayloadField (sparseC b0 b1 ξ j).width) k=>f j k (p k)
    have mg (j : ℕ×ℕ) : Measurable (g j) := Measurable.of_eval fun k=>
      (measurable_of_finite (f j k)).comp (measurable_pi_apply k)
    refine ⟨Measurable.of_eval fun j=>((mg j).comp measurable_fst).comp (measurable_pi_apply j),?_⟩
    change (Measure.infinitePi (sparseFillLaw b0 b1 (ξ:=ξ))).map
      (fun p j=>(g j ∘ Prod.fst) (p j)) = _
    rw [Measure.infinitePi_map_pi _ (fun j=>(mg j).comp measurable_fst)]
    congr 1
    funext j
    rw [←Measure.map_map (mg j) measurable_fst,sparseFillLaw,Measure.map_fst_prod,
      measure_univ,one_smul]
    exact Measure.infinitePi_map_pi _ (fun k=>measurable_of_finite (f j k))
  have PD : ∀ j : ℕ,∀ k : ℤ,IsProbabilityMeasure (D j k) :=
    fun j k=>owner_law_prob b0 b1 m (.inr (.inl (j,k)))
  have PS : ∀ j : ℕ×ℕ,∀ k : ℤ,IsProbabilityMeasure (S j k) :=
    fun j k=>owner_law_prob b0 b1 m (.inr (.inr (j,k)))
  have dp : MeasurePreserving jD (Measure.infinitePi (fun j=>Measure.infinitePi (D j)))
      (Measure.infinitePi (fun j : ℕ×ℤ=>D j.1 j.2)) :=
    ⟨jD.measurable,Measure.infinitePi_map_curry_symm D (hμ:=PD)⟩
  have sp : MeasurePreserving jS (Measure.infinitePi (fun j=>Measure.infinitePi (S j)))
      (Measure.infinitePi (fun j : (ℕ×ℕ)×ℤ=>S j.1 j.2)) :=
    ⟨jS.measurable,Measure.infinitePi_map_curry_symm S (hμ:=PS)⟩
  let L := fun j : (ℕ×ℤ)⊕((ℕ×ℕ)×ℤ)=>ownerLaw b0 b1 m (.inr j)
  have r := native_pi_sum_join L
  have p := native_pi_sum_join (ownerLaw b0 b1 m)
  let P := payloadGridLaw b0 b1 (ξ:=ξ)
  have z : MeasurePreserving (fun (w : PayloadGrid b0 b1 ξ) =>
      (MeasurableEquiv.sumPiEquivProdPi (fun _ : (ℕ×ℤ)⊕((ℕ×ℕ)×ℤ)=>PhysicalPayload)).symm
        (jD (df w.1),jS (sf w.2))) P (Measure.infinitePi L) :=
    r.comp ((dp.comp d).prod (sp.comp s))
  convert (p.comp (a.prod z)) using 1
  funext w k
  rcases k with x|⟨j,x⟩|⟨j,x⟩ <;> rfl
  rfl

end Native
end C186Environment
