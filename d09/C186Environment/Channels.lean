module
public import C186Environment.Freeze
public import C186Environment.Fold

@[expose] public section

/-! Exact raw mask/payload Fubini chart for the given native C186 source
law. Fresh branch coins belong to the payload side, not to the sigma-field
of mask data. This is standard product bookkeeping, not new mathematics. -/
noncomputable section
namespace C186Environment
open Set Finset MeasureTheory MeasurableSpace C186AR C186AS C186AT C186AV C186BD C186Mixed C186DenseCost
open scoped Classical ENNReal C186AR C186AS
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000

private theorem dependent_product_join {ι : Type*} {X Y : ι→Type*}
    [∀ i,MeasurableSpace (X i)] [∀ i,MeasurableSpace (Y i)]
    (A : ∀ i,Measure (X i)) (B : ∀ i,Measure (Y i))
    [∀ i,IsProbabilityMeasure (A i)] [∀ i,IsProbabilityMeasure (B i)] :
    MeasurePreserving (fun p : (∀ i,X i)×(∀ i,Y i)=>fun i=>(p.1 i,p.2 i))
      ((Measure.infinitePi A).prod (Measure.infinitePi B))
      (Measure.infinitePi (fun i=>(A i).prod (B i))) := by
  let ν := (Measure.infinitePi A).prod (Measure.infinitePi B)
  let Λ := Measure.infinitePi (fun i=>(A i).prod (B i))
  let f := fun p : (∀ i,X i)×(∀ i,Y i)=>fun i=>(p.1 i,p.2 i)
  have mf : Measurable f := Measurable.of_eval fun i=>
    ((measurable_pi_apply i).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp measurable_snd)
  refine ⟨mf,?_⟩
  let g (x : ∀ i,X i×Y i) : (∀ i,X i)×(∀ i,Y i) :=
    (fun j=>(x j).1,fun j=>(x j).2)
  have mg : Measurable g :=
    (Measurable.of_eval fun j=>measurable_fst.comp (measurable_pi_apply j)).prodMk
    (Measurable.of_eval fun j=>measurable_snd.comp (measurable_pi_apply j))
  have G : Λ.map g=ν := by
    symm
    have uX : (Set.univ : Set (∀ i,X i)) ∈ squareCylinders
        (fun i=>{s : Set (X i) | MeasurableSet s}) :=
      ⟨∅,fun _=>Set.univ,by simp,by simp⟩
    have uY : (Set.univ : Set (∀ i,Y i)) ∈ squareCylinders
        (fun i=>{s : Set (Y i) | MeasurableSet s}) :=
      ⟨∅,fun _=>Set.univ,by simp,by simp⟩
    apply Measure.prod_eq_generateFrom generateFrom_squareCylinders generateFrom_squareCylinders
      (isPiSystem_squareCylinders (fun _=>isPiSystem_measurableSet) (by simp))
      (isPiSystem_squareCylinders (fun _=>isPiSystem_measurableSet) (by simp))
      (show (Measure.infinitePi A).FiniteSpanningSetsIn _ from
        ⟨fun _=>Set.univ,fun _=>uX,fun _=>measure_lt_top _ _,Set.iUnion_const _⟩)
      (show (Measure.infinitePi B).FiniteSpanningSetsIn _ from
        ⟨fun _=>Set.univ,fun _=>uY,fun _=>measure_lt_top _ _,Set.iUnion_const _⟩)
    rintro _ ⟨s,U,mU,rfl⟩ _ ⟨t,V,mV,rfl⟩
    have hU (i : ι) : MeasurableSet (U i) := mU i (Set.mem_univ i)
    have hV (i : ι) : MeasurableSet (V i) := mV i (Set.mem_univ i)
    let U' (i : ι) := if i∈s then U i else Set.univ
    let V' (i : ι) := if i∈t then V i else Set.univ
    have m (i : ι) : MeasurableSet (U' i) ∧ MeasurableSet (V' i) := by
      constructor
      · unfold U'; split_ifs <;> simp [hU]
      · unfold V'; split_ifs <;> simp [hV]
    have e : g ⁻¹' (((s:Set ι).pi U) ×ˢ ((t:Set ι).pi V)) =
        ((s∪t:Finset ι):Set ι).pi (fun i=>U' i ×ˢ V' i) := by
      ext z
      simp only [Set.mem_preimage,Set.mem_prod,Set.mem_pi,Finset.mem_coe,Finset.mem_union]
      constructor
      · rintro ⟨h,k⟩ i hi
        constructor
        · by_cases q : i∈s
          · simpa [U',q] using h i q
          · simp [U',q]
        · by_cases q : i∈t
          · simpa [V',q] using k i q
          · simp [V',q]
      · intro h
        exact ⟨fun i hi=>by simpa [U',hi] using (h i (.inl hi)).1,
          fun i hi=>by simpa [V',hi] using (h i (.inr hi)).2⟩
    rw [Measure.map_apply mg ((MeasurableSet.pi s.countable_toSet (fun i _=>hU i)).prod
      (MeasurableSet.pi t.countable_toSet (fun i _=>hV i))),e]
    unfold Λ
    rw [Measure.infinitePi_pi _ (fun i _=>(m i).1.prod (m i).2),
      Measure.infinitePi_pi _ (fun i _=>hU i),Measure.infinitePi_pi _ (fun i _=>hV i)]
    simp only [Measure.prod_prod,Finset.prod_mul_distrib]
    have left : (∏ j∈s∪t,A j (U' j))=∏ j∈s,A j (U j) := by
      calc
        _ = ∏ j∈s,A j (U' j) := (Finset.prod_subset Finset.subset_union_left (by
          intro i _ hi; simp [U',hi])).symm
        _ = _ := Finset.prod_congr rfl (fun i hi=>by simp [U',hi])
    have right : (∏ j∈s∪t,B j (V' j))=∏ j∈t,B j (V j) := by
      calc
        _ = ∏ j∈t,B j (V' j) := (Finset.prod_subset Finset.subset_union_right (by
          intro i _ hi; simp [V',hi])).symm
        _ = _ := Finset.prod_congr rfl (fun i hi=>by simp [V',hi])
    rw [left,right]
  have e : f ∘ g=id := rfl
  change ν.map f=Λ
  rw [←G,Measure.map_map mf mg,e,Measure.map_id]

private theorem swap_inner_pairs {A B C D : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] [MeasurableSpace D]
    (a : Measure A) (b : Measure B) (c : Measure C) (d : Measure D)
    [IsProbabilityMeasure a] [IsProbabilityMeasure b] [IsProbabilityMeasure c] [IsProbabilityMeasure d] :
    MeasurePreserving (fun w : (A×B)×(C×D)=>((w.1.1,w.2.1),(w.1.2,w.2.2)))
      ((a.prod b).prod (c.prod d)) ((a.prod c).prod (b.prod d)) := by
  have x : MeasurePreserving (fun w : B×(C×D)=>(w.2.1,w.1,w.2.2))
      (b.prod (c.prod d)) (c.prod (b.prod d)) :=
    (measurePreserving_prodAssoc c b d).comp
      ((Measure.measurePreserving_swap (μ:=b) (ν:=c)).prod (MeasurePreserving.id d) |>.comp
        ((measurePreserving_prodAssoc b c d).symm MeasurableEquiv.prodAssoc))
  exact ((measurePreserving_prodAssoc a c (b.prod d)).symm MeasurableEquiv.prodAssoc).comp
    (((MeasurePreserving.id a).prod x).comp (measurePreserving_prodAssoc a b (c.prod d)))

section Literal
variable {b₀ bstar ξ : ℝ} (b0 : 0<b₀) (b1 : b₀<1)
  (bs : bstar∈Icc (0:ℝ) 1) (hξ : 0≤ξ)

abbrev SparseMasks (b0 : 0<b₀) (b1 : b₀<1) (ξ : ℝ) :=
  ∀ k : ℕ×ℕ,MaskInput (sparseC b0 b1 ξ k)

abbrev SparseFills (b0 : 0<b₀) (b1 : b₀<1) (ξ : ℝ) :=
  ∀ k : ℕ×ℕ,LeafPayloadField (sparseC b0 b1 ξ k).width × BinaryLine

abbrev DenseFills := ∀ j : ℕ,ℤ→Grain (denseWidth j)
abbrev DenseMasks := ℕ→BinaryLine
abbrev MaskGrid (b0 : 0<b₀) (b1 : b₀<1) (ξ : ℝ) :=
  DenseMasks×SparseMasks b0 b1 ξ

abbrev PayloadGrid (b0 : 0<b₀) (b1 : b₀<1) (ξ : ℝ) :=
  DenseFills×SparseFills b0 b1 ξ

def sparseFillLaw (k : ℕ×ℕ) :
    Measure (LeafPayloadField (sparseC b0 b1 ξ k).width × BinaryLine) :=
  (iid ℤ ((sparseUpper b0 b1 ξ k).prod (sparseLower b0 b1 ξ k))).prod
    (iid ℤ (startCoin (zeroBranch (nativeDegree k.1))))

instance sparse_fill_prob (k : ℕ×ℕ) : IsProbabilityMeasure (sparseFillLaw b0 b1 (ξ:=ξ) k) := by
  unfold sparseFillLaw
  infer_instance

def maskGridLaw : Measure (MaskGrid b0 b1 ξ) :=
  (Measure.infinitePi (fun j=>iid ℤ (startCoin (denseTheta bs hξ j)))).prod
    (Measure.infinitePi (fun k : ℕ×ℕ=>nativeSparseMaskInputLaw (sparseC b0 b1 ξ k)))

def payloadGridLaw : Measure (PayloadGrid b0 b1 ξ) :=
  (Measure.infinitePi (fun j=>iid ℤ (originalDensePayload j))).prod
    (Measure.infinitePi (sparseFillLaw b0 b1 (ξ:=ξ)))

instance mask_grid_prob : IsProbabilityMeasure (maskGridLaw b0 b1 bs hξ) := by
  unfold maskGridLaw
  infer_instance

instance payload_grid_prob : IsProbabilityMeasure (payloadGridLaw b0 b1 (ξ:=ξ)) := by
  unfold payloadGridLaw
  infer_instance

def joinLiteralGrid
    (w : BinaryLine×(MaskGrid b0 b1 ξ×PayloadGrid b0 b1 ξ)) : CutWorld b0 b1 ξ :=
  (w.1,(fun j=>zipper (w.2.1.1 j,w.2.2.1 j),
    fun k=>(joinSparseInputs (sparseC b0 b1 ξ k) (w.2.1.2 k,(w.2.2.2 k).1),(w.2.2.2 k).2)))

theorem native_full_raw_mask_payload_chart :
    MeasurePreserving (joinLiteralGrid (b0:=b0) (b1:=b1) (ξ:=ξ))
      ((iid ℤ fairCoin).prod ((maskGridLaw b0 b1 bs hξ).prod (payloadGridLaw b0 b1 (ξ:=ξ))))
      (cutWorldLaw b0 b1 bs hξ) := by
  let DM := Measure.infinitePi (fun j=>iid ℤ (startCoin (denseTheta bs hξ j)))
  let SM := Measure.infinitePi (fun k : ℕ×ℕ=>nativeSparseMaskInputLaw (sparseC b0 b1 ξ k))
  let DP := Measure.infinitePi (fun j=>iid ℤ (originalDensePayload j))
  let SP := Measure.infinitePi (sparseFillLaw b0 b1 (ξ:=ξ))
  let DMix (j : ℕ) : BinaryLine×(ℤ→Grain (denseWidth j))→DenseTape j := zipper
  let SMix (k : ℕ×ℕ) :
      MaskInput (sparseC b0 b1 ξ k)×(LeafPayloadField (sparseC b0 b1 ξ k).width×BinaryLine)→
        SparseCutWorld (sparseC b0 b1 ξ k) :=
    fun p=>(joinSparseInputs (sparseC b0 b1 ξ k) (p.1,p.2.1),p.2.2)
  have dense (j : ℕ) : MeasurePreserving (DMix j)
      ((iid ℤ (startCoin (denseTheta bs hξ j))).prod (iid ℤ (originalDensePayload j)))
      (dTapeLaw bs hξ originalDensePayload j) :=
    ⟨zipper_measurable,zipper_iid _ _⟩
  have sparse (k : ℕ×ℕ) : MeasurePreserving (SMix k)
      ((nativeSparseMaskInputLaw (sparseC b0 b1 ξ k)).prod (sparseFillLaw b0 b1 k))
      (fixedCutLayer b0 b1 ξ k) := by
    let C := sparseC b0 b1 ξ k
    let M := nativeSparseMaskInputLaw C
    let P := iid ℤ ((sparseUpper b0 b1 ξ k).prod (sparseLower b0 b1 ξ k))
    let F := iid ℤ (startCoin (zeroBranch (nativeDegree k.1)))
    exact ((original_sparse_inputs_exact C _ _).prod (MeasurePreserving.id F)).comp
      ((measurePreserving_prodAssoc M P F).symm MeasurableEquiv.prodAssoc)
  let dd (j : ℕ) := iid ℤ (startCoin (denseTheta bs hξ j))
  let dp (j : ℕ) := iid ℤ (originalDensePayload j)
  let sm (k : ℕ×ℕ) := nativeSparseMaskInputLaw (sparseC b0 b1 ξ k)
  let sp := sparseFillLaw b0 b1 (ξ:=ξ)
  have dtp : MeasurePreserving
      (fun (w : ∀ j,BinaryLine×(ℤ→Grain (denseWidth j))) j=>DMix j (w j))
      (Measure.infinitePi (fun j=>(dd j).prod (dp j)))
      (Measure.infinitePi (fun j=>dTapeLaw bs hξ originalDensePayload j)) := by
    refine ⟨Measurable.of_eval (fun j=>(dense j).measurable.comp (measurable_pi_apply j)),?_⟩
    rw [Measure.infinitePi_map_pi _ (fun j=>(dense j).measurable)]
    exact congrArg (fun l=>Measure.infinitePi l) (funext (fun j=>(dense j).map_eq))
  have stp : MeasurePreserving
      (fun (w : ∀ k : ℕ×ℕ,MaskInput (sparseC b0 b1 ξ k)×
        (LeafPayloadField (sparseC b0 b1 ξ k).width×BinaryLine)) k=>SMix k (w k))
      (Measure.infinitePi (fun k=>(sm k).prod (sp k)))
      (Measure.infinitePi (fixedCutLayer b0 b1 ξ)) := by
    refine ⟨Measurable.of_eval (fun k=>(sparse k).measurable.comp (measurable_pi_apply k)),?_⟩
    rw [Measure.infinitePi_map_pi _ (fun k=>(sparse k).measurable)]
    exact congrArg (fun l=>Measure.infinitePi l) (funext (fun k=>(sparse k).map_eq))
  have d : MeasurePreserving (fun p : DenseMasks×DenseFills=>fun j=>DMix j (p.1 j,p.2 j))
      (DM.prod DP) (Measure.infinitePi (fun j=>dTapeLaw bs hξ originalDensePayload j)) :=
    dtp.comp (dependent_product_join dd dp)
  have s : MeasurePreserving (fun p : SparseMasks b0 b1 ξ×SparseFills b0 b1 ξ=>
      fun k=>SMix k (p.1 k,p.2 k))
      (SM.prod SP) (Measure.infinitePi (fixedCutLayer b0 b1 ξ)) :=
    stp.comp (dependent_product_join sm sp)
  exact (MeasurePreserving.id (iid ℤ fairCoin)).prod
    ((d.prod s).comp (swap_inner_pairs DM SM DP SP))


private theorem fixed_coordinate_take {ι : Type*} {X : ι→Type*}
    [∀ i,MeasurableSpace (X i)] (A : ∀ i,Measure (X i))
    [∀ i,IsProbabilityMeasure (A i)] (take : ι→Bool) :
    MeasurePreserving (fun p : (∀ i,X i)×(∀ i,X i)=>fun i=>if take i then p.1 i else p.2 i)
      ((Measure.infinitePi A).prod (Measure.infinitePi A)) (Measure.infinitePi A) := by
  let sel (i : ι) (p : X i×X i) := if take i then p.1 else p.2
  have ms (i : ι) : Measurable (sel i) := by
    cases h : take i
    · have eq : sel i=Prod.snd := by funext p; simp [sel,h]
      rw [eq]
      exact measurable_snd
    · have eq : sel i=Prod.fst := by funext p; simp [sel,h]
      rw [eq]
      exact measurable_fst
  have t : MeasurePreserving (fun (p : ∀ i,X i×X i) i=>sel i (p i))
      (Measure.infinitePi (fun i=>(A i).prod (A i))) (Measure.infinitePi A) := by
    refine ⟨Measurable.of_eval (fun i=>(ms i).comp (measurable_pi_apply i)),?_⟩
    rw [Measure.infinitePi_map_pi _ ms]
    congr 1
    funext i
    cases h : take i
    · have eq : sel i=Prod.snd := by funext p; simp [sel,h]
      rw [eq,Measure.map_snd_prod,measure_univ,one_smul]
    · have eq : sel i=Prod.fst := by funext p; simp [sel,h]
      rw [eq,Measure.map_fst_prod,measure_univ,one_smul]
  exact t.comp (dependent_product_join A A)

def replaceShortMasks (D : ℕ) (p : MaskGrid b0 b1 ξ×MaskGrid b0 b1 ξ) :
    MaskGrid b0 b1 ξ :=
  (fun j=>if D<denseWidth j then p.1.1 j else p.2.1 j,
   fun k=>if D<(sparseC b0 b1 ξ k).width then p.1.2 k else p.2.2 k)

/-- Resampling precisely the short masks leaves the original exact
indexed mask law unchanged. Its use below never conditions short masks
when deriving eight-site fairness on the rare long-contact stratum. -/
theorem native_short_masks_resample (D : ℕ) :
    MeasurePreserving (replaceShortMasks (b0:=b0) (b1:=b1) (ξ:=ξ) D)
      ((maskGridLaw b0 b1 bs hξ).prod (maskGridLaw b0 b1 bs hξ))
      (maskGridLaw b0 b1 bs hξ) := by
  let da (j : ℕ) := iid ℤ (startCoin (denseTheta bs hξ j))
  let sa (k : ℕ×ℕ) := nativeSparseMaskInputLaw (sparseC b0 b1 ξ k)
  let dm := Measure.infinitePi da
  let sm := Measure.infinitePi sa
  have a := fixed_coordinate_take da (fun j=>decide (D<denseWidth j))
  have b := fixed_coordinate_take sa (fun k=>decide (D<(sparseC b0 b1 ξ k).width))
  have e : replaceShortMasks (b0:=b0) (b1:=b1) (ξ:=ξ) D =
      (Prod.map
        (fun p : DenseMasks×DenseMasks=>fun j=>if decide (D<denseWidth j) then p.1 j else p.2 j)
        (fun p : SparseMasks b0 b1 ξ×SparseMasks b0 b1 ξ=>fun k=>
          if decide (D<(sparseC b0 b1 ξ k).width) then p.1 k else p.2 k)) ∘
      (fun w=>((w.1.1,w.2.1),(w.1.2,w.2.2))) := by
    funext w
    apply Prod.ext
    · funext j; by_cases h : D<denseWidth j <;> simp [replaceShortMasks,h]
    · funext k; by_cases h : D<(sparseC b0 b1 ξ k).width <;> simp [replaceShortMasks,h]
  rw [e]
  exact (a.prod b).comp (swap_inner_pairs dm sm dm sm)


def nativeRawSectionRows (w : MaskGrid b0 b1 ξ×PayloadGrid b0 b1 ξ) :
    ((j : ℕ)→BinaryLine×(ℤ→Grain (denseWidth j))) ×
    ((k : ℕ×ℕ)→MaskInput (sparseC b0 b1 ξ k)×
      (LeafPayloadField (sparseC b0 b1 ξ k).width×BinaryLine)) :=
  ((fun j=>(w.1.1 j,w.2.1 j)),fun k=>(w.1.2 k,w.2.2 k))

/-- The literal dense and sparse conditional source rows really are
independent across the native scale and depth indices. -/
theorem native_raw_section_rows_exact :
    MeasurePreserving (nativeRawSectionRows b0 b1 (ξ:=ξ))
      ((maskGridLaw b0 b1 bs hξ).prod (payloadGridLaw b0 b1 (ξ:=ξ)))
      ((Measure.infinitePi (fun j=>
        (iid ℤ (startCoin (denseTheta bs hξ j))).prod (iid ℤ (originalDensePayload j)))).prod
        (Measure.infinitePi (fun k : ℕ×ℕ=>
          (nativeSparseMaskInputLaw (sparseC b0 b1 ξ k)).prod (sparseFillLaw b0 b1 k)))) := by
  let DM (j : ℕ) := iid ℤ (startCoin (denseTheta bs hξ j))
  let DP (j : ℕ) := iid ℤ (originalDensePayload j)
  let SM (k : ℕ×ℕ) := nativeSparseMaskInputLaw (sparseC b0 b1 ξ k)
  let SP := sparseFillLaw b0 b1 (ξ:=ξ)
  exact ((dependent_product_join DM DP).prod (dependent_product_join SM SP)).comp
    (swap_inner_pairs (Measure.infinitePi DM) (Measure.infinitePi SM)
      (Measure.infinitePi DP) (Measure.infinitePi SP))

end Literal
end C186Environment
