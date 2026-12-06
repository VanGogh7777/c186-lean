module
public import C186BD.StationaryFrame

@[expose] public section


/-! The three actual native IID fields can be read site by site without
changing their law. Complementarily resampling across a split gives
independent true native completions, not mocks of the marked process. -/
namespace C186BE
open Set MeasureTheory ProbabilityTheory C186AR C186AS C186AQ
open scoped Classical ENNReal C186AR C186AS
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

private theorem iid_pack {I X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    ((iid I μ).prod (iid I ν)).map (fun (w : (I→X)×(I→Y)) i=>(w.1 i,w.2 i))=iid I (μ.prod ν) := by
  let P := (iid I μ).prod (iid I ν)
  let f (w : (I→X)×(I→Y)) (i : I) := (w.1 i,w.2 i)
  have mf : Measurable f := Measurable.of_eval fun i=>
    ((measurable_pi_apply i).comp measurable_fst).prodMk ((measurable_pi_apply i).comp measurable_snd)
  change P.map f=Measure.infinitePi (fun _=>μ.prod ν)
  apply Measure.eq_infinitePi
  intro s t ht
  let R (p : I→X×Y) (i : s) := p i
  let U := Set.univ.pi (fun i : s=>t i)
  have mR : Measurable R := Measurable.of_eval fun _=>measurable_pi_apply _
  have mU : MeasurableSet U := MeasurableSet.pi Set.countable_univ (fun i _=>ht i)
  have eq : (s:Set I).pi t=R ⁻¹' U := by ext p;simp [R,U,Set.mem_pi]
  have readX : Measurable (fun (p : I→X) (i : s)=>p i) := Measurable.of_eval fun _=>measurable_pi_apply _
  have readY : Measurable (fun (p : I→Y) (i : s)=>p i) := Measurable.of_eval fun _=>measurable_pi_apply _
  have r : P.map (R ∘ f)=Measure.pi (fun _ : s=>μ.prod ν) := by
    have qr := Measure.map_prod_map (iid I μ) (iid I ν) readX readY
    rw [iid_read μ Subtype.val_injective,iid_read ν Subtype.val_injective] at qr
    have E : (R ∘ f)=(MeasurableEquiv.arrowProdEquivProdArrow X Y s).symm ∘
        (fun (w : (I→X)×(I→Y))=>((fun i : s=>w.1 i),(fun i : s=>w.2 i))) := rfl
    rw [E]
    change P.map ((MeasurableEquiv.arrowProdEquivProdArrow X Y s).symm ∘
      Prod.map (fun p : I→X=>fun i : s=>p i) (fun p : I→Y=>fun i : s=>p i))=_
    rw [←Measure.map_map (MeasurableEquiv.measurable _) (readX.prodMap readY),←qr]
    unfold iid
    rw [Measure.infinitePi_eq_pi,Measure.infinitePi_eq_pi]
    exact (measurePreserving_arrowProdEquivProdArrow X Y s (fun _=>μ) (fun _=>ν)).symm.map_eq
  rw [eq,←Measure.map_apply mR mU,Measure.map_map mR mf,r,Measure.pi_pi]
  exact Finset.prod_coe_sort s (fun i=>(μ.prod ν) (t i))

private def siteLaw (C : Config D) (Q₁ Q₀ : Measure (Grain C.width)) :
    Measure (ℝ×(RootTape C×LeafSample C.width)) :=
  unitUniform.prod ((rootTapeLaw C).prod (leafSampleLaw C Q₁ Q₀))

private instance siteLaw_prob (C : Config D) (Q₁ Q₀ : Measure (Grain C.width))
    [IsProbabilityMeasure Q₁] [IsProbabilityMeasure Q₀] :
    IsProbabilityMeasure (siteLaw C Q₁ Q₀) := by unfold siteLaw;infer_instance

private def siteView (C : Config D) :=
  (MeasurableEquiv.arrowProdEquivProdArrow ℝ (RootTape C×LeafSample C.width) ℤ).trans
    ((MeasurableEquiv.refl (ℤ→ℝ)).prodCongr
      (MeasurableEquiv.arrowProdEquivProdArrow (RootTape C) (LeafSample C.width) ℤ))

private theorem coordinates_exact (C : Config D) (Q₁ Q₀ : Measure (Grain C.width))
    [IsProbabilityMeasure Q₁] [IsProbabilityMeasure Q₀] :
    MeasurePreserving (siteView C) (iid ℤ (siteLaw C Q₁ Q₀)) (sparseWorldLaw C Q₁ Q₀) := by
  let U := iid ℤ unitUniform
  let R := iid ℤ (rootTapeLaw C)
  let L := iid ℤ (leafSampleLaw C Q₁ Q₀)
  let F := MeasurableEquiv.arrowProdEquivProdArrow (RootTape C) (LeafSample C.width) ℤ
  have r : MeasurePreserving F.symm (R.prod L) (iid ℤ ((rootTapeLaw C).prod (leafSampleLaw C Q₁ Q₀))) :=
    ⟨F.symm.measurable,iid_pack _ _⟩
  let G := MeasurableEquiv.arrowProdEquivProdArrow ℝ (RootTape C×LeafSample C.width) ℤ
  have mG : MeasurePreserving G.symm
      (U.prod (iid ℤ ((rootTapeLaw C).prod (leafSampleLaw C Q₁ Q₀)))) (iid ℤ (siteLaw C Q₁ Q₀)) :=
    ⟨G.symm.measurable,iid_pack _ _⟩
  exact (mG.comp ((MeasurePreserving.id U).prod r)).symm (siteView C).symm

/-- The current actual tape does not couple different shape keys
inside a root. A shared start site alone does not supply a protected
cross-shape update coupling: these two registers are independent. -/
theorem native_distinct_shape_registers (C : Config D) (l : ℤ) {c d : Shape D} (cd : c≠d) :
    (tapedRoots C).map (fun w=>(w l c,w l d))=(rootRegisterLaw C c).prod (rootRegisterLaw C d) := by
  let g := fun (v : RootTape C)=>(v c,v d)
  let f := fun (v : RootField C)=>v l
  have mf : Measurable f := measurable_pi_apply l
  have mg : Measurable g := (measurable_pi_apply c).prodMk (measurable_pi_apply d)
  change (tapedRoots C).map (g ∘ f)=_
  rw [←Measure.map_map mg mf]
  have r : (tapedRoots C).map f=rootTapeLaw C := Measure.infinitePi_map_eval _ _
  rw [r]
  exact Measure.infinitePi_map_eval_prod cd

def splice (C : Config D) (h : ℤ) (w v : SparseWorld C) : SparseWorld C :=
  (fun i=>if i≤h then w.1 i else v.1 i,
    (fun i=>if i≤h then w.2.1 i else v.2.1 i,
     fun i=>if i≤h then w.2.2 i else v.2.2 i))

theorem splice_measurable (C : Config D) (h : ℤ) :
    Measurable (fun p : SparseWorld C×SparseWorld C=>splice C h p.1 p.2) := by
  refine (Measurable.of_eval fun i=>?_).prodMk ((Measurable.of_eval fun i=>?_).prodMk (Measurable.of_eval fun i=>?_))
  all_goals split <;> fun_prop

/-- Swap independent site tapes on the other side of the cut. The
completed worlds have exactly the product of the original physical
world law, including marker, root tape, and emission tapes. -/
theorem native_splice_product (C : Config D) (Q₁ Q₀ : Measure (Grain C.width))
    [IsProbabilityMeasure Q₁] [IsProbabilityMeasure Q₀] (h : ℤ) :
    let P := sparseWorldLaw C Q₁ Q₀
    (P.prod P).map (fun p=>(splice C h p.1 p.2,splice C h p.2 p.1))=P.prod P := by
  dsimp only
  let P := sparseWorldLaw C Q₁ Q₀
  let μ := siteLaw C Q₁ Q₀
  let F := siteView C
  let G := MeasurableEquiv.arrowProdEquivProdArrow (ℝ×(RootTape C×LeafSample C.width))
    (ℝ×(RootTape C×LeafSample C.width)) ℤ
  let K : (ℤ→(ℝ×(RootTape C×LeafSample C.width))×(ℝ×(RootTape C×LeafSample C.width)))→
      SparseWorld C×SparseWorld C := fun w=>(F ((G w).1),F ((G w).2))
  have S : MeasurePreserving G.symm ((iid ℤ μ).prod (iid ℤ μ)) (iid ℤ (μ.prod μ)) :=
    ⟨G.symm.measurable,iid_pack _ _⟩
  have T : MeasurePreserving K (iid ℤ (μ.prod μ)) (P.prod P) :=
    ((coordinates_exact C Q₁ Q₀).prod (coordinates_exact C Q₁ Q₀)).comp (S.symm G.symm)
  let flip (i : ℤ) (p : (ℝ×(RootTape C×LeafSample C.width))×(ℝ×(RootTape C×LeafSample C.width))) :=
    if i≤h then p else p.swap
  have mf (i : ℤ) : Measurable (flip i) := by unfold flip;split <;> fun_prop
  have law (i : ℤ) : (μ.prod μ).map (flip i)=μ.prod μ := by
    unfold flip
    split
    · exact Measure.map_id
    · exact (Measure.measurePreserving_swap (μ:=μ) (ν:=μ)).map_eq
  let V (w : ℤ→(ℝ×(RootTape C×LeafSample C.width))×(ℝ×(RootTape C×LeafSample C.width))) i := flip i (w i)
  have mV : Measurable V := Measurable.of_eval fun i=>(mf i).comp (measurable_pi_apply i)
  have v : (iid ℤ (μ.prod μ)).map V=iid ℤ (μ.prod μ) := by
    unfold iid
    rw [Measure.infinitePi_map_pi _ mf]
    simp_rw [law]
  let p (w : SparseWorld C×SparseWorld C) := (splice C h w.1 w.2,splice C h w.2 w.1)
  have mp : Measurable p := (splice_measurable C h).prodMk ((splice_measurable C h).comp measurable_swap)
  have leftRead (w : ℤ→(ℝ×(RootTape C×LeafSample C.width))×(ℝ×(RootTape C×LeafSample C.width))) :
      (K w).1=((fun i=>(w i).1.1),(fun i=>(w i).1.2.1),(fun i=>(w i).1.2.2)) := rfl
  have rightRead (w : ℤ→(ℝ×(RootTape C×LeafSample C.width))×(ℝ×(RootTape C×LeafSample C.width))) :
      (K w).2=((fun i=>(w i).2.1),(fun i=>(w i).2.2.1),(fun i=>(w i).2.2.2)) := rfl
  have eq : p ∘ K=K ∘ V := by
    funext w
    change (splice C h (K w).1 (K w).2,splice C h (K w).2 (K w).1)=K (V w)
    apply Prod.ext <;> simp only [leftRead,rightRead]
    all_goals
      apply Prod.ext
      · funext i
        by_cases hi : i≤h <;> simp [splice,V,flip,hi]
      · apply Prod.ext <;> funext i <;> by_cases hi : i≤h <;> simp [splice,V,flip,hi]
  calc
    (P.prod P).map p=((iid ℤ (μ.prod μ)).map K).map p := by rw [T.map_eq]
    _=((iid ℤ (μ.prod μ)).map V).map K := by rw [Measure.map_map mp T.measurable,eq,←Measure.map_map T.measurable mV]
    _=P.prod P := by rw [v,T.map_eq]

end
end C186BE
