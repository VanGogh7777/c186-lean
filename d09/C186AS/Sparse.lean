module
public import C186AS.Tape

@[expose] public section


/-! Root tape replay and flag-conditioned leaf paint on the literal line.
Later observation never clips or resamples the enclosing root. -/
namespace C186AS
open Set Finset MeasureTheory ProbabilityTheory C186AR C186AL C186AQ
open scoped Classical ENNReal C186AR C186AS
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3500000

abbrev Geometry := ℤ → ℝ
abbrev RootField (C : Config D) := ℤ → RootTape C
abbrev LeafSample (S : ℕ) := Bool×(Grain S×Grain S)
abbrev LeafField (C : Config D) := ℤ → LeafSample C.width
abbrev Innovations (C : Config D) := RootField C×LeafField C
abbrev SparseWorld (C : Config D) := Geometry×Innovations C

instance nativeUniformLine_prob : IsProbabilityMeasure uniformLine := iid_prob _ _

def leafSampleLaw (C : Config D) (Q₁ Q₀ : Measure (Grain C.width)) : Measure (LeafSample C.width) :=
  (startCoin (extraRate C)).prod (Q₁.prod Q₀)

instance leafSampleLaw_prob (C : Config D) (Q₁ Q₀ : Measure (Grain C.width))
    [IsProbabilityMeasure Q₁] [IsProbabilityMeasure Q₀] :
    IsProbabilityMeasure (leafSampleLaw C Q₁ Q₀) := by unfold leafSampleLaw;infer_instance

def leafFieldLaw (C : Config D) (Q₁ Q₀ : Measure (Grain C.width))
    [IsProbabilityMeasure Q₁] [IsProbabilityMeasure Q₀] : Measure (LeafField C) :=
  iid ℤ (leafSampleLaw C Q₁ Q₀)

instance leafFieldLaw_prob (C : Config D) (Q₁ Q₀ : Measure (Grain C.width))
    [IsProbabilityMeasure Q₁] [IsProbabilityMeasure Q₀] :
    IsProbabilityMeasure (leafFieldLaw C Q₁ Q₀) := by unfold leafFieldLaw;infer_instance

def innovationLaw (C : Config D) (Q₁ Q₀ : Measure (Grain C.width))
    [IsProbabilityMeasure Q₁] [IsProbabilityMeasure Q₀] : Measure (Innovations C) :=
  (tapedRoots C).prod (leafFieldLaw C Q₁ Q₀)

instance innovationLaw_prob (C : Config D) (Q₁ Q₀ : Measure (Grain C.width))
    [IsProbabilityMeasure Q₁] [IsProbabilityMeasure Q₀] :
    IsProbabilityMeasure (innovationLaw C Q₁ Q₀) := by unfold innovationLaw;infer_instance

def sparseWorldLaw (C : Config D) (Q₁ Q₀ : Measure (Grain C.width))
    [IsProbabilityMeasure Q₁] [IsProbabilityMeasure Q₀] : Measure (SparseWorld C) :=
  uniformLine.prod (innovationLaw C Q₁ Q₀)

instance sparseWorldLaw_prob (C : Config D) (Q₁ Q₀ : Measure (Grain C.width))
    [IsProbabilityMeasure Q₁] [IsProbabilityMeasure Q₀] :
    IsProbabilityMeasure (sparseWorldLaw C Q₁ Q₀) := by unfold sparseWorldLaw;infer_instance

def rootAt (C : Config D) (u : Geometry) (x : ℤ) : Option Cell :=
  cellAt (marker (C.rates (Fin.last D)) u) x

def bottomMark (C : Config D) (u : Geometry) : ℤ → Bool := marker (C.rates 0) u

def offset (x l : ℤ) : ℕ := (x-l).toNat

theorem offset_lt_cell {C : Config D} {u : Geometry} {x l r : ℤ}
    (h : rootAt C u x=some (l,r)) : offset x l < (shapeOf C.rates u l r).1 := by
  obtain ⟨lx,xr,_,_,_⟩:=cellAt_some.mp h
  change (x-l).toNat < (r-l).toNat
  omega

def readTapeAt (C : Config D) (t : RootField C) (l : ℤ) (c : Shape D) (off : ℕ) : Bool :=
  readRegister C c off (t l c)

def anchoredFlag (C : Config D) (u : Geometry) (t : RootField C) (x : ℤ) : Bool :=
  match rootAt C u x with
  | none => false
  | some (l,r) => readTapeAt C t l (shapeOf C.rates u l r) (offset x l)

def codeAt (C : Config D) (w : SparseWorld C) (x : ℤ) : Bool :=
  anchoredFlag C w.1 w.2.1 x || (w.2.2 x).1

def payloadAt (C : Config D) (w : SparseWorld C) (x : ℤ) (i : ℕ) : Bool :=
  valueAt (if anchoredFlag C w.1 w.2.1 x then (w.2.2 x).2.1 else (w.2.2 x).2.2) i

def renderSparse (C : Config D) (w : SparseWorld C) (x : ℤ) : Option Bool :=
  paintZ C.width (bottomMark C w.1) (codeAt C w) (payloadAt C w) x

theorem switch_measurable {I X Y : Type*} [MeasurableSpace I] [Countable I] [MeasurableSingletonClass I]
    [MeasurableSpace X] [MeasurableSpace Y] {key : X → I} (mk : Measurable key)
    (f : I → X → Y) (mf : ∀ i,Measurable (f i)) : Measurable (fun x=>f (key x) x) := by
  intro E hE
  have e : (fun x=>f (key x) x) ⁻¹' E = ⋃ i,((key ⁻¹' {i})∩(f i ⁻¹' E)) := by
    ext x
    simp
  rw [e]
  exact MeasurableSet.iUnion (fun i=>(mk (measurableSet_singleton _)).inter ((mf i) hE))

theorem anchoredFlag_measurable (C : Config D) (x : ℤ) :
    Measurable (fun (w : Geometry×RootField C)=>anchoredFlag C w.1 w.2 x) := by
  let g := fun (w : Geometry×RootField C)=>rootAt C w.1 x
  let R : Option Cell→(Geometry×RootField C)→Bool := fun c w=>
    match c with
    | none => false
    | some (l,r) => readTapeAt C w.2 l (shapeOf C.rates w.1 l r) (offset x l)
  have mg : Measurable g := (cellAt_measurable (C.rates (Fin.last D)) x).comp measurable_fst
  change Measurable (fun w=>R (g w) w)
  apply switch_measurable mg R
  intro cell
  rcases cell with _|⟨l,r⟩
  · exact measurable_const
  · let ckey := fun (w : Geometry×RootField C)=>shapeOf C.rates w.1 l r
    let F := fun (c : Shape D) (w : Geometry×RootField C)=>readTapeAt C w.2 l c (offset x l)
    have mkey : Measurable ckey := (shapeOf_measurable C.rates l r).comp measurable_fst
    change Measurable (fun w=>F (ckey w) w)
    apply switch_measurable mkey F
    intro c
    have e : Measurable (fun w : Geometry×RootField C=>w.2 l c) :=
      (measurable_pi_apply c).comp ((measurable_pi_apply l).comp measurable_snd)
    exact (measurable_of_finite (readRegister C c (offset x l))).comp e

theorem renderSparse_measurable (C : Config D) : Measurable (renderSparse C) := by
  apply Measurable.of_eval
  intro x
  have F (i : ℤ) :
      Measurable (fun w : SparseWorld C=>anchoredFlag C w.1 w.2.1 i) :=
    (anchoredFlag_measurable C i).comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  have I (i : ℤ) : Measurable (fun w : SparseWorld C=>w.2.2 i) :=
    (measurable_pi_apply _).comp (measurable_snd.comp measurable_snd)
  apply paintZ_measurable x
  · intro i
    exact ((measurable_pi_apply _).comp (marker_measurable (C.rates 0))).comp measurable_fst
  · intro i
    exact (measurable_of_finite (fun v : Bool×LeafSample C.width=>v.1 || v.2.1)).comp ((F i).prodMk (I i))
  · intro k i
    exact (measurable_of_finite (fun v : Bool×LeafSample C.width=>
      valueAt (if v.1 then v.2.2.1 else v.2.2.2) i)).comp ((F k).prodMk (I k))

theorem root_shift (C : Config D) (u : Geometry) (x a : ℤ) :
    (rootAt C (shift a u) x).map (moveCell a)=rootAt C u (x+a) := by
  change (cellAt (shift a (marker (C.rates (Fin.last D)) u)) x).map (moveCell a)=_
  exact cellAt_shift _ _ _

theorem anchoredFlag_shift (C : Config D) (u : Geometry) (t : RootField C) (x a : ℤ) :
    anchoredFlag C (shift a u) (shift a t) x=anchoredFlag C u t (x+a) := by
  have H:=root_shift C u x a
  cases e : rootAt C (shift a u) x with
  | none =>
    rw [e,Option.map_none] at H
    simp [anchoredFlag,e,←H]
  | some b =>
    rcases b with ⟨l,r⟩
    have h : rootAt C u (x+a)=some (l+a,r+a) := by rw [e] at H;exact H.symm
    rw [anchoredFlag,e,anchoredFlag,h]
    change readTapeAt C t (l+a) (shapeOf C.rates (shift a u) l r) (offset x l) =
      readTapeAt C t (l+a) (shapeOf C.rates u (l+a) (r+a)) (offset (x+a) (l+a))
    rw [shapeOf_shift,show offset (x+a) (l+a)=offset x l by unfold offset;congr 1;omega]

def sparseShift (a : ℤ) {C : Config D} (w : SparseWorld C) : SparseWorld C :=
  (shift a w.1,(shift a w.2.1,shift a w.2.2))

theorem renderSparse_shift (C : Config D) (a : ℤ) (w : SparseWorld C) :
    renderSparse C (sparseShift a w)=shift a (renderSparse C w) := by
  funext x
  change paintZ C.width (shift a (bottomMark C w.1)) (codeAt C (sparseShift a w))
      (payloadAt C (sparseShift a w)) x = renderSparse C w (x+a)
  have c : codeAt C (sparseShift a w)=shift a (codeAt C w) := by
    funext k
    rw [codeAt,shift,codeAt]
    exact congrArg (fun b=>b || (w.2.2 (k+a)).1) (anchoredFlag_shift C w.1 w.2.1 k a)
  have p : payloadAt C (sparseShift a w)=shift a (payloadAt C w) := by
    funext k j
    rw [payloadAt,shift,payloadAt]
    exact congrArg (fun b=>valueAt (if b then (w.2.2 (k+a)).2.1 else (w.2.2 (k+a)).2.2) j)
      (anchoredFlag_shift C w.1 w.2.1 k a)
  rw [c,p]
  exact (paintZ_shift _ _ _ _ _ _).symm

theorem sparseShift_preserving (C : Config D) (Q₁ Q₀ : Measure (Grain C.width))
    [IsProbabilityMeasure Q₁] [IsProbabilityMeasure Q₀] (a : ℤ) :
    MeasurePreserving (sparseShift a) (sparseWorldLaw C Q₁ Q₀) (sparseWorldLaw C Q₁ Q₀) := by
  have g : MeasurePreserving (shift a) uniformLine uniformLine := ⟨shift_measurable a,iid_stationary _ a⟩
  have t : MeasurePreserving (shift a) (tapedRoots C) (tapedRoots C) := ⟨shift_measurable a,iid_stationary _ a⟩
  have l : MeasurePreserving (shift a) (leafFieldLaw C Q₁ Q₀) (leafFieldLaw C Q₁ Q₀) :=
    ⟨shift_measurable a,iid_stationary _ a⟩
  exact g.prod (t.prod l)

def sparseLaw (C : Config D) (Q₁ Q₀ : Measure (Grain C.width))
    [IsProbabilityMeasure Q₁] [IsProbabilityMeasure Q₀] : Measure (ℤ → Option Bool) :=
  (sparseWorldLaw C Q₁ Q₀).map (renderSparse C)

instance sparseLaw_prob (C : Config D) (Q₁ Q₀ : Measure (Grain C.width))
    [IsProbabilityMeasure Q₁] [IsProbabilityMeasure Q₀] : IsProbabilityMeasure (sparseLaw C Q₁ Q₀) :=
  (Measure.isProbabilityMeasure_map_iff (renderSparse_measurable C).aemeasurable).2 inferInstance

theorem sparseLaw_stationary (C : Config D) (Q₁ Q₀ : Measure (Grain C.width))
    [IsProbabilityMeasure Q₁] [IsProbabilityMeasure Q₀] : stationary (sparseLaw C Q₁ Q₀) := by
  intro a
  have p := sparseShift_preserving C Q₁ Q₀ a
  unfold sparseLaw
  rw [Measure.map_map (shift_measurable _) (renderSparse_measurable C)]
  have e : shift a ∘ renderSparse C=renderSparse C ∘ sparseShift a :=
    funext (fun w=>(renderSparse_shift C a w).symm)
  rw [e,←Measure.map_map (renderSparse_measurable C) p.measurable,p.map_eq]

theorem anchoredFlag_closed_sleeve (C : Config D) {u v : Geometry} {t k : RootField C} {x l r : ℤ}
    (h : rootAt C u x=some (l,r)) (H : ∀ a,l ≤ a → a ≤ r → u a=v a) (hr : t l=k l) :
    anchoredFlag C u t x=anchoredFlag C v k x := by
  have E : rootAt C v x=some (l,r) := cellAt_finite_agreement h (fun a au av=>by
    unfold marker
    rw [H a au av])
  obtain ⟨hl,hr',_,_,_⟩:=cellAt_some.mp h
  rw [anchoredFlag,h,anchoredFlag,E]
  change readTapeAt C t l (shapeOf C.rates u l r) (offset x l)=
    readTapeAt C k l (shapeOf C.rates v l r) (offset x l)
  rw [shapeOf_finite_agreement C.rates (by omega) H]
  unfold readTapeAt
  rw [hr]

theorem renderSparse_exact_finite_paint (C : Config D) {N j : ℕ} (jN : j < N) (s : C.width ≤ j+1)
    (w : SparseWorld C) (a : ℤ) :
    renderSparse C w (a+(j:ℤ)) =
      paintPrefix C.width (fun k : Fin N=>bottomMark C w.1 (a+k.val))
        (fun k=>codeAt C w (a+k.val)) (fun k i=>payloadAt C w (a+k.val) i) j :=
  paintZ_finite_restriction jN s a (bottomMark C w.1) (codeAt C w) (payloadAt C w)

def agreesOnSites {C : Config D} (J : Finset ℤ) (w v : SparseWorld C) : Prop :=
  ∀ k∈J, w.1 k=v.1 k ∧ w.2.1 k=v.2.1 k ∧ w.2.2 k=v.2.2 k

theorem render_eq_on_exact_sleeve (C : Config D) (w v : SparseWorld C) (x : ℤ)
    (eq : ∀ k∈sleeve C.width x, w.1 k=v.1 k)
    (root_eq : ∀ k∈sleeve C.width x,
      anchoredFlag C w.1 w.2.1 k=anchoredFlag C v.1 v.2.1 k)
    (leaf_eq : ∀ k∈sleeve C.width x, w.2.2 k=v.2.2 k) :
    renderSparse C w x=renderSparse C v x := by
  have L : liveStarts C.width (bottomMark C w.1) x=liveStarts C.width (bottomMark C v.1) x := by
    ext k
    simp only [liveStarts,Finset.mem_filter]
    constructor <;> rintro ⟨hk,hm⟩ <;> refine ⟨hk,?_⟩
    · simpa only [bottomMark,marker,eq k hk] using hm
    · simpa only [bottomMark,marker,eq k hk] using hm
  have z : latest C.width (bottomMark C w.1) x=latest C.width (bottomMark C v.1) x := by
    unfold latest
    rw [L]
  unfold renderSparse paintZ
  rw [←z]
  cases h : latest C.width (bottomMark C w.1) x with
  | none => rfl
  | some k =>
    have hs := (latest_spec h).1
    simp only [codeAt,payloadAt,root_eq k hs,leaf_eq k hs]

theorem native_window_has_exact_finite_support (C : Config D)
    (Q₁ Q₀ : Measure (Grain C.width)) [IsProbabilityMeasure Q₁] [IsProbabilityMeasure Q₀]
    (a : ℤ) (M : ℕ) :
    ∀ᵐ w ∂sparseWorldLaw C Q₁ Q₀, ∃ J : Finset ℤ, ∀ v : SparseWorld C,
      agreesOnSites J w v→view a M (renderSparse C w)=view a M (renderSparse C v) := by
  have F : ∀ᵐ u ∂uniformLine,∀ x : ℤ,∃ l r,rootAt C u x=some (l,r) := by
    filter_upwards [native_all_cells_finite (fun _ : Unit=>C.rates (Fin.last D))
      (fun _=>C.topPositive)] with u hu x
    obtain ⟨l,r,h⟩:=hu () x
    exact ⟨l,r,cellAt_some.mpr h⟩
  have mapF : (sparseWorldLaw C Q₁ Q₀).map Prod.fst=uniformLine := by
    unfold sparseWorldLaw
    rw [Measure.map_fst_prod,measure_univ,one_smul]
  have W : ∀ᵐ w ∂sparseWorldLaw C Q₁ Q₀,∀ x : ℤ,∃ l r,rootAt C w.1 x=some (l,r) :=
    (show MeasurePreserving Prod.fst (sparseWorldLaw C Q₁ Q₀) uniformLine from
      ⟨measurable_fst,mapF⟩).quasiMeasurePreserving.ae F
  filter_upwards [W] with w hw
  let K := Finset.univ.biUnion fun i : Fin M=>sleeve C.width (a+i.val)
  let b := fun k=>(rootAt C w.1 k).getD (k,k)
  let J := K∪K.biUnion (fun k=>Finset.Icc (b k).1 (b k).2)
  refine ⟨J,?_⟩
  intro v eq
  funext i
  have incl (k : ℤ) (hk : k∈sleeve C.width (a+i.val)) : k∈K :=
    Finset.mem_biUnion.mpr ⟨i,mem_univ _,hk⟩
  have U (k : ℤ) (hk : k∈sleeve C.width (a+i.val)) : k∈J :=
    Finset.mem_union_left _ (incl k hk)
  apply render_eq_on_exact_sleeve
  · exact fun k hk=>(eq k (U k hk)).1
  · intro k hk
    obtain ⟨l,r,h⟩:=hw k
    have e : b k=(l,r) := by simp [b,h]
    have add (j : ℤ) (jl : l≤j) (jr : j≤r) : j∈J :=
      Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨k,incl k hk,by
        rw [e]
        exact Finset.mem_Icc.mpr ⟨jl,jr⟩⟩)
    have hlr := cellAt_some.mp h
    exact anchoredFlag_closed_sleeve C h (fun j jl jr=>(eq _ (add j jl jr)).1)
      (eq l (add l le_rfl (by have :=hlr.1;have :=hlr.2.1;omega))).2.1
  · exact fun k hk=>(eq k (U k hk)).2.2

end
end C186AS
