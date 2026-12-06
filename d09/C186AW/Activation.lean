module
public import C186AW.PurePrefix

@[expose] public section


/-! Protected activation of one actual sparse root at arbitrary
finite depth. The complete physical prefixes retain true coordinates;
only their independent post-flag emissions contribute a coin product. -/
namespace C186AW
open Set Finset MeasureTheory ProbabilityTheory C186AR C186AL C186AQ C186AS C186AT
open scoped Classical ENNReal C186AR C186AS
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 6900000
local instance activationPrimeTwo : Fact (Nat.Prime 2) := ⟨by decide⟩

private theorem all_one_leaf {p b η : ℝ} (p0 : 0≤p) (p1 : p≤1)
    (b0 : 0<b) (b1 : b<1) (η0 : 0≤η) (T : PacketTree p) :
    ∀ l,readLeaf p0 p1 b0 b1 η0 T l (evaluate p0 p1 b0 b1 η0 T).oneWord=true := by
  induction T with
  | leaf => intro l; rfl
  | node m d cs ih =>
    intro l
    exact ih l.1 l.2

/-- A literal complete prefix starts at a bottom marker and
has no competing bottom start in its interior. -/
def CompletePrefix (C : Config R) (u : Geometry) (s : ℤ) : Prop :=
  bottomMark C u s=true ∧ ∀ z∈Set.Ioo s (s+(C.width:ℤ)),bottomMark C u z=false

theorem complete_prefix_owner (C : Config R) (u : Geometry) {s : ℤ}
    (hs : CompletePrefix C u s) (i : Fin C.width) :
    geomLatest C (s+(i.val:ℤ)) u=some s := by
  apply latest_of_max (mem_sleeve.mpr _ ) hs.1
  · intro x hx mx
    by_contra! lt
    have f := (mem_sleeve.mp hx).1
    have h : (i.val:ℤ)<C.width := by exact_mod_cast i.isLt
    have n := hs.2 x ⟨lt,by omega⟩
    rw [n] at mx
    contradiction
  · constructor <;> have h : (i.val:ℤ)<C.width := by exact_mod_cast i.isLt
    · omega
    · omega

theorem distinct_complete_prefix_disjoint (C : Config R) (u : Geometry) {s t : ℤ}
    (hs : CompletePrefix C u s) (ht : CompletePrefix C u t) (ne : s≠t) :
    Disjoint (Set.Ico s (s+(C.width:ℤ))) (Set.Ico t (t+(C.width:ℤ))) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  rcases lt_or_gt_of_ne ne with sl|tl
  · have e := hs.2 t ⟨sl,hy.1.trans_lt hx.2⟩
    exact Bool.false_ne_true (e ▸ ht.1)
  · have e := ht.2 s ⟨tl,hx.1.trans_lt hy.2⟩
    exact Bool.false_ne_true (e ▸ hs.1)

private theorem all_one_at_root (C : Config R) (u : Geometry) {l r s : ℤ}
    (e : rootAt C u s=some (l,r)) (v : RootField C)
    (hv : v l (shapeOf C.rates u l r)=(shapeActive C (shapeOf C.rates u l r)).oneWord) :
    anchoredFlag C u v s=true := by
  unfold anchoredFlag readTapeAt
  rw [e]
  change readRegister C (shapeOf C.rates u l r) (offset s l) (v l (shapeOf C.rates u l r))=true
  rw [hv]
  simp only [readRegister,dite_eq_left (offset_lt_cell e)]
  exact all_one_leaf _ _ _ _ _ _ _

private theorem root_one_atom_lower (C : Config R) (shape : Shape R) (l : ℤ) :
    ENNReal.ofReal ((shapeActive C shape).certified*flagP C.s) ≤
      (tapedRoots C) {v | v l shape=(shapeActive C shape).oneWord} := by
  let A := shapeActive C shape
  let F (v : RootField C) := v l shape
  have mF : Measurable F := (measurable_pi_apply shape).comp (measurable_pi_apply l)
  have mone : MeasurableSet ({A.oneWord}:Set (RootRegister C shape)) := measurableSet_singleton _
  have e : (tapedRoots C) {v | v l shape=A.oneWord}=rootRegisterLaw C shape {A.oneWord} := by
    rw [←register_exact C l shape,Measure.map_apply mF mone]
    rfl
  rw [e]
  have lower := evaluated_all_on (flagP_nonneg C.s) (flagP_lt_one C.s0).le
    C.b0 C.b1 C.eta0 (shapeTree C.s C.s0 shape)
  apply (ENNReal.ofReal_le_ofReal lower).trans
  unfold rootRegisterLaw
  have q : ({A.oneWord}:Set (RootRegister C shape)) = {v | decide (v=A.oneWord)=true} := by ext v; simp
  rw [q,finiteWeight_event]
  simp [C186AL.ex,mul_ite]
  exact le_rfl

/-- Observation is of the actual marked physical prefix, not of its
hidden root or its abstract zero-coefficient certificate. -/
def prefixObserved (C : Config R) (z : MarkedLine) (s : ℤ) : Bool :=
  decide (∀ i : Fin C.width,z (s+(i.val:ℤ))=some false)

theorem prefix_observed_meas (C : Config R) (s : ℤ) : Measurable (fun z=>prefixObserved C z s) := by
  have m : MeasurableSet {z : MarkedLine | ∀ i : Fin C.width,z (s+(i.val:ℤ))=some false} := by
    have e : {z : MarkedLine | ∀ i : Fin C.width,z (s+(i.val:ℤ))=some false}=
        ⋂ i : Fin C.width,{z : MarkedLine | z (s+(i.val:ℤ))=some false} := by ext z; simp
    rw [e]
    exact MeasurableSet.iInter fun i => measurable_pi_apply (s+(i.val:ℤ)) (measurableSet_singleton _)
  have e : (fun z=>prefixObserved C z s)=(fun z : MarkedLine=>
      if ∀ i : Fin C.width,z (s+(i.val:ℤ))=some false then true else false) := by
    funext z
    by_cases h : ∀ i : Fin C.width,z (s+(i.val:ℤ))=some false <;> simp [prefixObserved,h]
  rw [e]
  exact Measurable.ite m measurable_const measurable_const

private theorem read_on_protected {C : Config R} {u : Geometry} {s l r : ℤ}
    (hs : CompletePrefix C u s) (root : rootAt C u s=some (l,r))
    (v : Innovations C) (hv : v.1 l (shapeOf C.rates u l r)=(shapeActive C (shapeOf C.rates u l r)).oneWord) :
    prefixObserved C (renderSparse C (u,v)) s=quietWord (v.2 s).2.1 := by
  have e (i : Fin C.width) :
      renderSparse C (u,v) (s+(i.val:ℤ))=some (((v.2 s).2.1) i) := by
    have on := all_one_at_root C u root v.1 hv
    unfold renderSparse paintZ
    rw [show latest C.width (bottomMark C u) (s+(i.val:ℤ))=some s from complete_prefix_owner C u hs i]
    change (if codeAt C (u,v) s then some (payloadAt C (u,v) s ((s+(i.val:ℤ)-s).toNat)) else none)=_
    have E : ((s+(i.val:ℤ)-s).toNat)=i.val := by omega
    simp [codeAt,payloadAt,on,E,valueAt,i.isLt]
  simp only [prefixObserved,quietWord,e,Option.some.injEq]

/-- Protected activation of the actual root register, followed by the
exact iid prefix coin law on its distinct valid starts. Valid at any
native finite depth and for every set of observed pure-prefix flags;
the geometry is held fixed here, never redrawn at a window boundary. -/
theorem native_fixed_geometry_sparse_prefix_lower (C : Config R) {q : ℕ} (hq : 0<q)
    (hS : C.width=2^q) (bit : BinaryRead q) (hb : bit≠0)
    {J : Type*} [Fintype J] {sites : J→ℤ} (inj : Function.Injective sites)
    (u : Geometry) (l r : ℤ) (fit : ∀ i,CompletePrefix C u (sites i))
    (root : ∀ i,rootAt C u (sites i)=some (l,r))
    {E : Set (J→Bool)} (mE : MeasurableSet E) :
    let a := actualFields q hq C.width hS
    let μ := innovationLaw C (flaggedWordLaw a bit) (unflaggedCodeLaw a bit)
    ENNReal.ofReal ((shapeActive C (shapeOf C.rates u l r)).certified*flagP C.s) *
        (Measure.pi (fun _ : J=>startCoin (pureUnit C.width C.positiveWidth))) E ≤
      μ {v | (fun i=>prefixObserved C (renderSparse C (u,v)) (sites i))∈E} := by
  dsimp only
  let a := actualFields q hq C.width hS
  let Q₁ := flaggedWordLaw a bit
  let Q₀ := unflaggedCodeLaw a bit
  let μ := innovationLaw C Q₁ Q₀
  let c := shapeOf C.rates u l r
  let B : Set (RootField C) := {v | v l c=(shapeActive C c).oneWord}
  let f (v : LeafField C) (i : J) := quietWord (v (sites i)).2.1
  have m : Measurable f := Measurable.of_eval fun i=>
    (measurable_of_finite (fun z : LeafSample C.width=>quietWord z.2.1)).comp (measurable_pi_apply _)
  let W : Set (LeafField C) := f ⁻¹' E
  have e : (leafFieldLaw C Q₁ Q₀) W=
      (Measure.pi (fun _ : J=>startCoin (pureUnit C.width C.positiveWidth))) E := by
    rw [←Measure.map_apply m mE,actual_pure_prefix_coins C hq hS bit hb inj]
  have incl : B ×ˢ W ⊆ {v : Innovations C |
      (fun i=>prefixObserved C (renderSparse C (u,v)) (sites i))∈E} := by
    rintro v ⟨bv,wv⟩
    change (fun i=>prefixObserved C (renderSparse C (u,v)) (sites i))∈E
    have same : (fun i=>prefixObserved C (renderSparse C (u,v)) (sites i))=f v.2 := by
      funext i
      exact read_on_protected (fit i) (root i) v bv
    rw [same]
    exact wv
  change _≤μ _
  calc
    _≤μ (B ×ˢ W) := by
      dsimp only [μ,innovationLaw]
      rw [Measure.prod_prod,e]
      exact mul_le_mul' (root_one_atom_lower C c l) le_rfl
    _≤_ := measure_mono incl

/-- Integrate the native conditional activation over an actual
measurable marker geometry event. The protected coefficient is for
the true enclosing root on that event, not for an independent
or window-clipped draw of the flags. -/
theorem native_geometry_sparse_prefix_lower (C : Config R) {q : ℕ} (hq : 0<q)
    (hS : C.width=2^q) (bit : BinaryRead q) (hb : bit≠0)
    {J : Type*} [Fintype J] {sites : J→ℤ} (inj : Function.Injective sites)
    (l r : ℤ) {G : Set Geometry} (mG : MeasurableSet G) {β : ℝ}
    (fit : ∀ u∈G,∀ i,CompletePrefix C u (sites i))
    (root : ∀ u∈G,∀ i,rootAt C u (sites i)=some (l,r))
    (cert : ∀ u∈G,β≤(shapeActive C (shapeOf C.rates u l r)).certified)
    {E : Set (J→Bool)} (mE : MeasurableSet E) :
    let a := actualFields q hq C.width hS
    let μ := sparseLaw C (flaggedWordLaw a bit) (unflaggedCodeLaw a bit)
    (ENNReal.ofReal (β*flagP C.s) *
        (Measure.pi (fun _ : J=>startCoin (pureUnit C.width C.positiveWidth))) E) * uniformLine G ≤
      μ {z | (fun i=>prefixObserved C z (sites i))∈E} := by
  dsimp only
  let a := actualFields q hq C.width hS
  let Q₁ := flaggedWordLaw a bit
  let Q₀ := unflaggedCodeLaw a bit
  let P := innovationLaw C Q₁ Q₀
  let f (z : MarkedLine) (i : J) := prefixObserved C z (sites i)
  let U : Set (SparseWorld C) := (f ∘ renderSparse C) ⁻¹' E
  let A := (Measure.pi (fun _ : J=>startCoin (pureUnit C.width C.positiveWidth))) E
  let B := ENNReal.ofReal (β*flagP C.s)*A
  have mf : Measurable f := Measurable.of_eval fun i=>prefix_observed_meas C (sites i)
  have mU : MeasurableSet U := (mf.comp (renderSparse_measurable C)) mE
  have inc (u : Geometry) :
      G.indicator (fun _=>B) u≤P (Prod.mk u ⁻¹' U) := by
    by_cases g : u∈G
    · rw [Set.indicator_of_mem g]
      exact (mul_le_mul' (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (cert u g) (flagP_nonneg _))) (le_refl A)).trans
        (native_fixed_geometry_sparse_prefix_lower C hq hS bit hb inj u l r (fit u g) (root u g) mE)
    · rw [Set.indicator_of_notMem g]
      exact bot_le
  change B*uniformLine G ≤ ((uniformLine.prod P).map (renderSparse C)) (f ⁻¹' E)
  rw [Measure.map_apply (renderSparse_measurable C) (mf mE)]
  change B*uniformLine G≤(uniformLine.prod P) U
  rw [Measure.prod_apply mU]
  calc
    _=(∫⁻ u,G.indicator (fun _=>B) u ∂uniformLine) := by
      rw [lintegral_indicator mG,lintegral_const,Measure.restrict_apply_univ]
    _≤_ := lintegral_mono inc

end
end C186AW
