module
public import C186AZ.NativeScale

@[expose] public section


/-! Random physical starts, root endpoints and actual pure readout.
All selections are deterministic measurable reads of the original
geometry and register, with no geometry resampling. -/
namespace C186BA
open Set MeasureTheory C186AR C186AL C186AQ C186AS C186AT C186AW C186AX
open scoped Classical ENNReal C186AS C186AR
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

theorem bottom_chosen_meas (C : Config R) (a : ℤ) (k : ℕ) :
    Measurable (bottomChosen C a k) := by
  let f (u : Geometry) (i : Fin C.width) := bottomMark C u (runSite a k false i)
  let g (v : Fin C.width→Bool) : ℤ :=
    let S := Finset.univ.filter fun i=>v i=true
    if h : S.Nonempty then runSite a k false (S.max' h) else runBase C.width a k
  have mf : Measurable f := Measurable.of_eval fun i=>
    (measurable_pi_apply _).comp (marker_measurable (C.rates 0))
  change Measurable (g ∘ f)
  exact (measurable_of_finite g).comp mf

def selectedStart (C : Config R) (a : ℤ) (n : ℕ) (u : Geometry) :
    bottomRuns C a n u→ℤ :=
  fun i=>bottomChosen C a i.1.val u

private theorem starts_fit (C : Config R) (a : ℤ) (n : ℕ) (u : Geometry)
    (i : bottomRuns C a n u) :
    CompletePrefix C u (selectedStart C a n u i) ∧
    runBase C.width a i.1.val≤selectedStart C a n u i ∧
    selectedStart C a n u i+(C.width:ℤ)≤runBase C.width a (i.1.val+1) :=
  bottom_run_certifies C a i.1.val u (Finset.mem_filter.mp i.2).2

private theorem run_base_mono (S : ℕ) (a : ℤ) : Monotone (runBase S a) := by
  intro k l kl
  unfold runBase
  have e : (k:ℤ)≤l := by exact_mod_cast kl
  exact add_le_add_right (mul_le_mul_of_nonneg_right e (by positivity)) _

theorem selected_start_injective (C : Config R) (a : ℤ) (n : ℕ) (u : Geometry) :
    Function.Injective (selectedStart C a n u) := by
  intro i j e
  apply Subtype.ext
  apply Fin.ext
  by_contra ne
  have width : (0:ℤ)<C.width := by exact_mod_cast C.positiveWidth
  let M := run_base_mono C.width a
  rcases lt_or_gt_of_ne ne with ij|ji
  · have W := (starts_fit C a n u i).2.2.trans
      ((M (Nat.succ_le_of_lt ij)).trans (starts_fit C a n u j).2.1)
    omega
  · have W := (starts_fit C a n u j).2.2.trans
      ((M (Nat.succ_le_of_lt ji)).trans (starts_fit C a n u i).2.1)
    omega

theorem selected_window_fit (C : Config R) (a : ℤ) (n N : ℕ) (fit : n*(3*C.width)≤N)
    (u : Geometry) (i : bottomRuns C a n u) :
    CompletePrefix C u (selectedStart C a n u i) ∧
      a≤selectedStart C a n u i ∧ selectedStart C a n u i+(C.width:ℤ)≤a+(N:ℤ) := by
  let M := run_base_mono C.width a
  have e : runBase C.width a n≤a+(N:ℤ) := by
    unfold runBase
    have z : (n:ℤ)*(3*(C.width:ℤ))≤N := by exact_mod_cast fit
    omega
  have g := starts_fit C a n u i
  refine ⟨g.1,?_,g.2.2.trans ((M (Nat.succ_le_of_lt i.1.isLt)).trans e)⟩
  exact ((show a=runBase C.width a 0 by simp [runBase]).le.trans
    (M (Nat.zero_le i.1.val))).trans g.2.1

def actualRootOn (C : Config R) (a : ℤ) (w : Geometry×RootField C) : Bool :=
  match rootAt C w.1 a with
  | none => false
  | some (l,r) =>
    let c := shapeOf C.rates w.1 l r
    decide (w.2 l c=(shapeActive C c).oneWord)

theorem actual_root_on_meas (C : Config R) (a : ℤ) : Measurable (actualRootOn C a) := by
  let key (w : Geometry×RootField C) := rootAt C w.1 a
  let test (v : Option Cell) (w : Geometry×RootField C) :=
    match v with
    | none => false
    | some (l,r) =>
      let c := shapeOf C.rates w.1 l r
      decide (w.2 l c=(shapeActive C c).oneWord)
  have mk : Measurable key := (cellAt_measurable (C.rates (Fin.last R)) a).comp measurable_fst
  change Measurable (fun w=>test (key w) w)
  apply switch_measurable mk test
  rintro (_|⟨l,r⟩)
  · exact measurable_const
  · let shape (w : Geometry×RootField C) := shapeOf C.rates w.1 l r
    let flag (c : Shape R) (w : Geometry×RootField C) :=
      decide (w.2 l c=(shapeActive C c).oneWord)
    change Measurable (fun w=>flag (shape w) w)
    apply switch_measurable ((shapeOf_measurable C.rates l r).comp measurable_fst) flag
    intro c
    exact (measurable_of_finite (fun z : RootRegister C c=>decide (z=(shapeActive C c).oneWord))).comp
      ((measurable_pi_apply c).comp ((measurable_pi_apply l).comp measurable_snd))

private theorem read_leaf_one {p b η : ℝ} (p0 : 0≤p) (p1 : p≤1)
    (b0 : 0<b) (b1 : b<1) (η0 : 0≤η) (T : PacketTree p) :
    ∀ i,readLeaf p0 p1 b0 b1 η0 T i (evaluate p0 p1 b0 b1 η0 T).oneWord=true := by
  induction T with
  | leaf => intro i;rfl
  | node m d cs ih => intro i;exact ih i.1 i.2

private theorem flag_on_registered {C : Config R} {u : Geometry} {s l r : ℤ}
    (root : rootAt C u s=some (l,r)) (v : RootField C)
    (h : v l (shapeOf C.rates u l r)=(shapeActive C (shapeOf C.rates u l r)).oneWord) :
    anchoredFlag C u v s=true := by
  unfold anchoredFlag readTapeAt
  rw [root]
  change readRegister C (shapeOf C.rates u l r) (offset s l) (v l (shapeOf C.rates u l r))=true
  rw [h]
  simp only [readRegister,dite_eq_left (offset_lt_cell root)]
  exact read_leaf_one _ _ _ _ _ _ _

theorem activated_physical_prefix {C : Config R} {u : Geometry} {s l r : ℤ}
    (complete : CompletePrefix C u s) (root : rootAt C u s=some (l,r))
    (v : Innovations C) (h : v.1 l (shapeOf C.rates u l r)=(shapeActive C (shapeOf C.rates u l r)).oneWord) :
    prefixObserved C (renderSparse C (u,v)) s=quietWord (v.2 s).2.1 := by
  have E (i : Fin C.width) : renderSparse C (u,v) (s+(i.val:ℤ))=some ((v.2 s).2.1 i) := by
    have on := flag_on_registered root v.1 h
    unfold renderSparse paintZ
    rw [show latest C.width (bottomMark C u) (s+(i.val:ℤ))=some s from
      complete_prefix_owner C u complete i]
    change (if codeAt C (u,v) s then some (payloadAt C (u,v) s ((s+(i.val:ℤ)-s).toNat)) else none)=_
    have e : ((s+(i.val:ℤ)-s).toNat)=i.val := by omega
    simp [codeAt,payloadAt,on,e,valueAt,i.isLt]
  simp only [prefixObserved,quietWord,E,Option.some.injEq]

def physicalReadyCount (C : Config R) (a : ℤ) (n : ℕ) (u : Geometry) (z : MarkedLine) : ℕ :=
  ((bottomRuns C a n u).filter fun i=>prefixObserved C z (bottomChosen C a i.val u)=true).card

theorem physical_ready_count_meas (C : Config R) (a : ℤ) (n : ℕ) :
    Measurable (fun w : Geometry×MarkedLine=>physicalReadyCount C a n w.1 w.2) := by
  let get (i : Fin n) (w : Geometry×MarkedLine) :=
    (bottomRun C a i.val w.1,prefixObserved C w.2 (bottomChosen C a i.val w.1))
  have g (i : Fin n) : Measurable (get i) := by
    apply ((bottom_run_measurable C a i.val).comp measurable_fst).prodMk
    exact switch_measurable ((bottom_chosen_meas C a i.val).comp measurable_fst)
      (fun s w=>prefixObserved C w.2 s) (fun s=>(prefix_observed_meas C s).comp measurable_snd)
  let count (v : Fin n→Bool×Bool) :=
    ((Finset.univ.filter fun i=> (v i).1=true).filter fun i=>(v i).2=true).card
  change Measurable (count ∘ (fun w i=>get i w))
  exact (measurable_of_finite count).comp (Measurable.of_eval g)

end
end C186BA
