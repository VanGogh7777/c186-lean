module
public import C186BL.Standalone

@[expose] public section


/-! The actual unmodified leaf flag is its own original physical
Bernoulli row at false, even if the geometry of its far wall changes. -/
namespace C186BM
open C186AR C186AL C186AQ C186AS C186BG C186BH C186BI C186BJ C186BK C186BL
open scoped Classical C186AR C186AS C186BF C186BG C186BH
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

private def here {p : ℝ} : (T : PacketTree p)→NodePath T
  | .leaf => ()
  | .node _ _ _ => none

private theorem append_here {p : ℝ} (T : PacketTree p) (q : NodePath T) :
    appendPath T q (here (nodeTree T q))=q := by
  induction T with
  | leaf=>cases q;rfl
  | node m d cs ih=>
    cases q with
    | none=>rfl
    | some v=>
      exact congrArg (fun i : NodePath (cs v.1)=>(some ⟨v.1,i⟩ : NodePath (.node m d cs))) (ih v.1 v.2)

private theorem tape_here (C : Config D) (T : PacketTree (flagP C.s)) (w : GeneTape C T)
    (q : NodePath T) :
    HEq (subTape C T w q (here (nodeTree T q))) (w q) :=
  (cast_heq _ _).trans (congr_arg_heq w (append_here T q))

private theorem raw_cut_value (C : Config D) (T : PacketTree (flagP C.s))
    (w : GeneTape C T) (v : LeafPath T) (n : ℕ)
    (e : nodeTree T (cutPath T v n)=.leaf) :
    cutFlag C T w v n=
      (cast (congrArg (GeneTape C) e) (subTape C T w (cutPath T v n))) () false := by
  induction T generalizing n with
  | leaf =>
    have h : subTape C (.leaf : PacketTree (flagP C.s)) w ()=w := by
      funext q
      cases q
      rfl
    change _=(cast (congrArg (GeneTape C) e) (subTape C .leaf w ())) () false
    rw [h]
    rfl
  | node m d cs ih =>
    cases n with
    | zero=>cases e
    | succ n=>
      let v₀ (j : NodePath (cs v.1)) : NodeSeed C (nodeTree (cs v.1) j) := w (some ⟨v.1,j⟩)
      exact ih v.1 v₀ v.2 n e

private theorem level_zero_leaf {p : ℝ} {T : PacketTree p} {f : ℕ→ℕ→Bool} {k l r : ℕ}
    (P : PhysicalTrace f k l r T) (q : NodePath T) (h : (nodeInterval P q).1=0) :
    nodeTree T q=.leaf := by
  induction P with
  | leaf=>rfl
  | node W d cs a b cont order children ih=>
    cases q with
    | none=>simp only [nodeInterval,Nat.add_one_ne_zero] at h
    | some v=>exact ih v.1 v.2 h

def rawFlag (C : Config D) (w : PhysicalUpdateField C) (s : ℤ) : Bool := (w (0,s)).1 false

def rawCode (C : Config D) (w : PhysicalUpdateField C) (t : LeafField C) (s : ℤ) : Bool :=
  rawFlag C w s || (t s).1

/-- The true terminal cut reads the raw leaf coin at the actual
physical left wall. The right wall need not be shared or known from
the shared side for this identity in a completed world. -/
theorem native_terminal_cut_is_raw (C : Config D) {u : Geometry} {x l r : ℤ}
    (br : rootAt C u x=some (l,r)) (w : PhysicalUpdateField C) :
    nativeCutFlag C br w D=rawFlag C w (cutBounds C br D).1 := by
  let T := NativeT C u l r
  let p := cutPath T (nativeRoute C br) D
  let S := nodeTree T p
  let τ := nativeTape C br w
  let eL : cutLevel C br D=0 :=
    Fin.ext ((native_cut_is_actual_cell C br D).1.trans (Nat.sub_self D))
  have e : S=.leaf := level_zero_leaf (physicalRootTrace C br) p (congrArg Fin.val eL)
  have H (V : PacketTree (flagP C.s)) (ev : V=.leaf) (g : GeneTape C V) :
      HEq ((cast (congrArg (GeneTape C) ev) g) ()) (g (here V)) := by subst V;rfl
  have tf := (H S e (subTape C T τ p)).trans (tape_here C T τ p)
  let a := pathAddress C br p
  have projection (V : PacketTree (flagP C.s)) (ev : V=.leaf)
      (h : V=shapeTree C.s C.s0 (pathShape C br p)) :
      HEq (projectNode C a (pathShape C br p) V h (w a)) (w a).1 := by subst V;rfl
  have pf : HEq (τ p) (w a).1 := projection S e (native_path_relative_shape C br p)
  have F : (((cast (congrArg (GeneTape C) e) (subTape C T τ p)) ()) : Bool→Bool)=(w a).1 :=
    eq_of_heq (tf.trans pf)
  have Q := raw_cut_value C T τ (nativeRoute C br) D e
  rw [F] at Q
  change nativeCutFlag C br w D=(w a).1 false at Q
  have ea : a=(0,(cutBounds C br D).1) := Prod.ext eL rfl
  rw [ea] at Q
  exact Q

theorem terminal_bottom_cell (C : Config D) {u : Geometry} {x l r : ℤ}
    (b : rootAt C u x=some (l,r)) :
    cellAt (bottomMark C u) x=some (cutBounds C b D) := by
  have E : cutLevel C b D=0 := Fin.ext ((native_cut_is_actual_cell C b D).1.trans (Nat.sub_self D))
  have P : rootAt (prefixConfig C (cutLevel C b D)) u x=some (cutBounds C b D) :=
    (native_cut_is_actual_cell C b D).2
  rw [E] at P
  exact P

theorem same_left_bottom_start (C : Config D) {u U : Geometry} {x l r L R h : ℤ}
    (b : rootAt C u x=some (l,r)) (B : rootAt C U x=some (L,R))
    (xh : x≤h) (geom : ∀ y,y≤h → u y=U y) :
    (cutBounds C b D).1=(cutBounds C B D).1 := by
  let a := (cutBounds C b D).1
  let A := (cutBounds C B D).1
  have P := cellAt_some.mp (terminal_bottom_cell C b)
  have Q := cellAt_some.mp (terminal_bottom_cell C B)
  have atX (y : ℤ) (yh : y≤h) : bottomMark C u y=bottomMark C U y := by
    unfold bottomMark marker
    rw [geom y yh]
  change a=A
  rcases lt_trichotomy a A with lt|eq|gt
  · have hy : A≤h := Q.1.trans xh
    have e := P.2.2.2.2 A lt (Q.1.trans_lt P.2.1)
    have H : bottomMark C U A=true := Q.2.2.1
    rw [atX A hy,H] at e
    contradiction
  · exact eq
  · have hy : a≤h := P.1.trans xh
    have e := Q.2.2.2.2 a gt (P.1.trans_lt Q.2.1)
    have H : bottomMark C u a=true := P.2.2.1
    rw [←atX a hy,H] at e
    contradiction

/-- Equality of the raw base flag on the shared left is independent
of whether the completions agree on its right wall. -/
theorem shared_left_terminal_flags (C : Config D) {u U : Geometry} {x l r L R h : ℤ}
    (b : rootAt C u x=some (l,r)) (B : rootAt C U x=some (L,R))
    (w v : PhysicalUpdateField C) (xh : x≤h)
    (geom : ∀ y,y≤h → u y=U y) (tape : ∀ j : PhysicalNode D,j.2≤h → w j=v j) :
    nativeCutFlag C b w D=nativeCutFlag C B v D := by
  rw [native_terminal_cut_is_raw,native_terminal_cut_is_raw,←same_left_bottom_start C b B xh geom]
  unfold rawFlag
  exact congrArg (fun p=>p.1 false) (tape (0,(cutBounds C b D).1)
    ((cellAt_some.mp (terminal_bottom_cell C b)).1.trans xh))

end
end C186BM
