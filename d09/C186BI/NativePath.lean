module
public import C186BH.CommonTape

@[expose] public section


/-! The canonical native trace is recursively aligned to its exact
ordered subparsers, including the actual local closed physical shape. -/
namespace C186BI
open Set Finset C186AR C186AL C186AN C186AS C186BG C186BH
open scoped Classical C186AR C186AS
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

/-- At a canonical native parser path, rerunning the original
subparser at its recorded level/start/end returns that very subtree.
This is not asserted of arbitrary interval-labelled trees. -/
theorem native_path_subparser (s : ℕ) (s0 : 0<s) (marks : ℕ→ℕ→Bool)
    (nested : ∀ k x,marks (k+1) x=true → marks k x=true) (d l r : ℕ)
    (w : Walls (marks d) l r) (q : NodePath (parseCore s s0 marks nested d l r w).tree) :
    let P := parserTrace s s0 marks nested d l r w
    let v := nodeInterval P q
    nodeTree (parseCore s s0 marks nested d l r w).tree q =
      (parseCore s s0 marks nested v.1 v.2.1 v.2.2 (native_node_interval P q).2.2.2).tree := by
  induction d generalizing l r with
  | zero => rfl
  | succ k ih =>
    let Z := marks k
    have lr := w.1
    have lo : Z l=true := nested k l w.2.1
    have hi : Z r=true := nested k r w.2.2.1
    let A := boundedMarks Z l r
    have ne : A.Nonempty := ⟨l,mem_boundedMarks.mpr ⟨le_rfl,lr,lo⟩⟩
    let m := A.card-1
    have cc : A.card=m+1 := (Nat.sub_add_cancel (card_pos.mpr ne)).symm
    let e := A.orderIsoOfFin cc
    let a (j : Fin (m+1)) : ℕ := (e j).val
    have ha (j : Fin (m+1)) : l≤a j ∧ a j<r ∧ Z (a j)=true :=
      mem_boundedMarks.mp (e j).property
    let b (j : Fin (m+1)) : ℕ := nextCut Z (ha j).2.1 hi
    have hb (j : Fin (m+1)) : a j<b j ∧ b j≤r ∧ Z (b j)=true ∧
        (∀ t,a j<t → t<b j → Z t=false) := nextCut_spec (ha j).2.1 hi
    let cwall (j : Fin (m+1)) : Walls Z (a j) (b j) :=
      ⟨(hb j).1,(ha j).2.2,(hb j).2.2.1,(hb j).2.2.2⟩
    let cs (j : Fin (m+1)) := (parseCore s s0 marks nested k (a j) (b j) (cwall j)).tree
    change Option (Σ j : Fin (m+1),NodePath (cs j)) at q
    cases q with
    | none => rfl
    | some q =>
      obtain ⟨i,p⟩:=q
      exact ih (a i) (b i) (cwall i) p

abbrev ActualTree (C : Config D) (u : Geometry) (l r : ℤ) :=
  shapeTree C.s C.s0 (shapeOf C.rates u l r)

def pathInterval (C : Config D) {u : Geometry} {x l r : ℤ}
    (br : rootAt C u x=some (l,r)) (q : NodePath (ActualTree C u l r)) : ℕ×ℕ×ℕ :=
  nodeInterval (physicalRootTrace C br) q

theorem root_path_uses_subparser (C : Config D) {u : Geometry} {x l r : ℤ}
    (br : rootAt C u x=some (l,r)) (q : NodePath (ActualTree C u l r)) :
    let v := pathInterval C br q
    nodeTree (ActualTree C u l r) q =
      (parseCore C.s C.s0 (table (shapeOf C.rates u l r))
        (table_nested C.rates C.descending u l r) v.1 v.2.1 v.2.2
          (native_node_interval (physicalRootTrace C br) q).2.2.2).tree := by
  let c := shapeOf C.rates u l r
  have h : admissible c := actual_shape_admissible C.rates C.descending (cellAt_some.mp br)
  let T := (parseCore C.s C.s0 (table c)
    (table_nested C.rates C.descending u l r) D 0 c.1 h.2).tree
  have e : ActualTree C u l r=T := by unfold ActualTree shapeTree;rw [dite_eq_left h];rfl
  let V := parserTrace C.s C.s0 (table c) (table_nested C.rates C.descending u l r) D 0 c.1 h.2
  have H (T₁ T₂ : PacketTree (flagP C.s)) (E : T₁=T₂)
      (V₂ : PhysicalTrace (table c) D 0 c.1 T₂) (p : NodePath T₁) :
      let P := cast (congrArg (PhysicalTrace (table c) D 0 c.1) E.symm) V₂
      let v := nodeInterval P p
      nodeTree T₁ p =
        (parseCore C.s C.s0 (table c) (table_nested C.rates C.descending u l r)
          v.1 v.2.1 v.2.2 (native_node_interval P p).2.2.2).tree ↔
      (let p₂ := cast (congrArg NodePath E) p
       let v₂ := nodeInterval V₂ p₂
       nodeTree T₂ p₂ =
        (parseCore C.s C.s0 (table c) (table_nested C.rates C.descending u l r)
          v₂.1 v₂.2.1 v₂.2.2 (native_node_interval V₂ p₂).2.2.2).tree) := by
    subst T₂
    rfl
  have tr : physicalRootTrace C br=cast (congrArg (PhysicalTrace (table c) D 0 c.1) e.symm) V := by
    unfold physicalRootTrace
    rfl
  change (let v := nodeInterval (physicalRootTrace C br) q
          nodeTree (ActualTree C u l r) q =
            (parseCore C.s C.s0 (table c) (table_nested C.rates C.descending u l r)
             v.1 v.2.1 v.2.2 (native_node_interval (physicalRootTrace C br) q).2.2.2).tree)
  rw [tr]
  let q₂ : NodePath T := cast (congrArg NodePath e) q
  exact (H _ _ e V q).mpr (native_path_subparser C.s C.s0 (table c)
    (table_nested C.rates C.descending u l r) D 0 c.1 h.2 q₂)

def pathAddress (C : Config D) {u : Geometry} {x l r : ℤ}
    (br : rootAt C u x=some (l,r)) (q : NodePath (ActualTree C u l r)) : PhysicalNode D :=
  (⟨(pathInterval C br q).1,Nat.lt_succ_of_le (native_node_interval (physicalRootTrace C br) q).1⟩,
    l+((pathInterval C br q).2.1:ℤ))

def pathShape (C : Config D) {u : Geometry} {x l r : ℤ}
    (br : rootAt C u x=some (l,r)) (q : NodePath (ActualTree C u l r)) :
    Shape (pathAddress C br q).1.val :=
  let loc := pathAddress C br q
  let A := prefixConfig C loc.1
  shapeOf A.rates u loc.2 (l+((pathInterval C br q).2.2:ℤ))

/-- The true canonical path and the local physical shape select
an identical native tree. -/
theorem native_path_relative_shape (C : Config D) {u : Geometry} {x l r : ℤ}
    (br : rootAt C u x=some (l,r)) (q : NodePath (ActualTree C u l r)) :
    nodeTree (ActualTree C u l r) q =
      shapeTree C.s C.s0 (pathShape C br q) := by
  let P := physicalRootTrace C br
  let v := pathInterval C br q
  have spec := native_node_interval P q
  exact (root_path_uses_subparser C br q).trans
    (physical_local_subparser C (pathAddress C br q).1 u l r spec.2.2.1 spec.2.2.2)

end
end C186BI
