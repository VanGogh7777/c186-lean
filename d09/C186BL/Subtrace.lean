module
public import C186BL.AbsoluteTrace

@[expose] public section


/-! A native ambient subtrace cut has the very same absolute typed
schedule as reparsing its own closed physical subcell. -/
namespace C186BL
open C186AR C186AL C186AN C186AS C186BG C186BH C186BI C186BJ C186BK
open scoped Classical C186AR C186AS
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2500000

def cutAbs {p : ℝ} {T : PacketTree p} (A : AbsTrace T) :
    (q : NodePath T)→AbsTrace (nodeTree T q) :=
  match A with
  | .leaf a b => fun _=>.leaf a b
  | .branch d cs k a b children => fun q=>match q with
    | none => .branch d cs k a b children
    | some v => cutAbs (children v.1) v.2

def absoluteBounds {p : ℝ} {T : PacketTree p} : AbsTrace T→ℕ×ℤ×ℤ
  | .leaf a b => (0,a,b)
  | .branch _ _ k a b _ => (k,a,b)

theorem normalize_cut_bounds (origin : ℤ) {f : ℕ→ℕ→Bool} {k l r : ℕ}
    {T : PacketTree p} (P : PhysicalTrace f k l r T) (q : NodePath T) :
    let u := nodeInterval P q
    absoluteBounds (cutAbs (normalizeTrace origin P) q)=
      (u.1,origin+(u.2.1:ℤ),origin+(u.2.2:ℤ)) := by
  induction P with
  | leaf=>rfl
  | node _ _ _ _ _ _ _ children ih =>
    cases q with
    | none=>simp [normalizeTrace,cutAbs,nodeInterval,absoluteBounds]
    | some v=>simpa only [normalizeTrace,cutAbs,nodeInterval] using ih v.1 v.2

def appendPath {p : ℝ} : (T : PacketTree p)→
  (q : NodePath T)→NodePath (nodeTree T q)→NodePath T
  | .leaf,_,_ => ()
  | .node _ _ _,none,u => u
  | .node _ _ cs,some q,u => some ⟨q.1,appendPath (cs q.1) q.2 u⟩

theorem append_tree {p : ℝ} (T : PacketTree p) (q : NodePath T) (j : NodePath (nodeTree T q)) :
    nodeTree T (appendPath T q j)=nodeTree (nodeTree T q) j := by
  induction T with
  | leaf=>rfl
  | node m d cs ih =>
    cases q with
    | none=>rfl
    | some v=>exact ih v.1 v.2 j

theorem append_abs_bounds {p : ℝ} {T : PacketTree p} (A : AbsTrace T)
    (q : NodePath T) (j : NodePath (nodeTree T q)) :
    absoluteBounds (cutAbs A (appendPath T q j))=absoluteBounds (cutAbs (cutAbs A q) j) := by
  induction A with
  | leaf=>rfl
  | branch d cs k a b children ih=>
    cases q with
    | none=>simp [cutAbs,appendPath]
    | some v=>simpa only [cutAbs,appendPath] using ih v.1 v.2 j

private theorem parsed_subtrace (s : ℕ) (s0 : 0<s) (f : ℕ→ℕ→Bool)
    (nf : ∀ k x,f (k+1) x=true → f k x=true) (origin : ℤ) (k l r : ℕ)
    (w : Walls (f k) l r) (q : NodePath (parseCore s s0 f nf k l r w).tree) :
    let v := parserTrace s s0 f nf k l r w
    let z := nodeInterval v q
    HEq (cutAbs (normalizeTrace origin v) q)
      (normalizeTrace origin (parserTrace s s0 f nf z.1 z.2.1 z.2.2 (native_node_interval v q).2.2.2)) := by
  induction k generalizing l r with
  | zero=>rfl
  | succ k ih =>
    let Z := f k
    have lo : Z l=true := nf k l w.2.1
    have hi : Z r=true := nf k r w.2.2.1
    let A := boundedMarks Z l r
    have ne : A.Nonempty := ⟨l,mem_boundedMarks.mpr ⟨le_rfl,w.1,lo⟩⟩
    let m := A.card-1
    have cc : A.card=m+1 := (Nat.sub_add_cancel (Finset.card_pos.mpr ne)).symm
    let e := A.orderIsoOfFin cc
    let a (j : Fin (m+1)) := (e j).val
    have ha (j : Fin (m+1)) : l≤a j ∧ a j<r ∧ Z (a j)=true := mem_boundedMarks.mp (e j).property
    let b (j : Fin (m+1)) := nextCut Z (ha j).2.1 hi
    have hb (j : Fin (m+1)) : a j<b j ∧ b j≤r ∧ Z (b j)=true ∧
        (∀ t,a j<t → t<b j → Z t=false) := nextCut_spec (ha j).2.1 hi
    let W (j : Fin (m+1)) : Walls Z (a j) (b j) :=
      ⟨(hb j).1,(ha j).2.2,(hb j).2.2.1,(hb j).2.2.2⟩
    let cs (j : Fin (m+1)) := (parseCore s s0 f nf k (a j) (b j) (W j)).tree
    change Option (Σ j : Fin (m+1),NodePath (cs j)) at q
    cases q with
    | none=>simp only [id,parserTrace,normalizeTrace,cutAbs,nodeInterval];rfl
    | some v=>simpa only [id,parserTrace,normalizeTrace,cutAbs,nodeInterval] using (ih (a v.1) (b v.1) (W v.1) v.2)

theorem native_subtrace_as_original_parse (C : Config D) {u : Geometry} {x l r : ℤ}
    (br : rootAt C u x=some (l,r)) (q : NodePath (NativeT C u l r)) :
    let c := shapeOf C.rates u l r
    let P := physicalRootTrace C br
    let z := nodeInterval P q
    HEq (cutAbs (normalizeTrace l P) q)
      (normalizeTrace l (parserTrace C.s C.s0 (table c)
        (table_nested C.rates C.descending u l r) z.1 z.2.1 z.2.2 (native_node_interval P q).2.2.2)) := by
  let c := shapeOf C.rates u l r
  have h : admissible c := actual_shape_admissible C.rates C.descending (cellAt_some.mp br)
  let T := (parsedShape C.s C.s0 c h).tree
  have e : NativeT C u l r=T := by unfold NativeT ActualTree shapeTree;rw [dite_eq_left h]
  let V := parserTrace C.s C.s0 (table c) h.1 D 0 c.1 h.2
  have et : physicalRootTrace C br=cast (congrArg (PhysicalTrace (table c) D 0 c.1) e.symm) V := rfl
  let n := table_nested C.rates C.descending u l r
  have move (T₁ T₂ : PacketTree (flagP C.s)) (E : T₁=T₂)
      (V₂ : PhysicalTrace (table c) D 0 c.1 T₂) (p : NodePath T₁) :
      let P := cast (congrArg (PhysicalTrace (table c) D 0 c.1) E.symm) V₂
      let z := nodeInterval P p
      let p₂ := cast (congrArg NodePath E) p
      let t := nodeInterval V₂ p₂
      HEq (cutAbs (normalizeTrace l P) p)
        (normalizeTrace l (parserTrace C.s C.s0 (table c) n z.1 z.2.1 z.2.2 (native_node_interval P p).2.2.2)) ↔
      HEq (cutAbs (normalizeTrace l V₂) p₂)
        (normalizeTrace l (parserTrace C.s C.s0 (table c) n t.1 t.2.1 t.2.2 (native_node_interval V₂ p₂).2.2.2)) := by
    subst T₂
    rfl
  dsimp only
  rw [et]
  exact (move _ _ e V q).mpr (parsed_subtrace C.s C.s0 (table c) h.1 l D 0 c.1 h.2
    (cast (congrArg NodePath e) q))

/-- On a genuine physical path, cutting the ambient ordered schedule
agrees with parsing the standalone local table at its own origin. -/
theorem native_subtrace_is_standalone (C : Config D) {u : Geometry} {x l r : ℤ}
    (br : rootAt C u x=some (l,r)) (q : NodePath (NativeT C u l r)) {y : ℤ}
    (br' : let z := pathInterval C br q
           rootAt (prefixConfig C (pathAddress C br q).1) u y=
              some (l+(z.2.1:ℤ),l+(z.2.2:ℤ))) :
    let z := pathInterval C br q
    HEq (cutAbs (normalizeTrace l (physicalRootTrace C br)) q)
      (normalizeTrace (l+(z.2.1:ℤ)) (physicalRootTrace _ br')) := by
  let c := shapeOf C.rates u l r
  let z := pathInterval C br q
  let k := (pathAddress C br q).1
  let a := z.2.1
  let b := z.2.2
  let A := prefixConfig C k
  let L := l+(a:ℤ)
  let R := l+(b:ℤ)
  let c' := shapeOf A.rates u L R
  have h : admissible c' := actual_shape_admissible A.rates A.descending (cellAt_some.mp br')
  have bound := native_node_interval (physicalRootTrace C br) q
  have WALL : Walls (table c z.1) a b := bound.2.2.2
  have ln : c'.1=b-a := by
    change ((l+(b:ℤ))-(l+(a:ℤ))).toNat=b-a
    omega
  have endN : a+c'.1=b := by rw [ln];have := WALL.1;omega
  have W : Walls (table c z.1) (a+0) (a+c'.1) := by
    rw [Nat.add_zero,endN]
    exact WALL
  have Q : crop c z.1 a b=c' := true_crop_shape C k u l r WALL.1.le bound.2.2.1
  have tabs (j t : ℕ) (jz : j≤z.1) (_ : 0≤t) (tr : t≤c'.1) :
      table c j (a+t)=table c' j t := by
    have eq : table c' j t=table (crop c z.1 a b) j t :=
      congrArg (fun S : Shape z.1=>table S j t) Q.symm
    have tt : t < (crop c z.1 a b).1+1 := by
      have K := congrArg (fun S : Shape z.1=>S.1) Q
      rw [K]
      exact Nat.lt_succ_of_le tr
    rw [eq,table_inside (Nat.lt_succ_of_le jz) tt]
    rfl
  have step := normalize_closed_rebase C.s C.s0 (table c) (table c')
    (table_nested C.rates C.descending u l r) h.1 l a z.1 0 c'.1 W h.2 tabs
  apply (native_subtrace_as_original_parse C br q).trans
  let S := {t : ℕ×ℕ // Walls (table c z.1) t.1 t.2}
  have e : (⟨(a,b),WALL⟩ : S)=⟨(a+0,a+c'.1),W⟩ :=
    Subtype.ext (Prod.ext (Nat.add_zero _).symm endN.symm)
  have left := congr_arg_heq (fun v : S=>normalizeTrace l (parserTrace C.s C.s0 (table c)
    (table_nested C.rates C.descending u l r) z.1 v.1.1 v.1.2 v.2)) e
  apply left.trans (step.trans ?_)
  let TT := (parsedShape A.s A.s0 c' h).tree
  have et : shapeTree A.s A.s0 c'=TT := by rw [shapeTree,dite_eq_left h]
  let PP := parserTrace A.s A.s0 (table c') h.1 k.val 0 c'.1 h.2
  have tr : physicalRootTrace A br'=cast (congrArg (PhysicalTrace (table c') k.val 0 c'.1) et.symm) PP := rfl
  rw [tr]
  have trans (T₁ T₂ : PacketTree (flagP C.s)) (E : T₁=T₂)
      (P : PhysicalTrace (table c') k.val 0 c'.1 T₂) :
      HEq (normalizeTrace L P)
        (normalizeTrace L (cast (congrArg (PhysicalTrace (table c') k.val 0 c'.1) E.symm) P)) := by
    subst T₂
    rfl
  exact trans _ _ et PP

end
end C186BL
