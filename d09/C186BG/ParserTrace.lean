module
public import C186BF.ShapeKernel

@[expose] public section


/-! Record the actual ordered subparser with physical offsets. Each
recursive visit obtains its own level and start even when adjacent
levels share a start. The trace is tied to the existing parser tree. -/
namespace C186BG
open Set Finset C186AR C186AL C186AS C186AN
open scoped Classical C186AR C186AS
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

inductive PhysicalTrace {p : ℝ} (marks : ℕ→ℕ→Bool) :
    (d l r : ℕ) → PacketTree p → Type 1 where
  | leaf {l r} (walls : Walls (marks 0) l r) : PhysicalTrace marks 0 l r .leaf
  | node {k l r m} (walls : Walls (marks (k+1)) l r)
      (d : NodeData p m) (cs : Fin (m+1)→PacketTree p)
      (a b : Fin (m+1)→ℕ)
      (contains : ∀ i,l≤a i ∧ b i≤r)
      (order : ∀ i j,i<j → b i≤a j)
      (children : ∀ i, PhysicalTrace marks k (a i) (b i) (cs i)) :
      PhysicalTrace marks (k+1) l r (.node m d cs)

/-- The actual parser's subtrees occur in the true sorted marker
order and use their own exact bracket, not independently clipped
or reselected endpoints. -/
def parserTrace (s : ℕ) (s0 : 0<s) (marks : ℕ→ℕ→Bool)
    (nested : ∀ k x,marks (k+1) x=true → marks k x=true) :
    ∀ k l r (w : Walls (marks k) l r),
      PhysicalTrace marks k l r (parseCore s s0 marks nested k l r w).tree
  | 0,_,_,w => .leaf w
  | k+1,l,r,w => by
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
    have ord (i j : Fin (m+1)) (ij : i<j) : b i≤a j := by
      apply nextCut_le (ha i).2.1 hi
      · exact e.strictMono ij
      · exact (ha j).2.1.le
      · exact (ha j).2.2
    change PhysicalTrace marks (k+1) l r (.node m (rootNode s m (r-l) s0) cs)
    exact .node w _ cs a b (fun i=>⟨(ha i).1,(hb i).2.1⟩) ord
      (fun i=>parserTrace s s0 marks nested k (a i) (b i) (cwall i))

def NodePath {p : ℝ} : PacketTree p→Type
  | .leaf=>Unit
  | .node m _ cs=>Option (Σ j : Fin (m+1),NodePath (cs j))

def nodeInterval {p : ℝ} {marks : ℕ→ℕ→Bool} {d l r : ℕ} {T : PacketTree p}
    (P : PhysicalTrace marks d l r T) (v : NodePath T) : ℕ×ℕ×ℕ :=
  match P,v with
  | .leaf _,_ => (0,l,r)
  | .node _ _ _ _ _ _ _ _,none => (d,l,r)
  | .node _ _ _ _ _ _ _ cs,some q => nodeInterval (cs q.1) q.2

theorem native_node_interval {p : ℝ} {marks : ℕ→ℕ→Bool} {d l r : ℕ} {T : PacketTree p}
    (P : PhysicalTrace marks d l r T) (v : NodePath T) :
    let (k,a,b) := nodeInterval P v
    k≤d ∧ l≤a ∧ b≤r ∧ Walls (marks k) a b := by
  induction P with
  | leaf w => exact ⟨le_rfl,le_rfl,le_rfl,w⟩
  | node w d cs a b contains order children ih =>
    cases v with
    | none=> exact ⟨le_rfl,le_rfl,le_rfl,w⟩
    | some q=>
      obtain ⟨j,path⟩:=q
      have h := ih j path
      exact ⟨(h.1).trans (Nat.le_succ _),(contains j).1.trans h.2.1,h.2.2.1.trans (contains j).2,h.2.2.2⟩

def nodeAddress {p : ℝ} {marks : ℕ→ℕ→Bool} {d l r : ℕ} {T : PacketTree p}
    (anchor : ℤ) (P : PhysicalTrace marks d l r T) (v : NodePath T) : ℕ×ℤ :=
  let (k,a,_) := nodeInterval P v
  (k,anchor+(a:ℤ))

/-- Distinct visits to one physical nested parser cannot alias on
(level, start). Sibling subtrees have disjoint start intervals, and
the repeated ancestor start is separated by its actual level. -/
theorem native_node_address_injective {p : ℝ} {marks : ℕ→ℕ→Bool} {d l r : ℕ} {T : PacketTree p}
    (anchor : ℤ) (P : PhysicalTrace marks d l r T) : Function.Injective (nodeAddress anchor P) := by
  induction P with
  | leaf w => intro x y _;exact Subsingleton.elim (α:=Unit) x y
  | @node k l r m w d cs a b contains order children ih =>
    intro x y h
    cases x with
    | none=>
      cases y with
      | none=>rfl
      | some q=>
        have hi := (native_node_interval (children q.1) q.2).1
        have e : k+1=(nodeInterval (children q.1) q.2).1 := congrArg Prod.fst h
        omega
    | some q=>
      cases y with
      | none=>
        have hi := (native_node_interval (children q.1) q.2).1
        have e : (nodeInterval (children q.1) q.2).1=k+1 := congrArg Prod.fst h
        omega
      | some v=>
        have eq : nodeAddress anchor (children q.1) q.2=nodeAddress anchor (children v.1) v.2 := h
        have n : (nodeInterval (children q.1) q.2).2.1=(nodeInterval (children v.1) v.2).2.1 := by
          have z : anchor+((nodeInterval (children q.1) q.2).2.1:ℤ)=
              anchor+((nodeInterval (children v.1) v.2).2.1:ℤ) := congrArg Prod.snd eq
          omega
        have Q := native_node_interval (children q.1) q.2
        have V := native_node_interval (children v.1) v.2
        have eqi : q.1=v.1 := by
          rcases lt_trichotomy q.1 v.1 with qr|qr|qr
          · exact False.elim ((ne_of_lt (Q.2.2.2.1.trans_le
              (Q.2.2.1.trans ((order _ _ qr).trans V.2.1)))) n)
          · exact qr
          · exact False.elim ((ne_of_lt (V.2.2.2.1.trans_le
              (V.2.2.1.trans ((order _ _ qr).trans Q.2.1)))) n.symm)
        obtain ⟨i,q⟩:=q
        obtain ⟨j,v⟩:=v
        change i=j at eqi
        subst j
        have e := ih i eq
        change q=v at e
        cases e
        rfl

def physicalRootTrace (C : Config D) {u : Geometry} {x l r : ℤ}
    (br : rootAt C u x=some (l,r)) :
    let c := shapeOf C.rates u l r
    PhysicalTrace (table c) D 0 c.1 (shapeTree C.s C.s0 c) := by
  let c := shapeOf C.rates u l r
  have good : admissible c := actual_shape_admissible C.rates C.descending (cellAt_some.mp br)
  dsimp only
  change PhysicalTrace (table c) D 0 c.1 (shapeTree C.s C.s0 c)
  rw [shapeTree,dite_eq_left good]
  exact parserTrace C.s C.s0 (table c) good.1 D 0 c.1 good.2

end
end C186BG
