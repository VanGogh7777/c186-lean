module
public import C186AS.Cell
public import C186AN.TwoLevelLaw
public import C186AQ.Leaves
public import Mathlib.Data.Finset.Sort

@[expose] public section


/-! Literal ordered tree parser at arbitrary finite depth, on offsets from
the whole actual root. Every leaf path corresponds to consecutive physical
bottom markers, not to a clipped or independently redrawn descendant. -/
namespace C186AS
open Finset Set C186AR C186AL C186AN C186AQ
open scoped Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3400000

def boundedMarks (z : ℕ → Bool) (l r : ℕ) : Finset ℕ :=
  (Finset.Ico l r).filter (fun k=>z k=true)

theorem mem_boundedMarks {z : ℕ → Bool} {l r k : ℕ} :
    k∈boundedMarks z l r ↔ l ≤ k ∧ k < r ∧ z k=true := by
  simp [boundedMarks,and_assoc]

def following (z : ℕ → Bool) (l r : ℕ) : Finset ℕ :=
  (Finset.Ioc l r).filter (fun k=>z k=true)

theorem mem_following {z : ℕ → Bool} {l r k : ℕ} :
    k∈following z l r ↔ l < k ∧ k ≤ r ∧ z k=true := by
  simp [following,and_assoc]

def nextCut (z : ℕ → Bool) {l r : ℕ} (lt : l < r) (hr : z r=true) : ℕ :=
  (following z l r).min' ⟨r,mem_following.mpr ⟨lt,le_rfl,hr⟩⟩

theorem nextCut_spec {z : ℕ → Bool} {l r : ℕ} (lt : l < r) (hr : z r=true) :
    let y:=nextCut z lt hr
    l < y ∧ y ≤ r ∧ z y=true ∧ (∀ q,l < q → q < y → z q=false) := by
  have e := mem_following.mp (Finset.min'_mem (following z l r) ⟨r,mem_following.mpr ⟨lt,le_rfl,hr⟩⟩)
  refine ⟨e.1,e.2.1,e.2.2,?_⟩
  intro q lq qy
  by_cases zq : z q = true
  · have le : nextCut z lt hr ≤ q :=
      Finset.min'_le _ _ (mem_following.mpr ⟨lq,qy.le.trans e.2.1,zq⟩)
    omega
  · simpa using zq

theorem nextCut_le {z : ℕ → Bool} {l r q : ℕ} (lt : l < r) (hr : z r=true)
    (lq : l < q) (qr : q ≤ r) (zq : z q=true) : nextCut z lt hr ≤ q :=
  Finset.min'_le _ _ (mem_following.mpr ⟨lq,qr,zq⟩)

def lastCut (z : ℕ → Bool) {l r i : ℕ} (hl : z l=true) (li : l ≤ i) (ir : i < r) :
    ↥(boundedMarks z l r) := by
  let A := (boundedMarks z l r).filter (fun k=>k ≤ i)
  have ne : A.Nonempty :=
    ⟨l,mem_filter.mpr ⟨mem_boundedMarks.mpr ⟨le_rfl,li.trans_lt ir,hl⟩,li⟩⟩
  exact ⟨A.max' ne,(mem_filter.mp (max'_mem A ne)).1⟩

theorem lastCut_le_pos {z : ℕ → Bool} {l r i : ℕ} (hl : z l=true) (li : l ≤ i) (ir : i < r) :
    (lastCut z hl li ir).val ≤ i := by
  let A := (boundedMarks z l r).filter (fun k=>k ≤ i)
  have ne : A.Nonempty :=
    ⟨l,mem_filter.mpr ⟨mem_boundedMarks.mpr ⟨le_rfl,li.trans_lt ir,hl⟩,li⟩⟩
  change A.max' ne ≤ i
  exact (mem_filter.mp (max'_mem A ne)).2

theorem pos_lt_next_of_last {z : ℕ → Bool} {l r i : ℕ}
    (hl : z l=true) (hr : z r=true) (li : l ≤ i) (ir : i < r) :
    let x:=lastCut z hl li ir
    i < nextCut z (mem_boundedMarks.mp x.property).2.1 hr := by
  intro x
  let q := nextCut z (mem_boundedMarks.mp x.property).2.1 hr
  have hq:=nextCut_spec (mem_boundedMarks.mp x.property).2.1 hr
  by_contra! h
  have qb : q∈(boundedMarks z l r).filter (fun k=>k ≤ i) :=
    mem_filter.mpr ⟨mem_boundedMarks.mpr ⟨(mem_boundedMarks.mp x.property).1.trans hq.1.le,
       h.trans_lt ir,hq.2.2.1⟩,h⟩
  have B : q ≤ x.val := Finset.le_max' _ _ qb
  exact (not_lt_of_ge B) hq.1

/-- 'Walls' is the actual consecutive-cell assertion at one geometric
level, not a uniform bound on its random length. -/
def Walls (z : ℕ → Bool) (l r : ℕ) : Prop :=
  l < r ∧ z l=true ∧ z r=true ∧ ∀ j,l < j → j < r → z j=false

def table (c : Shape D) (k x : ℕ) : Bool :=
  if hk : k < D+1 then if hx : x < c.1+1 then c.2 ⟨k,hk⟩ ⟨x,hx⟩ else false else false

theorem table_inside {c : Shape D} {k x : ℕ} (hk : k < D+1) (hx : x < c.1+1) :
    table c k x=c.2 ⟨k,hk⟩ ⟨x,hx⟩ := by simp only [table,dite_eq_left hk,dite_eq_left hx]

def Descending (ρ : Fin (D+1) → UnitRate) : Prop :=
  ∀ i j,i ≤ j → (ρ j:ℝ) ≤ (ρ i:ℝ)

theorem table_nested {D : ℕ} (ρ : Fin (D+1) → UnitRate) (hρ : Descending ρ)
    (u : ℤ → ℝ) (l r : ℤ) :
    ∀ k x,table (shapeOf ρ u l r) (k+1) x=true → table (shapeOf ρ u l r) k x=true := by
  intro k x h
  by_cases hk : k+1 < D+1
  · by_cases hx : x < (shapeOf ρ u l r).1+1
    · rw [table_inside hk hx] at h
      rw [table_inside (by omega : k < D+1) hx]
      exact marker_shared_nested (hρ ⟨k,by omega⟩ ⟨k+1,hk⟩ (by change k ≤ k+1; omega)) _ _ h
    · have z : table (shapeOf ρ u l r) (k+1) x=false := by simp [table,hk,hx]
      rw [z] at h
      contradiction
  · have z : table (shapeOf ρ u l r) (k+1) x=false := by simp [table,hk]
    rw [z] at h
    contradiction

theorem table_root_walls {D : ℕ} (ρ : Fin (D+1) → UnitRate) {u : ℤ → ℝ} {x l r : ℤ}
    (hr : brackets (marker (ρ (Fin.last D)) u) x l r) :
    Walls (table (shapeOf ρ u l r) D) 0 (shapeOf ρ u l r).1 := by
  obtain ⟨lx,xr,ml,mr,H⟩:=hr
  let n := (r-l).toNat
  have hc : (n:ℤ)=r-l := Int.toNat_of_nonneg (by omega)
  have hn : 0 < n := by omega
  have F : ∀ i : ℕ,i ≤ n → table (shapeOf ρ u l r) D i=marker (ρ (Fin.last D)) u (l+(i:ℤ)) := by
    intro i hi
    rw [table_inside (by omega) (Nat.lt_succ_of_le hi)]
    rfl
  have E : l+(n:ℤ)=r := by omega
  change Walls (table (shapeOf ρ u l r) D) 0 n
  refine ⟨hn,?_,?_,?_⟩
  · rw [F _ hn.le]
    simpa using ml
  · rw [F _ le_rfl,E]
    exact mr
  · intro i hi ii
    rw [F _ ii.le]
    exact H _ (by omega) (by omega)

/-- Finite native tree together with physical paths for every offset and
actual half-open leaf walls. This is data computed below, not a hypothesis
placed on the random geometry. -/
structure Parsed (p : ℝ) (marks : ℕ → ℕ → Bool) (l r : ℕ) where
  tree : PacketTree p
  left : LeafPath tree → ℕ
  right : LeafPath tree → ℕ
  walls : ∀ q,Walls (marks 0) (left q) (right q)
  contained : ∀ q,l ≤ left q ∧ right q ≤ r
  route : ∀ i : ℕ,l ≤ i → i < r → LeafPath tree
  route_in : ∀ i (a : l ≤ i) (b : i < r),left (route i a b) ≤ i ∧ i < right (route i a b)

def parseCore (s : ℕ) (s0 : 0 < s) (marks : ℕ → ℕ → Bool)
    (nested : ∀ k x, marks (k+1) x=true → marks k x=true) :
    ∀ k l r,Walls (marks k) l r → Parsed (1/(2:ℝ)^s) marks l r :=
  Nat.rec (motive := fun k=>∀ l r,Walls (marks k) l r → Parsed (1/(2:ℝ)^s) marks l r)
    (fun l r H=>{
      tree := .leaf
      left := fun _=>l
      right := fun _=>r
      walls := fun _=>H
      contained := fun _=>⟨le_rfl,le_rfl⟩
      route := fun _ _ _=>PUnit.unit
      route_in := fun _ a b=>⟨a,b⟩ })
    (fun k step l r H=>by
      let Z := marks k
      obtain ⟨lr,lup,rup,_⟩:=H
      have lo : Z l=true := nested k l lup
      have hi : Z r=true := nested k r rup
      let A := boundedMarks Z l r
      have ne : A.Nonempty := ⟨l,mem_boundedMarks.mpr ⟨le_rfl,lr,lo⟩⟩
      let m := A.card-1
      have cc : A.card=m+1 := (Nat.sub_add_cancel (card_pos.mpr ne)).symm
      let e := A.orderIsoOfFin cc
      let a (j : Fin (m+1)) : ℕ := (e j).val
      have ha (j : Fin (m+1)) : l ≤ a j ∧ a j < r ∧ Z (a j)=true :=
        mem_boundedMarks.mp (e j).property
      let b (j : Fin (m+1)) : ℕ := nextCut Z (ha j).2.1 hi
      have hb (j : Fin (m+1)) :
          a j < b j ∧ b j ≤ r ∧ Z (b j)=true ∧ (∀ t,a j < t → t < b j → Z t=false) :=
        nextCut_spec (ha j).2.1 hi
      let C (j : Fin (m+1)) := step (a j) (b j)
        ⟨(hb j).1,(ha j).2.2,(hb j).2.2.1,(hb j).2.2.2⟩
      let child (i : ℕ) (li : l ≤ i) (ir : i < r) := e.symm (lastCut Z lo li ir)
      have same (i : ℕ) (li : l ≤ i) (ir : i < r) :
          a (child i li ir)=(lastCut Z lo li ir).val :=
        congrArg Subtype.val (e.apply_symm_apply _)
      have lef (i : ℕ) (li : l ≤ i) (ir : i < r) : a (child i li ir) ≤ i := by
        rw [same]
        exact lastCut_le_pos lo li ir
      have rig (i : ℕ) (li : l ≤ i) (ir : i < r) : i < b (child i li ir) := by
        have p := pos_lt_next_of_last lo hi li ir
        have E : ∀ (x y : ℕ) (hh : x=y) (xr : x < r) (yr : y < r),
            nextCut Z xr hi=nextCut Z yr hi := by
          intro x y hh xr yr
          subst y
          rfl
        have v := E _ _ (same i li ir) (ha (child i li ir)).2.1
          (mem_boundedMarks.mp (lastCut Z lo li ir).property).2.1
        change i < nextCut Z (ha (child i li ir)).2.1 hi
        rw [v]
        exact p
      exact {
        tree := .node m (rootNode s m (r-l) s0) (fun j=>(C j).tree)
        left := fun q=>(C q.1).left q.2
        right := fun q=>(C q.1).right q.2
        walls := fun q=>(C q.1).walls q.2
        contained := fun q=>⟨(ha q.1).1.trans ((C q.1).contained q.2).1,
          ((C q.1).contained q.2).2.trans (hb q.1).2.1⟩
        route := fun i li ir=>⟨child i li ir,(C (child i li ir)).route i (lef i li ir) (rig i li ir)⟩
        route_in := fun i li ir=>(C (child i li ir)).route_in i (lef i li ir) (rig i li ir) })

def admissible (c : Shape D) : Prop :=
  (∀ k x,table c (k+1) x=true → table c k x=true) ∧ Walls (table c D) 0 c.1

theorem actual_shape_admissible {D : ℕ} (ρ : Fin (D+1) → UnitRate) (hρ : Descending ρ)
    {u : ℤ → ℝ} {x l r : ℤ} (br : brackets (marker (ρ (Fin.last D)) u) x l r) :
    admissible (shapeOf ρ u l r) := ⟨table_nested ρ hρ u l r,table_root_walls ρ br⟩

def parsedShape (s : ℕ) (s0 : 0 < s) (c : Shape D) (ok : admissible c) :
    Parsed (1/(2:ℝ)^s) (table c) 0 c.1 :=
  parseCore s s0 (table c) ok.1 D 0 c.1 ok.2

def shapeTree (s : ℕ) (s0 : 0 < s) (c : Shape D) : PacketTree (1/(2:ℝ)^s) :=
  if ok : admissible c then (parsedShape s s0 c ok).tree else .leaf

def shapeRoute (s : ℕ) (s0 : 0 < s) (c : Shape D) (i : ℕ) (hi : i < c.1) :
    LeafPath (shapeTree s s0 c) := by
  unfold shapeTree
  split
  · rename_i ok
    exact (parsedShape s s0 c ok).route i (Nat.zero_le _) hi
  · exact PUnit.unit

theorem marker_leaf_starts_at_own_offset {p : ℝ} {marks : ℕ → ℕ → Bool}
    {l r i : ℕ} (pT : Parsed p marks l r) (li : l ≤ i) (ir : i < r) (hi : marks 0 i=true) :
    pT.left (pT.route i li ir)=i := by
  have C:=pT.route_in i li ir
  have W:=pT.walls (pT.route i li ir)
  by_contra E
  have lt : pT.left (pT.route i li ir) < i := lt_of_le_of_ne C.1 E
  have h := W.2.2.2 i lt C.2
  rw [hi] at h
  contradiction

end
end C186AS
