module
public import C186AY.Descendants

@[expose] public section


/-! The bounds on the chosen physical geometry are bounds on the
existing native recursive parser itself. No surrogate finite tree is
substituted for the one whose protected register is later evaluated. -/
namespace C186AY
open Set C186AR C186AL C186AN C186AS C186AX
open scoped Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4600000

def treeBudgets (L B : ℕ→ℕ) {p : ℝ} : (k : ℕ)→PacketTree p→Prop
  | 0,.leaf => True
  | k+1,.node m d cs =>
      d.length≤L (k+1) ∧ m+1≤B k ∧ ∀ j,treeBudgets L B k (cs j)
  | _,_ => False

private theorem bounded_parse (s : ℕ) (s0 : 0<s) (marks : ℕ→ℕ→Bool)
    (near : ∀ k x,marks (k+1) x=true→marks k x=true)
    (L B : ℕ→ℕ) (k a b : ℕ)
    (limits : ∀ (i v w : ℕ), i≤k → a≤v → w≤b → Walls (marks i) v w →
      w-v≤L i ∧ ∀ j, i=j+1 → (boundedMarks (marks j) v w).card≤B j)
    (hr : Walls (marks k) a b) :
    treeBudgets L B k (parseCore s s0 marks near k a b hr).tree := by
  induction k generalizing a b with
  | zero => exact True.intro
  | succ k ih =>
    rcases hr with ⟨ab,al,br,clean⟩
    let A := boundedMarks (marks k) a b
    have hne : A.Nonempty :=
      ⟨a,mem_boundedMarks.mpr ⟨le_rfl,ab,near k a al⟩⟩
    let m := A.card-1
    have e : A.card=m+1 := (Nat.sub_add_cancel (Finset.card_pos.mpr hne)).symm
    let re := A.orderIsoOfFin e
    let l (j : Fin (m+1)) : ℕ := (re j).val
    have atL (j : Fin (m+1)) : a≤l j ∧ l j<b ∧ marks k (l j)=true :=
      mem_boundedMarks.mp (re j).property
    let r (j : Fin (m+1)) : ℕ := nextCut (marks k) (atL j).2.1 (near k b br)
    have atR (j : Fin (m+1)) :
        l j < r j ∧ r j≤b ∧ marks k (r j)=true ∧
        ∀ t,l j<t→t<r j→marks k t=false := nextCut_spec (atL j).2.1 (near k b br)
    have wt (j : Fin (m+1)) : Walls (marks k) (l j) (r j) :=
      ⟨(atR j).1,(atL j).2.2,(atR j).2.2.1,(atR j).2.2.2⟩
    change (rootNode s m (b-a) s0).length≤L (k+1) ∧ m+1≤B k ∧
       ∀ j : Fin (m+1),treeBudgets L B k (parseCore s s0 marks near k (l j) (r j) (wt j)).tree
    have Q := limits (k+1) a b le_rfl le_rfl le_rfl ⟨ab,al,br,clean⟩
    refine ⟨Q.1,e ▸ Q.2 k rfl,?_⟩
    intro j
    apply ih (l j) (r j) _ (wt j)
    intro i v w il vl wr walls
    exact limits i v w (il.trans (Nat.le_succ _)) ((atL j).1.trans vl)
      (wr.trans (atR j).2.1) walls

def physicalLengthBudget (ρ : Fin (R+1)→UnitRate) (H i : ℕ) : ℕ :=
  if h : i≤R then cellBudget (ρ ⟨i,by omega⟩) H else 0

def physicalArityBudget (ρ : Fin (R+1)→UnitRate) (H i : ℕ) : ℕ :=
  if h : i<R then nextBudget ρ H ⟨i,h⟩ else 0

private theorem shape_site {ρ : Fin (R+1)→UnitRate} {u : Geometry} {l r : ℤ}
    (i : Fin (R+1)) {n : ℕ} (nh : n≤(r-l).toNat) :
    table (shapeOf ρ u l r) i.val n=marker (ρ i) u (l+(n:ℤ)) := by
  rw [table_inside i.isLt (Nat.lt_succ_of_le nh)]
  rfl

private theorem walls_to_physical {ρ : Fin (R+1)→UnitRate} {u : Geometry} {l r : ℤ}
    (i : Fin (R+1)) {v w : ℕ} (wh : w≤(r-l).toNat)
    (walls : Walls (table (shapeOf ρ u l r) i.val) v w) :
    brackets (marker (ρ i) u) (l+(v:ℤ)) (l+(v:ℤ)) (l+(w:ℤ)) := by
  obtain ⟨vw,vl,wr,mid⟩ := walls
  have a : (v:ℤ)<w := by exact_mod_cast vw
  refine ⟨le_rfl,by omega,?_,?_,?_⟩
  · rwa [shape_site i (vw.le.trans wh)] at vl
  · rwa [shape_site i wh] at wr
  · intro z lz zr
    let n := (z-l).toNat
    have ncast : (n:ℤ)=z-l := Int.toNat_of_nonneg (by omega)
    have vn : v<n := by omega
    have nw : n<w := by omega
    have ee := mid n vn nw
    rw [shape_site i (nw.le.trans wh),ncast] at ee
    simpa using ee

/-- The parser's actual bounded marker finite set counts exactly the
physical next-level starts, with left included and right excluded. -/
theorem parser_child_count_exact {ρ : Fin (R+1)→UnitRate} {u : Geometry} {l r : ℤ}
    (i : Fin (R+1)) {v w : ℕ} (wh : w≤(r-l).toNat) :
    (boundedMarks (table (shapeOf ρ u l r) i.val) v w).card =
      nativeCount (ρ i) (l+(v:ℤ)) (w-v) u := by
  unfold nativeCount
  refine Finset.card_bij (fun t ht=> (⟨t-v,by have E:=mem_boundedMarks.mp ht;omega⟩ : Fin (w-v))) ?_ ?_ ?_
  · intro t ht
    have q := mem_boundedMarks.mp ht
    have S := shape_site (ρ:=ρ) (u:=u) (l:=l) (r:=r) i (q.2.1.le.trans wh)
    rw [S] at q
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    change marker (ρ i) u (l+(v:ℤ)+((t-v:ℕ):ℤ))=true
    rw [Nat.cast_sub q.1]
    convert q.2.2 using 2; omega
  · intro t ht z hz e
    have tm := (mem_boundedMarks.mp ht).1
    have zm := (mem_boundedMarks.mp hz).1
    have j := congrArg (fun j : Fin (w-v)=>j.val) e
    dsimp at j
    omega
  · intro j hj
    let t := v+j.val
    have tw : t<w := by have := j.isLt;omega
    have E := (Finset.mem_filter.mp hj).2
    change marker (ρ i) u (l+(v:ℤ)+(j.val:ℤ))=true at E
    have T : table (shapeOf ρ u l r) i.val t=true := by
      rw [shape_site i (tw.le.trans wh)]
      simpa [t,Nat.cast_add,add_assoc] using E
    refine ⟨t,mem_boundedMarks.mpr ⟨by dsimp [t];omega,tw,T⟩,Fin.ext ?_⟩
    dsimp [t]
    omega

/-- On the good native covering event, every actual existing parser
node is bounded in length and arity by its exact level caps. -/
theorem actual_top_parser_budgets (C : Config R) {H : ℕ} {a : ℤ} {u : Geometry}
    (top : u∈topCover C H a) (good : u∉descendantBad C.rates H a)
    (H0 : 0<H) :
    ∃ l r : ℤ, a-(H:ℤ)≤l ∧ l<a ∧ a+(H:ℤ)≤r ∧ r<a+2*(H:ℤ) ∧
      (∀ x∈Ico a (a+(H:ℤ)),rootAt C u x=some (l,r)) ∧
      treeBudgets (physicalLengthBudget C.rates H) (physicalArityBudget C.rates H)
        R (shapeTree C.s C.s0 (shapeOf C.rates u l r)) := by
  obtain ⟨l,r,ll,la,rr,ra,root⟩ := top_cover_exact_root C H a top
  have Hp : (0:ℤ)<H := by exact_mod_cast H0
  have rl : (0:ℤ)≤r-l := by omega
  let c := shapeOf C.rates u l r
  let L := physicalLengthBudget C.rates H
  let B := physicalArityBudget C.rates H
  have br := cellAt_some.mp (root a ⟨le_rfl,by omega⟩)
  have ok : admissible c := actual_shape_admissible C.rates C.descending br
  refine ⟨l,r,ll,la,rr,ra,root,?_⟩
  change treeBudgets L B R (shapeTree C.s C.s0 c)
  rw [shapeTree,dite_eq_left ok]
  apply bounded_parse _ _ _ _ _ _ _ _ _ _ ok.2
  intro i v w ile _ wh wls
  let I : Fin (R+1) := ⟨i,by omega⟩
  have point : (l+(w:ℤ))≤r := by
    have hh : ((r-l).toNat:ℤ)=r-l := Int.toNat_of_nonneg rl
    change w≤(r-l).toNat at wh
    omega
  have low : a-(H:ℤ)≤l+(v:ℤ) := by omega
  have high : l+(v:ℤ)<a+2*(H:ℤ) := by
    have lt := wls.1
    omega
  have W := walls_to_physical I wh wls
  have eq : (l+(w:ℤ)-(l+(v:ℤ))).toNat=w-v := by omega
  refine ⟨?_,?_⟩
  · have T := actual_cell_length good I low high W
    rw [eq] at T
    simpa [L,physicalLengthBudget,ile,I] using T
  · intro j jj
    have jr : j<R := by omega
    let J : Fin R := ⟨j,jr⟩
    have e : I=J.succ := Fin.ext jj
    have W' := e ▸ W
    obtain ⟨_,bound⟩ := actual_cell_budgets good J low high W'
    rw [eq] at bound
    have E := parser_child_count_exact (ρ:=C.rates) (u:=u) (l:=l) (r:=r) J.castSucc (v:=v) wh
    change (boundedMarks (table c j) v w).card=_ at E
    rw [E]
    have bb : B j=nextBudget C.rates H J := by simp [B,physicalArityBudget,jr,J]
    exact bb.symm ▸ bound.le

end
end C186AY
