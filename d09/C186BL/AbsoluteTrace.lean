module
public import C186BK.Trace

@[expose] public section


/-! The actual parser trace, with node addresses in absolute integer
coordinates. Closed marker rebase preserves the whole decorated tree,
not just the undecorated packet tree. -/
namespace C186BL
open Set Finset C186AR C186AL C186AN C186AS C186BG C186BH C186BJ C186BK
open scoped Classical C186AR C186AS
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

inductive AbsTrace {p : ℝ} : PacketTree p→Type 1 where
  | leaf (a b : ℤ) : AbsTrace .leaf
  | branch {m : ℕ} (d : NodeData p m) (cs : Fin (m+1)→PacketTree p)
      (k : ℕ) (a b : ℤ) (children : ∀ i,AbsTrace (cs i)) :
      AbsTrace (.node m d cs)

def normalizeTrace (a : ℤ) {f : ℕ→ℕ→Bool} {k l r : ℕ} {T : PacketTree p} :
    PhysicalTrace f k l r T→AbsTrace T
  | .leaf _=>.leaf (a+(l:ℤ)) (a+(r:ℤ))
  | .node _ d cs _ _ _ _ children=>.branch d cs k (a+(l:ℤ)) (a+(r:ℤ))
      (fun i=>normalizeTrace a (children i))

private def shiftEmb (a : ℕ) : ℕ↪ℕ := ⟨fun x=>a+x,fun _ _ h=>Nat.add_left_cancel h⟩

private theorem translated_starts {f g : ℕ→Bool} {a l r : ℕ}
    (h : ∀ x,l≤x → x≤r → f (a+x)=g x) :
    boundedMarks f (a+l) (a+r)=(boundedMarks g l r).map (shiftEmb a) := by
  ext x
  rw [mem_boundedMarks,Finset.mem_map]
  constructor
  · rintro ⟨hl,hr,m⟩
    let i := x-a
    have ex : a+i=x := by dsimp [i];omega
    have li : l ≤ i := by omega
    have ir : i<r := by omega
    exact ⟨i,mem_boundedMarks.mpr ⟨li,ir,by rw [←h i li ir.le,ex];exact m⟩,ex⟩
  · rintro ⟨i,hi,e⟩
    change a+i=x at e
    subst x
    obtain ⟨li,ir,m⟩:=mem_boundedMarks.mp hi
    exact ⟨by omega,by omega,(h i li ir.le).trans m⟩

private def first (f : ℕ→Bool) (l r m : ℕ) (h : (boundedMarks f l r).card=m+1)
    (i : Fin (m+1)) : ℕ := (boundedMarks f l r).orderEmbOfFin h i

private theorem first_mem {f : ℕ→Bool} {l r m : ℕ}
    (h : (boundedMarks f l r).card=m+1) (i : Fin (m+1)) :
    l≤first f l r m h i ∧ first f l r m h i<r ∧ f (first f l r m h i)=true :=
  mem_boundedMarks.mp (Finset.orderEmbOfFin_mem _ _ _)

private theorem first_translate {f g : ℕ→Bool} {a l r m : ℕ}
    (h : ∀ x,l≤x → x≤r → f (a+x)=g x)
    (hf : (boundedMarks f (a+l) (a+r)).card=m+1) (hg : (boundedMarks g l r).card=m+1)
    (i : Fin (m+1)) :
    first f (a+l) (a+r) m hf i=a+first g l r m hg i := by
  let F := first f (a+l) (a+r) m hf
  let G := first g l r m hg
  have sf : StrictMono F := (Finset.orderEmbOfFin _ hf).strictMono
  have sg : StrictMono G := (Finset.orderEmbOfFin _ hg).strictMono
  have both : Set.range F=Set.range (fun i=>a+G i) := by
    change Set.range ((boundedMarks f (a+l) (a+r)).orderEmbOfFin hf)=_
    rw [Finset.range_orderEmbOfFin,translated_starts h]
    ext x
    rw [Finset.mem_coe,Finset.mem_map]
    constructor
    · rintro ⟨j,jm,e⟩
      have z : j∈Set.range G := by
        change j∈Set.range ((boundedMarks g l r).orderEmbOfFin hg)
        rwa [Finset.range_orderEmbOfFin]
      obtain ⟨t,ht⟩:=z
      exact ⟨t,by change a+G t=x;rw [ht];exact e⟩
    · rintro ⟨t,rfl⟩
      exact ⟨G t,Finset.orderEmbOfFin_mem _ _ _,rfl⟩
  exact congrFun (sf.eq_of_range_eq (fun _ _ h=>Nat.add_lt_add_left (sg h) a) both) i

private def last {f : ℕ→Bool} {l r m : ℕ} (c : (boundedMarks f l r).card=m+1)
    (h : f r=true) (i : Fin (m+1)) := nextCut f (first_mem c i).2.1 h

private theorem ordered_walls {f : ℕ→Bool} {l r m : ℕ} (c : (boundedMarks f l r).card=m+1)
    (h : f r=true) (i : Fin (m+1)) : Walls f (first f l r m c i) (last c h i) := by
  have E := nextCut_spec (first_mem c i).2.1 h
  exact ⟨E.1,(first_mem c i).2.2,E.2.2.1,E.2.2.2⟩

private theorem last_translate {f g : ℕ→Bool} {a l r m : ℕ}
    (h : ∀ x,l≤x → x≤r → f (a+x)=g x)
    (hf : (boundedMarks f (a+l) (a+r)).card=m+1) (hg : (boundedMarks g l r).card=m+1)
    (fr : f (a+r)=true) (gr : g r=true) (i : Fin (m+1)) :
    last hf fr i=a+last hg gr i := by
  let x := first f (a+l) (a+r) m hf i
  let y := first g l r m hg i
  let u := last hf fr i
  let v := last hg gr i
  have e : x=a+y := first_translate h hf hg i
  have U := ordered_walls hf fr i
  have V := ordered_walls hg gr i
  have au : u≤a+r := (nextCut_spec (first_mem hf i).2.1 fr).2.1
  have bv : v≤r := (nextCut_spec (first_mem hg i).2.1 gr).2.1
  have yl : l≤y := (first_mem hg i).1
  have xu : x<u := U.1
  have yv : y<v := V.1
  change u=a+v
  by_contra hn
  rcases lt_or_gt_of_ne hn with hu | hv
  · let q := u-a
    have qe : a+q=u := by dsimp [q];omega
    have hq := h q (by omega) (by omega)
    rw [qe,U.2.2.1,V.2.2.2 q (by omega) (by omega)] at hq
    contradiction
  · have hq := h v (yl.trans yv.le) bv
    rw [U.2.2.2 (a+v) (by omega) hv,V.2.2.1] at hq
    contradiction

private theorem normalize_succ (s : ℕ) (s0 : 0<s) (f : ℕ→ℕ→Bool)
    (nf : ∀ k x,f (k+1) x=true → f k x=true)
    (z : ℤ) {k l r m : ℕ}
    (w : Walls (f (k+1)) l r) (c : (boundedMarks (f k) l r).card=m+1) :
    let hr := nf k r w.2.2.1
    HEq (normalizeTrace z (parserTrace s s0 f nf (k+1) l r w))
      (AbsTrace.branch (rootNode s m (r-l) s0)
        (fun i=>(parseCore s s0 f nf k (first (f k) l r m c i)
          (last c hr i) (ordered_walls c hr i)).tree)
        (k+1) (z+(l:ℤ)) (z+(r:ℤ))
        (fun i=>normalizeTrace z (parserTrace s s0 f nf k (first (f k) l r m c i)
          (last c hr i) (ordered_walls c hr i)))) := by
  have e : m=(boundedMarks (f k) l r).card-1 := by omega
  subst m
  rfl

private theorem branch_match {p : ℝ} {m k : ℕ} {a b : ℤ}
    (d : NodeData p m) (s t : Fin (m+1)→PacketTree p)
    (P : ∀ i,AbsTrace (s i)) (Q : ∀ i,AbsTrace (t i))
    (E : ∀ i,s i=t i) (G : ∀ i,HEq (P i) (Q i)) :
    HEq (AbsTrace.branch d s k a b P) (AbsTrace.branch d t k a b Q) := by
  have ec : s=t := funext E
  cases ec
  have h : P=Q := funext (fun i=>eq_of_heq (G i))
  subst Q
  rfl

/-- Rebasing the entire closed marker rectangle preserves all physical
node intervals and their exact ordered typed children. -/
theorem normalize_closed_rebase (s : ℕ) (s0 : 0<s) (f g : ℕ→ℕ→Bool)
    (nf : ∀ k x,f (k+1) x=true → f k x=true)
    (ng : ∀ k x,g (k+1) x=true → g k x=true)
    (origin : ℤ) (a k l r : ℕ) (F : Walls (f k) (a+l) (a+r)) (G : Walls (g k) l r)
    (tab : ∀ j x,j≤k → l≤x → x≤r → f j (a+x)=g j x) :
    HEq (normalizeTrace origin (parserTrace s s0 f nf k (a+l) (a+r) F))
      (normalizeTrace (origin+(a:ℤ)) (parserTrace s s0 g ng k l r G)) := by
  induction k generalizing l r with
  | zero =>
    change HEq (AbsTrace.leaf (p:=flagP s) (origin+((a+l:ℕ):ℤ)) (origin+((a+r:ℕ):ℤ)))
      (AbsTrace.leaf ((origin+(a:ℤ))+(l:ℤ)) ((origin+(a:ℤ))+(r:ℤ)))
    rw [Int.natCast_add,Int.natCast_add,add_assoc,add_assoc]
  | succ k ih =>
    have ne : (boundedMarks (g k) l r).Nonempty :=
      ⟨l,mem_boundedMarks.mpr ⟨le_rfl,G.1,ng k l G.2.1⟩⟩
    let m := (boundedMarks (g k) l r).card-1
    have cg : (boundedMarks (g k) l r).card=m+1 := (Nat.sub_add_cancel (Finset.card_pos.mpr ne)).symm
    have same (x : ℕ) (lx : l≤x) (xr : x≤r) := tab k x (Nat.le_succ _) lx xr
    have cf : (boundedMarks (f k) (a+l) (a+r)).card=m+1 := by
      rw [translated_starts same,Finset.card_map,cg]
    let hf := nf k (a+r) F.2.2.1
    let hg := ng k r G.2.2.1
    apply (normalize_succ s s0 f nf origin F cf).trans
    apply HEq.trans _ (normalize_succ s s0 g ng (origin+(a:ℤ)) G cg).symm
    rw [show a+r-(a+l)=r-l by omega,Int.natCast_add,Int.natCast_add,add_assoc,add_assoc]
    apply branch_match
    · intro i
      let x := first (g k) l r m cg i
      let y := last cg hg i
      have eL : first (f k) (a+l) (a+r) m cf i=a+x := first_translate same cf cg i
      have eR : last cf hf i=a+y := last_translate same cf cg hf hg i
      have p : Walls (f k) (a+x) (a+y) := by rw [←eL,←eR];exact ordered_walls cf hf i
      have R : y≤r := (nextCut_spec (first_mem cg i).2.1 hg).2.1
      have L : l≤x := (first_mem cg i).1
      have child := native_subparser_rebase s s0 f g nf ng a k x y p (ordered_walls cg hg i)
        (fun j t hj ht1 ht2=>tab j t (hj.trans (Nat.le_succ _)) (L.trans ht1) (ht2.trans R))
      let S := {t : ℕ×ℕ // Walls (f k) t.1 t.2}
      have E : (⟨(_, _),ordered_walls cf hf i⟩ : S)=⟨(a+x,a+y),p⟩ :=
        Subtype.ext (Prod.ext eL eR)
      exact (congrArg (fun b : S=>(parseCore s s0 f nf k b.1.1 b.1.2 b.2).tree) E).trans child
    · intro i
      let x := first (g k) l r m cg i
      let y := last cg hg i
      have eL : first (f k) (a+l) (a+r) m cf i=a+x := first_translate same cf cg i
      have eR : last cf hf i=a+y := last_translate same cf cg hf hg i
      have p : Walls (f k) (a+x) (a+y) := by rw [←eL,←eR];exact ordered_walls cf hf i
      have R : y≤r := (nextCut_spec (first_mem cg i).2.1 hg).2.1
      have L : l≤x := (first_mem cg i).1
      have child := ih x y p (ordered_walls cg hg i)
        (fun j t hj ht1 ht2=>tab j t (hj.trans (Nat.le_succ _)) (L.trans ht1) (ht2.trans R))
      let S := {t : ℕ×ℕ // Walls (f k) t.1 t.2}
      have E : (⟨(_, _),ordered_walls cf hf i⟩ : S)=⟨(a+x,a+y),p⟩ :=
        Subtype.ext (Prod.ext eL eR)
      exact (congr_arg_heq (fun b : S=>normalizeTrace origin (parserTrace s s0 f nf k b.1.1 b.1.2 b.2)) E).trans child

end
end C186BL
