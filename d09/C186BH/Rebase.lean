module
public import C186BG.PhysicalReplay

@[expose] public section


/-! The actual bounded marker enumeration, right cuts, and recursive
packet tree only depend on the relative closed subcell table. -/
namespace C186BH
open Set Finset C186AR C186AL C186AN C186AS C186BG
open scoped Classical C186AR C186AS
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

private def addEmb (a : ℕ) : ℕ↪ℕ := ⟨fun x=>a+x,fun _ _ h=>Nat.add_left_cancel h⟩

private theorem marks_translate {f g : ℕ→Bool} {a l r : ℕ}
    (h : ∀ x,l≤x → x≤r → f (a+x)=g x) :
    boundedMarks f (a+l) (a+r)=(boundedMarks g l r).map (addEmb a) := by
  ext x
  rw [mem_boundedMarks,Finset.mem_map]
  constructor
  · rintro ⟨hl,hr,b⟩
    let j := x-a
    have e : a+j=x := by unfold j;omega
    have jl : l≤j := by omega
    have jr : j<r := by omega
    refine ⟨j,mem_boundedMarks.mpr ⟨jl,jr,?_⟩,e⟩
    rw [←h j jl jr.le,e]
    exact b
  · rintro ⟨j,jm,e⟩
    change a+j=x at e
    obtain ⟨jl,jr,m⟩:=mem_boundedMarks.mp jm
    subst x
    exact ⟨Nat.add_le_add_left jl a,Nat.add_lt_add_left jr a,(h j jl jr.le).trans m⟩

private def orderedStart (f : ℕ→Bool) (l r m : ℕ) (h : (boundedMarks f l r).card=m+1)
    (i : Fin (m+1)) : ℕ := (boundedMarks f l r).orderEmbOfFin h i

private theorem ordered_mem {f : ℕ→Bool} {l r m : ℕ}
    (h : (boundedMarks f l r).card=m+1) (i : Fin (m+1)) :
    l≤orderedStart f l r m h i ∧ orderedStart f l r m h i<r ∧
      f (orderedStart f l r m h i)=true :=
  mem_boundedMarks.mp (Finset.orderEmbOfFin_mem _ _ _)

private theorem starts_translate {f g : ℕ→Bool} {a l r m : ℕ}
    (h : ∀ x,l≤x → x≤r → f (a+x)=g x)
    (hf : (boundedMarks f (a+l) (a+r)).card=m+1)
    (hg : (boundedMarks g l r).card=m+1) :
    ∀ i,orderedStart f (a+l) (a+r) m hf i=a+orderedStart g l r m hg i := by
  let F := orderedStart f (a+l) (a+r) m hf
  let G := orderedStart g l r m hg
  have hf' : StrictMono F := (Finset.orderEmbOfFin _ hf).strictMono
  have hg' : StrictMono G := (Finset.orderEmbOfFin _ hg).strictMono
  have hs : StrictMono (fun i=>a+G i) := fun _ _ hi=>Nat.add_lt_add_left (hg' hi) a
  have ran : Set.range F=Set.range (fun i=>a+G i) := by
    change Set.range ((boundedMarks f (a+l) (a+r)).orderEmbOfFin hf) = _
    rw [Finset.range_orderEmbOfFin,marks_translate h]
    ext x
    rw [Finset.mem_coe,Finset.mem_map]
    constructor
    · rintro ⟨j,jm,je⟩
      have p : j∈Set.range G := by
        change j∈Set.range ((boundedMarks g l r).orderEmbOfFin hg)
        rwa [Finset.range_orderEmbOfFin]
      obtain ⟨i,eq⟩:=p
      refine ⟨i,?_⟩
      change a+G i=x
      rw [eq]
      exact je
    · rintro ⟨i,rfl⟩
      exact ⟨G i,Finset.orderEmbOfFin_mem _ _ _,rfl⟩
  exact congrFun (hf'.eq_of_range_eq hs ran)

private def orderedEnd {f : ℕ→Bool} {l r m : ℕ} (h : (boundedMarks f l r).card=m+1)
    (hr : f r=true) (i : Fin (m+1)) : ℕ :=
  nextCut f (ordered_mem h i).2.1 hr

private theorem ordered_wall {f : ℕ→Bool} {l r m : ℕ} (h : (boundedMarks f l r).card=m+1)
    (hr : f r=true) (i : Fin (m+1)) :
    Walls f (orderedStart f l r m h i) (orderedEnd h hr i) := by
  have t := nextCut_spec (ordered_mem h i).2.1 hr
  exact ⟨t.1,(ordered_mem h i).2.2,t.2.2.1,t.2.2.2⟩

private theorem ends_translate {f g : ℕ→Bool} {a l r m : ℕ}
    (h : ∀ x,l≤x → x≤r → f (a+x)=g x)
    (hf : (boundedMarks f (a+l) (a+r)).card=m+1)
    (hg : (boundedMarks g l r).card=m+1)
    (hfr : f (a+r)=true) (hgr : g r=true) (i : Fin (m+1)) :
    orderedEnd hf hfr i=a+orderedEnd hg hgr i := by
  let fl := orderedStart f (a+l) (a+r) m hf i
  let gl := orderedStart g l r m hg i
  let fr := orderedEnd hf hfr i
  let gr := orderedEnd hg hgr i
  have t : fl=a+gl := starts_translate h hf hg i
  have F := nextCut_spec (ordered_mem hf i).2.1 hfr
  have G := nextCut_spec (ordered_mem hg i).2.1 hgr
  have frge : fl<fr := F.1
  have frle : fr≤a+r := F.2.1
  have grge : gl<gr := G.1
  have grle : gr≤r := G.2.1
  have lg : l≤gl := (ordered_mem hg i).1
  change fr=a+gr
  apply le_antisymm
  · exact nextCut_le (ordered_mem hf i).2.1 hfr (by omega) (by omega)
      ((h gr (lg.trans grge.le) grle).trans G.2.2.1)
  · let q := fr-a
    have eq : a+q=fr := by dsimp [q];omega
    have qr : q≤r := by omega
    have gq : gl<q := by omega
    have qu : g q=true := by rw [←h q (lg.trans gq.le) qr,eq];exact F.2.2.1
    have w : gr≤q := nextCut_le (ordered_mem hg i).2.1 hgr gq qr qu
    omega

private theorem node_expansion (s : ℕ) (s0 : 0<s) (f : ℕ→ℕ→Bool)
    (nested : ∀ k x, f (k+1) x=true → f k x=true)
    {k l r m : ℕ} (w : Walls (f (k+1)) l r) (c : (boundedMarks (f k) l r).card=m+1) :
    let hr := nested k r w.2.2.1
    (parseCore s s0 f nested (k+1) l r w).tree =
      .node m (rootNode s m (r-l) s0) (fun i=>
        (parseCore s s0 f nested k (orderedStart (f k) l r m c i)
          (orderedEnd c hr i) (ordered_wall c hr i)).tree) := by
  have e : m=(boundedMarks (f k) l r).card-1 := by omega
  subst m
  rfl

private theorem endpoint_congr {s : ℕ} {s0 : 0<s} {f : ℕ→ℕ→Bool}
    {N : ∀ k x,f (k+1) x=true → f k x=true} {k l r l' r' : ℕ}
    (w : Walls (f k) l r) (w' : Walls (f k) l' r') (a : l=l') (b : r=r') :
    (parseCore s s0 f N k l r w).tree=(parseCore s s0 f N k l' r' w').tree := by
  subst l' r'
  rfl

/-- Full native parser tree rebase, for arbitrary clipped comparisons
of closed equal-length windows. Only the rectangle of marker levels
at and below the actual node is compared. -/
theorem native_subparser_rebase (s : ℕ) (s0 : 0<s) (f g : ℕ→ℕ→Bool)
    (nf : ∀ k x,f (k+1) x=true → f k x=true) (ng : ∀ k x,g (k+1) x=true → g k x=true)
    (a : ℕ) (k l r : ℕ) (F : Walls (f k) (a+l) (a+r)) (G : Walls (g k) l r)
    (tab : ∀ j x,j≤k → l≤x → x≤r → f j (a+x)=g j x) :
    (parseCore s s0 f nf k (a+l) (a+r) F).tree=(parseCore s s0 g ng k l r G).tree := by
  induction k generalizing l r with
  | zero=>rfl
  | succ k ih =>
    have hg : (boundedMarks (g k) l r).Nonempty :=
      ⟨l,mem_boundedMarks.mpr ⟨le_rfl,G.1,ng k l G.2.1⟩⟩
    let m := (boundedMarks (g k) l r).card-1
    have cG : (boundedMarks (g k) l r).card=m+1 := (Nat.sub_add_cancel (Finset.card_pos.mpr hg)).symm
    have t (x : ℕ) (lx : l≤x) (xr : x≤r) := tab k x (Nat.le_succ _) lx xr
    have cF : (boundedMarks (f k) (a+l) (a+r)).card=m+1 := by
      rw [marks_translate t,Finset.card_map,cG]
    rw [node_expansion s s0 f nf F cF,node_expansion s s0 g ng G cG]
    change PacketTree.node m (rootNode s m (a+r-(a+l)) s0) _ =
      PacketTree.node m (rootNode s m (r-l) s0) _
    rw [show a+r-(a+l)=r-l by omega]
    apply congrArg (PacketTree.node m (rootNode s m (r-l) s0))
    funext i
    let lF := orderedStart (f k) (a+l) (a+r) m cF i
    let lG := orderedStart (g k) l r m cG i
    let rf := nf k (a+r) F.2.2.1
    let rg := ng k r G.2.2.1
    let rF := orderedEnd cF rf i
    let rG := orderedEnd cG rg i
    have eL : lF=a+lG := starts_translate t cF cG i
    have eR : rF=a+rG := ends_translate t cF cG rf rg i
    have wF : Walls (f k) lF rF := ordered_wall cF rf i
    have wG : Walls (g k) lG rG := ordered_wall cG rg i
    have wF' : Walls (f k) (a+lG) (a+rG) := by rwa [←eL,←eR]
    have lGlo : l≤lG := (ordered_mem cG i).1
    have rGhi : rG≤r := (nextCut_spec (ordered_mem cG i).2.1 rg).2.1
    exact (endpoint_congr wF wF' eL eR).trans (ih lG rG wF' wG
      (fun j x hj lx xr=>tab j x (hj.trans (Nat.le_succ _)) (lGlo.trans lx) (xr.trans rGhi)))

end
end C186BH
