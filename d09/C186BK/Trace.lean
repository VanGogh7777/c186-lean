module
public import C186BK.ClosedReplay

@[expose] public section


/-! A true update is a nonidentity action on the assembled child
proposal. Descending the actual observed leaf route through identity
updates never changes the flag, even in a crossing root. -/
namespace C186BK
open C186AR C186AL C186AQ C186AS C186BG C186BH C186BI C186BJ
open scoped Classical C186AR C186AS C186BF C186BG C186BH
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

def routeRead (C : Config D) (T : PacketTree (flagP C.s))
    (q : LeafPath T) (z : EvalWord C T) : Bool :=
  readLeaf (flagP_nonneg _) (flagP_lt_one C.s0).le C.b0 C.b1 C.eta0 T q z

def takeChild (C : Config D) {m : ℕ} {d : NodeData (flagP C.s) m}
    {cs : Fin (m+1)→PacketTree (flagP C.s)}
    (w : GeneTape C (.node m d cs)) (j : Fin (m+1)) : GeneTape C (cs j) :=
  fun p=>w (some ⟨j,p⟩)

/-- Read the observed leaf from the replayed subtree reached after
descending the given number of child edges. Stops at the leaf. -/
def cutFlag (C : Config D) : (T : PacketTree (flagP C.s))→
    GeneTape C T→LeafPath T→ℕ→Bool
  | .leaf,w,q,_ => routeRead C .leaf q (bottomUp C .leaf w)
  | .node m d cs,w,q,0 => routeRead C (.node m d cs) q (bottomUp C (.node m d cs) w)
  | .node _ _ cs,w,q,n+1 => cutFlag C (cs q.1) (takeChild C w q.1) q.2 n

/-- Whether the actual vector differs from the actual assembled
proposal at this positive ancestor, before any above-node updates. -/
def changedAt (C : Config D) : (T : PacketTree (flagP C.s))→
    GeneTape C T→LeafPath T→ℕ→Prop
  | .leaf,_,_,_ => False
  | .node m d cs,w,_,0 =>
      bottomUp C (.node m d cs) w ≠ (fun j=>bottomUp C (cs j) (takeChild C w j))
  | .node _ _ cs,w,q,n+1 => changedAt C (cs q.1) (takeChild C w q.1) q.2 n

private theorem identity_segment (C : Config D) {T : PacketTree (flagP C.s)}
    (w : GeneTape C T) (q : LeafPath T) (n : ℕ)
    (quiet : ∀ j<n,¬changedAt C T w q j) :
    routeRead C T q (bottomUp C T w)=cutFlag C T w q n := by
  induction T generalizing n with
  | leaf => rfl
  | node m d cs ih =>
    cases n with
    | zero => rfl
    | succ n =>
      have E : bottomUp C (.node m d cs) w=(fun j=>bottomUp C (cs j) (takeChild C w j)) :=
        not_not.mp (quiet 0 (Nat.zero_lt_succ _))
      change routeRead C (.node m d cs) q (bottomUp C (.node m d cs) w)=
        cutFlag C (cs q.1) (takeChild C w q.1) q.2 n
      rw [E]
      exact ih q.1 (takeChild C w q.1) q.2 n (fun j hj=>quiet (j+1) (Nat.succ_lt_succ hj))

def cutPath : (T : PacketTree p)→LeafPath T→ℕ→NodePath T
  | .leaf,_,_ => ()
  | .node _ _ _,_,0 => none
  | .node _ _ cs,q,n+1 => some ⟨q.1,cutPath (cs q.1) q.2 n⟩

abbrev NativeT (C : Config D) (u : Geometry) (l r : ℤ) := ActualTree C u l r

def nativeRoute (C : Config D) {u : Geometry} {x l r : ℤ}
    (br : rootAt C u x=some (l,r)) : LeafPath (NativeT C u l r) :=
  shapeRoute C.s C.s0 (shapeOf C.rates u l r) (offset x l) (offset_lt_cell br)

def nativeTape (C : Config D) {u : Geometry} {x l r : ℤ}
    (br : rootAt C u x=some (l,r)) (w : PhysicalUpdateField C) : GeneTape C (NativeT C u l r) :=
  commonForestTapes C u (fun _ : Unit=>x) (fun _=>l) (fun _=>r) (fun _=>br) w ()

def nativeCutFlag (C : Config D) {u : Geometry} {x l r : ℤ}
    (br : rootAt C u x=some (l,r)) (w : PhysicalUpdateField C) (n : ℕ) : Bool :=
  cutFlag C _ (nativeTape C br w) (nativeRoute C br) n

def nativeChangedAt (C : Config D) {u : Geometry} {x l r : ℤ}
    (br : rootAt C u x=some (l,r)) (w : PhysicalUpdateField C) (n : ℕ) : Prop :=
  changedAt C _ (nativeTape C br w) (nativeRoute C br) n

theorem native_flag_eq_descended_if_identity (C : Config D) {u : Geometry} {x l r : ℤ}
    (br : rootAt C u x=some (l,r)) (w : PhysicalUpdateField C) (n : ℕ)
    (quiet : ∀ j<n,¬nativeChangedAt C br w j) :
    anchoredFlag C u (replayRootField C w) x=nativeCutFlag C br w n := by
  unfold anchoredFlag
  rw [br]
  change readRegister C (shapeOf C.rates u l r) (offset x l)
    (replayRoot C l (shapeOf C.rates u l r) w)=_
  rw [replay_root_is_native_read C u (fun _ : Unit=>x) (fun _=>l) (fun _=>r) (fun _=>br) w ()]
  unfold readRegister
  rw [dite_eq_left (offset_lt_cell br)]
  exact identity_segment C (nativeTape C br w) (nativeRoute C br) n quiet

/-- Any mismatch above agreeing replayed subflags requires an actual
nonidentity update along one of the two native ancestor segments.
The two enclosing roots and cut depths need not match. -/
theorem native_flag_mismatch_forces_ancestor_change (C : Config D) {u U : Geometry}
    {x l r L R : ℤ} (b : rootAt C u x=some (l,r)) (B : rootAt C U x=some (L,R))
    (w v : PhysicalUpdateField C) (d e : ℕ)
    (same : nativeCutFlag C b w d=nativeCutFlag C B v e)
    (diff : anchoredFlag C u (replayRootField C w) x≠anchoredFlag C U (replayRootField C v) x) :
    (∃ j<d,nativeChangedAt C b w j) ∨ (∃ j<e,nativeChangedAt C B v j) := by
  by_contra! no
  apply diff
  exact (native_flag_eq_descended_if_identity C b w d no.1).trans
    (same.trans (native_flag_eq_descended_if_identity C B v e no.2).symm)

private theorem parsed_cut_spec (s : ℕ) (s0 : 0<s) (marks : ℕ→ℕ→Bool)
    (nested : ∀ k x,marks (k+1) x=true → marks k x=true) (k l r : ℕ)
    (w : Walls (marks k) l r) (x : ℕ) (lx : l≤x) (xr : x<r) (n : ℕ) :
    let T := parseCore s s0 marks nested k l r w
    let P := parserTrace s s0 marks nested k l r w
    let a := nodeInterval P (cutPath T.tree (T.route x lx xr) n)
    a.1=k-n ∧ a.2.1≤x ∧ x<a.2.2 := by
  induction k generalizing l r n with
  | zero => exact ⟨(Nat.zero_sub n).symm,lx,xr⟩
  | succ k ih =>
    cases n with
    | zero => exact ⟨rfl,lx,xr⟩
    | succ n =>
      let Z := marks k
      have lo : Z l=true := nested k l w.2.1
      have hi : Z r=true := nested k r w.2.2.1
      let A := boundedMarks Z l r
      let m := A.card-1
      have ne : A.Nonempty := ⟨l,mem_boundedMarks.mpr ⟨le_rfl,w.1,lo⟩⟩
      have cc : A.card=m+1 := (Nat.sub_add_cancel (Finset.card_pos.mpr ne)).symm
      let e := A.orderIsoOfFin cc
      let j := e.symm (lastCut Z lo lx xr)
      let a := (e j).val
      have ha : l≤a ∧ a<r ∧ Z a=true := mem_boundedMarks.mp (e j).property
      let b := nextCut Z ha.2.1 hi
      have hb : a<b ∧ b≤r ∧ Z b=true ∧ (∀ t,a<t → t<b → Z t=false) := nextCut_spec ha.2.1 hi
      let W : Walls Z a b := ⟨hb.1,ha.2.2,hb.2.2.1,hb.2.2.2⟩
      have eq : a=(lastCut Z lo lx xr).val := congrArg Subtype.val (e.apply_symm_apply _)
      have ax : a≤x := by rw [eq];exact lastCut_le_pos lo lx xr
      have xb : x<b := by
        have E (a₁ a₂ : ℕ) (h : a₁=a₂) (h₁ : a₁<r) (h₂ : a₂<r) :
            nextCut Z h₁ hi=nextCut Z h₂ hi := by subst a₂;rfl
        exact (pos_lt_next_of_last lo hi lx xr).trans_eq
          (E _ _ eq.symm (mem_boundedMarks.mp (lastCut Z lo lx xr).property).2.1 ha.2.1)
      let T := parseCore s s0 marks nested k a b W
      let P := parserTrace s s0 marks nested k a b W
      let z := nodeInterval P (cutPath T.tree (T.route x ax xb) n)
      change z.1=k+1-(n+1) ∧ z.2.1≤x ∧ x<z.2.2
      simpa only [Nat.succ_sub_succ_eq_sub] using ih a b W ax xb n

private theorem native_cut_spec (C : Config D) {u : Geometry} {x l r : ℤ}
    (br : rootAt C u x=some (l,r)) (n : ℕ) :
    let p := cutPath (NativeT C u l r) (nativeRoute C br) n
    let z := pathInterval C br p
    z.1=D-n ∧ z.2.1≤offset x l ∧ offset x l<z.2.2 := by
  let c := shapeOf C.rates u l r
  have h : admissible c := actual_shape_admissible C.rates C.descending (cellAt_some.mp br)
  let T := (parsedShape C.s C.s0 c h).tree
  have e : NativeT C u l r=T := by unfold NativeT ActualTree shapeTree;rw [dite_eq_left h]
  let V := parserTrace C.s C.s0 (table c) h.1 D 0 c.1 h.2
  let m := offset x l
  let q := (parsedShape C.s C.s0 c h).route m (Nat.zero_le _) (offset_lt_cell br)
  have ve : physicalRootTrace C br=cast (congrArg (PhysicalTrace (table c) D 0 c.1) e.symm) V := rfl
  have eq : nativeRoute C br=cast (congrArg LeafPath e.symm) q := by
    unfold nativeRoute shapeRoute
    split
    · rfl
    · contradiction
  have transport (T₁ T₂ : PacketTree (flagP C.s)) (E : T₁=T₂)
      (P : PhysicalTrace (table c) D 0 c.1 T₂) (v : LeafPath T₂) :
      nodeInterval (cast (congrArg (PhysicalTrace (table c) D 0 c.1) E.symm) P)
        (cutPath T₁ (cast (congrArg LeafPath E.symm) v) n)=
      nodeInterval P (cutPath T₂ v n) := by
    subst T₂
    rfl
  let F (z : ℕ×ℕ×ℕ) := z.1=D-n ∧ z.2.1≤m ∧ m<z.2.2
  change F (nodeInterval (physicalRootTrace C br) (cutPath (NativeT C u l r) (nativeRoute C br) n))
  rw [ve,eq,transport (NativeT C u l r) T e V q]
  exact parsed_cut_spec C.s C.s0 (table c) h.1 D 0 c.1 h.2 m (Nat.zero_le _) (offset_lt_cell br) n

/-- The native ancestor stopped after n edges is the actual
level D−n physical cell containing the observed offset. -/
theorem native_cut_is_actual_cell (C : Config D) {u : Geometry} {x l r : ℤ}
    (br : rootAt C u x=some (l,r)) (n : ℕ) :
    let p := cutPath (NativeT C u l r) (nativeRoute C br) n
    let z := pathInterval C br p
    let k := (pathAddress C br p).1
    z.1=D-n ∧ rootAt (prefixConfig C k) u x=some (l+(z.2.1:ℤ),l+(z.2.2:ℤ)) := by
  let p := cutPath (NativeT C u l r) (nativeRoute C br) n
  let z := pathInterval C br p
  let k := (pathAddress C br p).1
  let c := shapeOf C.rates u l r
  have H := native_cut_spec C br n
  have K := native_node_interval (physicalRootTrace C br) p
  have kz : k.val=z.1 := rfl
  have xb := cellAt_some.mp br
  have xo : (offset x l:ℤ)=x-l := Int.toNat_of_nonneg (by have := xb.1;omega)
  have A (j : ℕ) (hj : j≤c.1) :
      table c z.1 j=marker (C.rates k) u (l+(j:ℤ)) := by
    rw [table_inside (by rw [←kz];exact k.isLt) (Nat.lt_succ_of_le hj)]
    rfl
  refine ⟨H.1,cellAt_some.mpr ?_⟩
  change brackets (marker (C.rates k) u) x (l+(z.2.1:ℤ)) (l+(z.2.2:ℤ))
  have hR : z.2.2≤c.1 := K.2.2.1
  have G := K.2.2.2
  change Walls (table c z.1) z.2.1 z.2.2 at G
  refine ⟨?_,?_,(A _ (G.1.le.trans hR)).symm.trans G.2.1,
    (A _ hR).symm.trans G.2.2.1,?_⟩
  · have hs : z.2.1≤offset x l := H.2.1
    omega
  · have hs : offset x l<z.2.2 := H.2.2
    omega
  · intro y ay byy
    have Y : (((y-l).toNat : ℕ):ℤ)=y-l := Int.toNat_of_nonneg (by omega)
    have yl : z.2.1<(y-l).toNat := by omega
    have yr : (y-l).toNat<z.2.2 := by omega
    have tab := A _ (yr.le.trans hR)
    rw [Y,show l+(y-l)=y by omega] at tab
    exact tab.symm.trans (G.2.2.2 _ yl yr)

/-- An ancestor that straddles the completion split is the unique
cell at that native level containing the splitting site. This
includes a left cell whose right wall is exactly h+1. -/
theorem native_crossing_cut_is_split_cell (C : Config D) {u : Geometry} {x l r : ℤ}
    (br : rootAt C u x=some (l,r)) (n : ℕ) (h : ℤ) :
    let p := cutPath (NativeT C u l r) (nativeRoute C br) n
    let z := pathInterval C br p
    let k := (pathAddress C br p).1
    let a := l+(z.2.1:ℤ)
    let b := l+(z.2.2:ℤ)
    ((x≤h ∧ h<b) ∨ (h<x ∧ a≤h)) →
      rootAt (prefixConfig C k) u h=some (a,b) := by
  dsimp only
  intro crossing
  have H := cellAt_some.mp (native_cut_is_actual_cell C br n).2
  apply cellAt_some.mpr
  refine ⟨?_,?_,H.2.2.1,H.2.2.2.1,H.2.2.2.2⟩
  · exact crossing.elim (fun h=>H.1.trans h.1) And.right
  · exact crossing.elim And.right (fun h=>h.1.trans H.2.1)

/-- The latest start used by the native paint has its physical
bottom cell containing the observed position, not merely the
querying sleeve start. Its true width also bounds that distance. -/
theorem native_latest_start_covers_observed_cell (C : Config D) (u : Geometry)
    {x s l r : ℤ} (q : latest C.width (bottomMark C u) x=some s)
    (b : rootAt (prefixConfig C (0 : Fin (D+1))) u s=some (l,r)) :
    l=s ∧ rootAt (prefixConfig C (0 : Fin (D+1))) u x=some (s,r) ∧ x<s+(C.width:ℤ) := by
  let z := bottomMark C u
  have A : brackets z s l r := cellAt_some.mp b
  have H := latest_spec q
  have box := mem_sleeve.mp H.1
  have ls : l=s := by
    by_contra hn
    exact Bool.false_ne_true ((A.2.2.2.2 s (lt_of_le_of_ne A.1 hn) A.2.1).symm.trans H.2.1)
  subst l
  have xr : x<r := by
    by_contra hx
    have hr : r∈sleeve C.width x := mem_sleeve.mpr ⟨by omega,by have := A.2.1;omega⟩
    have hh := H.2.2 r hr A.2.2.2.1
    exact (not_le_of_gt A.2.1) hh
  exact ⟨rfl,cellAt_some.mpr ⟨box.1,xr,A.2.2.1,A.2.2.2.1,A.2.2.2.2⟩,box.2⟩

end
end C186BK
