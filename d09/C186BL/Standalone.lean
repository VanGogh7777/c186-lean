module
public import C186BL.Subtrace

@[expose] public section


/-! Natural restriction of the full physical child tapes and replayed
word at every true ambient descendant. -/
namespace C186BL
open C186AR C186AL C186AQ C186AS C186BG C186BH C186BI C186BJ C186BK
open scoped Classical C186AR C186AS C186BF C186BG C186BH
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3100000

def embedLevel (k : Fin (D+1)) (j : Fin (k.val+1)) : Fin (D+1) :=
  ⟨j.val,by have := j.isLt;have := k.isLt;omega⟩

def restrictField (C : Config D) (k : Fin (D+1)) (w : PhysicalUpdateField C) :
    PhysicalUpdateField (prefixConfig C k) :=
  fun v=>w (embedLevel k v.1,v.2)

private theorem same_projection_under_prefix (C : Config D) (k : Fin (D+1))
    (j : Fin (k.val+1)) (l : ℤ) (s : Shape j.val) (T : PacketTree (flagP C.s))
    (h : T=shapeTree C.s C.s0 s) (w : PhysicalUpdateField C) :
    projectNode C (embedLevel k j,l) s T h (w (embedLevel k j,l))=
      projectNode (prefixConfig C k) (j,l) s T h (restrictField C k w (j,l)) := by
  cases T <;> rfl

def subTape (C : Config D) (T : PacketTree (flagP C.s)) (w : GeneTape C T) (q : NodePath T) :
    GeneTape C (nodeTree T q) :=
  fun j=>cast (congrArg (NodeSeed C) (append_tree T q j)) (w (appendPath T q j))

private theorem normalized_bounds_transport {p : ℝ} {T U : PacketTree p}
    (e : T=U) (A : AbsTrace T) (B : AbsTrace U) (h : HEq A B) (q : NodePath T) :
    absoluteBounds (cutAbs A q)=absoluteBounds (cutAbs B (cast (congrArg NodePath e) q)) := by
  subst U
  cases eq_of_heq h
  rfl

private theorem compare_projected (C : Config D) (k : Fin (D+1)) (u : Geometry)
    (w : PhysicalUpdateField C) (v : PhysicalNode D) (j : PhysicalNode k.val)
    (ev : v=(embedLevel k j.1,j.2)) (r R : ℤ) (er : r=R)
    (T U : PacketTree (flagP C.s)) (e : T=U)
    (ht : T=shapeTree C.s C.s0 (shapeOf (prefixConfig C v.1).rates u v.2 r))
    (hu : U=shapeTree C.s C.s0 (shapeOf (prefixConfig (prefixConfig C k) j.1).rates u j.2 R)) :
    HEq (projectNode C v _ T ht (w v))
      (projectNode (prefixConfig C k) j _ U hu (restrictField C k w j)) := by
  subst v R U
  exact heq_of_eq (same_projection_under_prefix C k j.1 j.2 _ T hu w)

private theorem matching_tapes (C : Config D) {u : Geometry} {x l r : ℤ}
    (br : rootAt C u x=some (l,r)) (q : NodePath (NativeT C u l r)) {y : ℤ}
    (br' : let z := pathInterval C br q
           rootAt (prefixConfig C (pathAddress C br q).1) u y=
              some (l+(z.2.1:ℤ),l+(z.2.2:ℤ))) (w : PhysicalUpdateField C) :
    let z := pathInterval C br q
    let k := (pathAddress C br q).1
    let A := prefixConfig C k
    let a := l+(z.2.1:ℤ)
    let b := l+(z.2.2:ℤ)
    let e : nodeTree (NativeT C u l r) q=NativeT A u a b := native_path_relative_shape C br q
    ∀ i : NodePath (nodeTree (NativeT C u l r) q),
      HEq (subTape C _ (nativeTape C br w) q i)
        (nativeTape A br' (restrictField C k w) (cast (congrArg NodePath e) i)) := by
  let T := NativeT C u l r
  let z := pathInterval C br q
  let k := (pathAddress C br q).1
  let A := prefixConfig C k
  let a := l+(z.2.1:ℤ)
  let b := l+(z.2.2:ℤ)
  let U := NativeT A u a b
  let e : nodeTree T q=U := native_path_relative_shape C br q
  let N := normalizeTrace l (physicalRootTrace C br)
  let M := normalizeTrace a (physicalRootTrace A br')
  have me : HEq (cutAbs N q) M := native_subtrace_is_standalone C br q br'
  change ∀ i : NodePath (nodeTree T q), HEq (subTape C T (nativeTape C br w) q i)
    (nativeTape A br' (restrictField C k w) (cast (congrArg NodePath e) i))
  intro i
  let p := appendPath T q i
  let j : NodePath U := cast (congrArg NodePath e) i
  have E := (append_abs_bounds N q i).trans (normalized_bounds_transport e (cutAbs N q) M me i)
  have B : (pathInterval C br p).1=(pathInterval A br' j).1 ∧
      l+((pathInterval C br p).2.1:ℤ)=a+((pathInterval A br' j).2.1:ℤ) ∧
      l+((pathInterval C br p).2.2:ℤ)=a+((pathInterval A br' j).2.2:ℤ) := by
    change absoluteBounds (cutAbs N p)=absoluteBounds (cutAbs M j) at E
    rw [show absoluteBounds (cutAbs N p)=_ from normalize_cut_bounds l (physicalRootTrace C br) p,
      show absoluteBounds (cutAbs M j)=_ from normalize_cut_bounds a (physicalRootTrace A br') j] at E
    exact ⟨congrArg (fun t : ℕ×ℤ×ℤ=>t.1) E,congrArg (fun t : ℕ×ℤ×ℤ=>t.2.1) E,congrArg (fun t : ℕ×ℤ×ℤ=>t.2.2) E⟩
  let v := pathAddress C br p
  let v' := pathAddress A br' j
  have ev : v=(embedLevel k v'.1,v'.2) := Prod.ext (Fin.ext B.1) B.2.1
  have trees : nodeTree T p=nodeTree U j := (append_tree T q i).trans (by
    have F (S V : PacketTree (flagP C.s)) (h : S=V) (p₁ : NodePath S) :
        nodeTree S p₁=nodeTree V (cast (congrArg NodePath h) p₁) := by subst V;rfl
    exact F _ _ e i)
  have proj := compare_projected C k u w v v' ev _ _ B.2.2 _ _ trees
    (native_path_relative_shape C br p) (native_path_relative_shape A br' j)
  change HEq (subTape C T (nativeTape C br w) q i)
    (nativeTape A br' (restrictField C k w) j)
  unfold subTape
  have raw : HEq (nativeTape C br w p) (nativeTape A br' (restrictField C k w) j) := proj
  exact (cast_heq _ _).trans raw

private theorem bottom_up_prefix (C : Config D) (k : Fin (D+1)) (T : PacketTree (flagP C.s))
    (w : GeneTape C T) : bottomUp C T w=bottomUp (prefixConfig C k) T w := by
  induction T with
  | leaf=>rfl
  | node m d cs ih=>
    change w none (fun j=>bottomUp C (cs j) (fun p=>w (some ⟨j,p⟩)))=
      w none (fun j=>bottomUp (prefixConfig C k) (cs j) (fun p=>w (some ⟨j,p⟩)))
    exact congrArg (w none) (funext (fun j=>ih j _))

/-- The true restricted ambient raw tape evaluates to exactly the
standalone native local word, on the same physical field and with
the finite recursive typing transported, not averaged. -/
theorem native_subword_is_standalone (C : Config D) {u : Geometry} {x l r : ℤ}
    (br : rootAt C u x=some (l,r)) (q : NodePath (NativeT C u l r)) {y : ℤ}
    (br' : let z := pathInterval C br q
           rootAt (prefixConfig C (pathAddress C br q).1) u y=
              some (l+(z.2.1:ℤ),l+(z.2.2:ℤ))) (w : PhysicalUpdateField C) :
    let z := pathInterval C br q
    let k := (pathAddress C br q).1
    let A := prefixConfig C k
    let a := l+(z.2.1:ℤ)
    let b := l+(z.2.2:ℤ)
    HEq (bottomUp C (nodeTree (NativeT C u l r) q) (subTape C _ (nativeTape C br w) q))
      (replayRoot A a (shapeOf A.rates u a b) (restrictField C k w)) := by
  let z := pathInterval C br q
  let k := (pathAddress C br q).1
  let A := prefixConfig C k
  let a := l+(z.2.1:ℤ)
  let b := l+(z.2.2:ℤ)
  let U := NativeT A u a b
  let T := nodeTree (NativeT C u l r) q
  let w₁ := subTape C _ (nativeTape C br w) q
  let w₂ := nativeTape A br' (restrictField C k w)
  let e : T=U := native_path_relative_shape C br q
  have f (S V : PacketTree (flagP C.s)) (h : S=V) (v₁ : GeneTape C S) (v₂ : GeneTape A V)
      (g : ∀ j,HEq (v₁ j) (v₂ (cast (congrArg NodePath h) j))) :
      HEq (bottomUp C S v₁) (bottomUp A V v₂) := by
    subst V
    have eq : v₁=(v₂ : GeneTape C S) := funext (fun j=>eq_of_heq (g j))
    rw [eq,bottom_up_prefix C k]
  have F : HEq (bottomUp C T w₁) (bottomUp A U w₂) :=
    f T U e w₁ w₂ (matching_tapes C br q br' w)
  have G : replayRoot A a (shapeOf A.rates u a b) (restrictField C k w)=bottomUp A U w₂ :=
    replay_root_is_native_read A u (fun _ : Unit=>y) (fun _=>a) (fun _=>b) (fun _=>br') _ ()
  exact F.trans (heq_of_eq G.symm)

private def suffix {p : ℝ} : (T : PacketTree p)→(v : LeafPath T)→(n : ℕ)→
    LeafPath (nodeTree T (cutPath T v n))
  | .leaf,v,_=>v
  | .node _ _ _,v,0=>v
  | .node _ _ cs,v,n+1=>suffix (cs v.1) v.2 n

private theorem append_cut {p : ℝ} (T : PacketTree p) (v : LeafPath T) (n m : ℕ) :
    let q := cutPath T v n
    appendPath T q (cutPath (nodeTree T q) (suffix T v n) m)=cutPath T v (n+m) := by
  induction T generalizing n with
  | leaf=>rfl
  | node k d cs ih=>
    cases n with
    | zero=>simp only [Nat.zero_add,cutPath,suffix,appendPath,nodeTree]
    | succ n=>
      change some ⟨v.1,appendPath (cs v.1) (cutPath (cs v.1) v.2 n)
        (cutPath _ (suffix (cs v.1) v.2 n) m)⟩=cutPath (.node k d cs) v (n+1+m)
      rw [show n+1+m=n+m+1 by omega]
      exact congrArg (fun q : NodePath (cs v.1)=>(some ⟨v.1,q⟩ : NodePath (.node k d cs))) (ih v.1 v.2 n)

private def endPath {p : ℝ} : (T : PacketTree p)→LeafPath T→NodePath T
  | .leaf,_=>()
  | .node _ _ cs,v=>some ⟨v.1,endPath (cs v.1) v.2⟩

private theorem end_path_inj {p : ℝ} (T : PacketTree p) : Function.Injective (endPath T) := by
  induction T with
  | leaf=>intro x y _;cases x;cases y;rfl
  | node m d cs ih=>
    rintro ⟨i,x⟩ ⟨j,y⟩ h
    have e : (⟨i,endPath (cs i) x⟩ : Σ j,NodePath (cs j))=⟨j,endPath (cs j) y⟩ :=
      Option.some.inj h
    have H : i=j := congrArg Sigma.fst e
    subst j
    have f : endPath (cs i) x=endPath (cs i) y := eq_of_heq (Sigma.mk.inj_iff.mp e).2
    cases ih i f
    rfl

private theorem level_zero_leaf {p : ℝ} {T : PacketTree p} {f : ℕ→ℕ→Bool} {k l r : ℕ}
    (P : PhysicalTrace f k l r T) (q : NodePath T) (h : (nodeInterval P q).1=0) :
    nodeTree T q=.leaf := by
  induction P with
  | leaf=>rfl
  | node W d cs a b cont order children ih=>
    cases q with
    | none=>simp only [nodeInterval,Nat.add_one_ne_zero] at h
    | some v=>exact ih v.1 v.2 h

private theorem cut_equals_end {p : ℝ} (T : PacketTree p) (v : LeafPath T) (n : ℕ)
    (h : nodeTree T (cutPath T v n)=.leaf) : cutPath T v n=endPath T v := by
  induction T generalizing n with
  | leaf=>rfl
  | node m d cs ih=>
    cases n with
    | zero=>cases h
    | succ n=>
      exact congrArg (fun q : NodePath (cs v.1)=>(some ⟨v.1,q⟩ : NodePath (.node m d cs))) (ih v.1 v.2 n h)

private theorem matched_route_cut {p : ℝ} {T U : PacketTree p} (E : T=U)
    (v : LeafPath T) (m : ℕ) :
    cast (congrArg NodePath E) (cutPath T v m)=cutPath U (cast (congrArg LeafPath E) v) m := by
  subst U
  rfl

private theorem read_cut_word (C : Config D) (T : PacketTree (flagP C.s)) (w : GeneTape C T)
    (v : LeafPath T) (n : ℕ) :
    let q := cutPath T v n
    let S := nodeTree T q
    cutFlag C T w v n=readLeaf (flagP_nonneg C.s) (flagP_lt_one C.s0).le C.b0 C.b1 C.eta0
      S (suffix T v n) (bottomUp C S (subTape C T w q)) := by
  induction T generalizing n with
  | leaf=>
    have h : subTape C (.leaf : PacketTree (flagP C.s)) w ()=w := by
      funext x
      cases x
      rfl
    change _=readLeaf _ _ _ _ _ _ _ (bottomUp C .leaf (subTape C .leaf w ()))
    rw [h]
    rfl
  | node m d cs ih =>
    cases n with
    | zero=>
      have h : subTape C (.node m d cs) w none=w := by funext j;rfl
      change _=readLeaf _ _ _ _ _ _ _ (bottomUp C (.node m d cs) (subTape C (.node m d cs) w none))
      rw [h]
      rfl
    | succ n=>
      let V (j : NodePath (cs v.1)) : NodeSeed C (nodeTree (cs v.1) j) := w (some ⟨v.1,j⟩)
      exact ih v.1 V v.2 n

private theorem bottom_bracket (C : Config D) {u : Geometry} {x l r : ℤ}
    (br : rootAt C u x=some (l,r)) :
    let p := cutPath (NativeT C u l r) (nativeRoute C br) D
    let b := pathInterval C br p
    b.1=0 ∧ cellAt (bottomMark C u) x=some (l+(b.2.1:ℤ),l+(b.2.2:ℤ)) := by
  let p := cutPath (NativeT C u l r) (nativeRoute C br) D
  have H := native_cut_is_actual_cell C br D
  have e : (pathInterval C br p).1=0 := H.1.trans (Nat.sub_self D)
  have e' : (pathAddress C br p).1=0 := Fin.ext e
  refine ⟨e,?_⟩
  have P := H.2
  change rootAt (prefixConfig C (pathAddress C br p).1) u x=
    some (l+((pathInterval C br p).2.1:ℤ),l+((pathInterval C br p).2.2:ℤ)) at P
  rw [e'] at P
  exact P

private theorem exact_suffix_route (C : Config D) {u : Geometry} {x l r : ℤ}
    (br : rootAt C u x=some (l,r)) {n : ℕ} (nD : n≤D) :
    let T := NativeT C u l r
    let v := nativeRoute C br
    let q := cutPath T v n
    let z := pathInterval C br q
    let k := (pathAddress C br q).1
    let A := prefixConfig C k
    let a := l+(z.2.1:ℤ)
    let b := l+(z.2.2:ℤ)
    let br' := (native_cut_is_actual_cell C br n).2
    let e : nodeTree T q=NativeT A u a b := native_path_relative_shape C br q
    cast (congrArg LeafPath e) (suffix T v n)=nativeRoute A br' := by
  let T := NativeT C u l r
  let v := nativeRoute C br
  let q := cutPath T v n
  let z := pathInterval C br q
  let k := (pathAddress C br q).1
  let A := prefixConfig C k
  let a := l+(z.2.1:ℤ)
  let b := l+(z.2.2:ℤ)
  let br' := (native_cut_is_actual_cell C br n).2
  let U := NativeT A u a b
  let e : nodeTree T q=U := native_path_relative_shape C br q
  let N := normalizeTrace l (physicalRootTrace C br)
  let M := normalizeTrace a (physicalRootTrace A br')
  let v₁ : LeafPath U := cast (congrArg LeafPath e) (suffix T v n)
  let v₂ : LeafPath U := nativeRoute A br'
  let i := cutPath (nodeTree T q) (suffix T v n) k.val
  let j₁ := cutPath U v₁ k.val
  let j₂ := cutPath U v₂ k.val
  have correspond : cast (congrArg NodePath e) i=j₁ :=
    matched_route_cut e (suffix T v n) k.val
  have len : n+k.val=D := by have H := (native_cut_is_actual_cell C br n).1;change k.val=D-n at H;omega
  have ap : appendPath T q i=cutPath T v D :=
    (append_cut T v n k.val).trans (congrArg (fun j : ℕ=>cutPath T v j) len)
  have me : HEq (cutAbs N q) M := native_subtrace_is_standalone C br q br'
  have E := (append_abs_bounds N q i).trans (normalized_bounds_transport e (cutAbs N q) M me i)
  change absoluteBounds (cutAbs N (appendPath T q i))=
    absoluteBounds (cutAbs M (cast (congrArg NodePath e) i)) at E
  rw [ap,correspond] at E
  let p := cutPath T v D
  let b₀ := pathInterval C br p
  let b₁ := pathInterval A br' j₁
  let b₂ := pathInterval A br' j₂
  have d : (b₀.1,l+(b₀.2.1:ℤ),l+(b₀.2.2:ℤ))=(b₁.1,a+(b₁.2.1:ℤ),a+(b₁.2.2:ℤ)) :=
    (normalize_cut_bounds l (physicalRootTrace C br) p).symm.trans
      (E.trans (normalize_cut_bounds a (physicalRootTrace A br') j₁))
  obtain ⟨d₀,bc₀⟩:=bottom_bracket C br
  obtain ⟨d₂,bc₂⟩:=bottom_bracket A br'
  have both : (l+(b₀.2.1:ℤ),l+(b₀.2.2:ℤ))=(a+(b₂.2.1:ℤ),a+(b₂.2.2:ℤ)) :=
    Option.some.inj (bc₀.symm.trans bc₂)
  have lev : b₁.1=b₂.1 := (congrArg Prod.fst d).symm.trans (d₀.trans d₂.symm)
  have loc : a+(b₁.2.1:ℤ)=a+(b₂.2.1:ℤ) :=
    (congrArg (fun t : ℕ×ℤ×ℤ=>t.2.1) d).symm.trans (congrArg Prod.fst both)
  have eq : j₁=j₂ := native_node_address_injective a (physicalRootTrace A br') (Prod.ext lev loc)
  have f₁ := cut_equals_end U v₁ k.val (level_zero_leaf (physicalRootTrace A br') j₁ (lev.trans d₂))
  have f₂ := cut_equals_end U v₂ k.val (level_zero_leaf (physicalRootTrace A br') j₂ d₂)
  exact end_path_inj U (f₁.symm.trans (eq.trans f₂))

/-- The flag at the actual cut along the observed route is exactly
the flag read by the standalone closed physical replay on that cell. -/
theorem native_cut_flag_is_standalone (C : Config D) {u : Geometry} {x l r : ℤ}
    (br : rootAt C u x=some (l,r)) {n : ℕ} (nD : n≤D) (w : PhysicalUpdateField C) :
    let q := cutPath (NativeT C u l r) (nativeRoute C br) n
    let k := (pathAddress C br q).1
    let A := prefixConfig C k
    nativeCutFlag C br w n=anchoredFlag A u (replayRootField A (restrictField C k w)) x := by
  let T := NativeT C u l r
  let v := nativeRoute C br
  let q := cutPath T v n
  let z := pathInterval C br q
  let k := (pathAddress C br q).1
  let A := prefixConfig C k
  let a := l+(z.2.1:ℤ)
  let b := l+(z.2.2:ℤ)
  let br' := (native_cut_is_actual_cell C br n).2
  let U := NativeT A u a b
  let e : nodeTree T q=U := native_path_relative_shape C br q
  let w₁ := bottomUp C (nodeTree T q) (subTape C T (nativeTape C br w) q)
  let w₂ := replayRoot A a (shapeOf A.rates u a b) (restrictField C k w)
  have eq := native_subword_is_standalone C br q br' w
  have R := exact_suffix_route C br nD
  have trans (S V : PacketTree (flagP C.s)) (h : S=V) (u : LeafPath S) (v : LeafPath V)
      (eu : cast (congrArg LeafPath h) u=v) (w : EvalWord C S) (z : EvalWord A V) (e : HEq w z) :
      readLeaf (flagP_nonneg C.s) (flagP_lt_one C.s0).le C.b0 C.b1 C.eta0 S u w=
        readLeaf (flagP_nonneg A.s) (flagP_lt_one A.s0).le A.b0 A.b1 A.eta0 V v z := by
    subst V
    cases eu
    cases eq_of_heq e
    rfl
  have read := read_cut_word C T (nativeTape C br w) v n
  change nativeCutFlag C br w n=anchoredFlag A u (replayRootField A (restrictField C k w)) x
  unfold anchoredFlag
  have cell : rootAt A u x=some (a,b) := br'
  rw [cell]
  change nativeCutFlag C br w n=readRegister A (shapeOf A.rates u a b) (offset x a) w₂
  rw [readRegister,dite_eq_left (offset_lt_cell br')]
  exact read.trans (trans (nodeTree T q) U e (suffix T v n) (nativeRoute A br') R w₁ w₂ eq)

def cutLevel (C : Config D) {u : Geometry} {x l r : ℤ}
    (b : rootAt C u x=some (l,r)) (n : ℕ) : Fin (D+1) :=
  (pathAddress C b (cutPath (NativeT C u l r) (nativeRoute C b) n)).1

def cutBounds (C : Config D) {u : Geometry} {x l r : ℤ}
    (b : rootAt C u x=some (l,r)) (n : ℕ) : Cell :=
  let z := pathInterval C b (cutPath (NativeT C u l r) (nativeRoute C b) n)
  (l+(z.2.1:ℤ),l+(z.2.2:ℤ))

private theorem cut_level_eq (C : Config D) {u U : Geometry} {x l r L R : ℤ}
    (b : rootAt C u x=some (l,r)) (B : rootAt C U x=some (L,R)) (n : ℕ) :
    cutLevel C b n=cutLevel C B n :=
  Fin.ext ((native_cut_is_actual_cell C b n).1.trans (native_cut_is_actual_cell C B n).1.symm)

private theorem cut_bracket (C : Config D) {u : Geometry} {x l r : ℤ}
    (b : rootAt C u x=some (l,r)) (n : ℕ) :
    rootAt (prefixConfig C (cutLevel C b n)) u x=some (cutBounds C b n) :=
  (native_cut_is_actual_cell C b n).2

private theorem closed_cut_bounds (C : Config D) {u U : Geometry} {x l r L R : ℤ}
    (b : rootAt C u x=some (l,r)) (B : rootAt C U x=some (L,R)) (n : ℕ)
    (geom : ∀ y, (cutBounds C b n).1≤y → y≤(cutBounds C b n).2 → u y=U y) :
    cutBounds C b n=cutBounds C B n := by
  have q := cellAt_finite_agreement (cut_bracket C b n)
    (fun y yl yr=>by unfold marker;rw [geom y yl yr])
  change rootAt (prefixConfig C (cutLevel C b n)) U x=some (cutBounds C b n) at q
  rw [cut_level_eq C b B n] at q
  exact Option.some.inj (q.symm.trans (cut_bracket C B n))

/-- Shared physical data on an actual closed cut imply equality of
the descended flags, even with unrelated enclosing outer roots. -/
theorem native_shared_closed_cut_flag (C : Config D) {u U : Geometry} {x l r L R : ℤ}
    (b : rootAt C u x=some (l,r)) (B : rootAt C U x=some (L,R)) {n : ℕ} (nD : n≤D)
    (w v : PhysicalUpdateField C)
    (geom : ∀ y, (cutBounds C b n).1≤y → y≤(cutBounds C b n).2 → u y=U y)
    (tape : ∀ j : PhysicalNode D, (cutBounds C b n).1≤j.2 → j.2<(cutBounds C b n).2 → w j=v j) :
    nativeCutFlag C b w n=nativeCutFlag C B v n := by
  let A := cutLevel C b n
  let E := cutLevel C B n
  have G (j k : Fin (D+1)) (eq : j=k)
      (J : rootAt (prefixConfig C j) u x=some (cutBounds C b n)) :
      anchoredFlag (prefixConfig C j) u (replayRootField _ (restrictField C j w)) x=
        anchoredFlag (prefixConfig C k) U (replayRootField _ (restrictField C k v)) x := by
    subst k
    apply closed_native_cell_flag_agrees (prefixConfig C j) J _ _ geom
    intro a al ar
    exact tape (embedLevel j a.1,a.2) al ar
  exact (native_cut_flag_is_standalone C b nD w).trans
    ((G A E (cut_level_eq C b B n) (cut_bracket C b n)).trans
      (native_cut_flag_is_standalone C B nD v).symm)

def onSide (left : Bool) (h x : ℤ) : Prop := if left then x≤h else h<x

private theorem side_closed_interval (left : Bool) {h a b y : ℤ}
    (ha : onSide left h a) (hb : onSide left h b) (ay : a≤y) (yb : y≤b) :
    onSide left h y := by
  cases left
  · exact (show h<a from ha).trans_le ay
  · exact yb.trans (show b≤h from hb)

/-- If there is a genuinely shared closed ancestor, a mismatch on the
shared side requires a true changed-vector update at the split cell
of some strictly higher native level in one of the two worlds.
No matching-subflag assumption is needed. At the split leaf with
no wholly shared ancestor this theorem deliberately does not apply. -/
theorem shared_side_mismatch_forces_split_update (C : Config D) {u U : Geometry} {x l r L R : ℤ}
    (b : rootAt C u x=some (l,r)) (B : rootAt C U x=some (L,R)) (left : Bool) (h : ℤ)
    (w v : PhysicalUpdateField C) (xside : onSide left h x)
    (geom : ∀ y,onSide left h y → u y=U y)
    (tape : ∀ j : PhysicalNode D,onSide left h j.2 → w j=v j)
    (existsShared : ∃ n≤D,onSide left h (cutBounds C b n).1 ∧ onSide left h (cutBounds C b n).2)
    (diff : anchoredFlag C u (replayRootField C w) x≠anchoredFlag C U (replayRootField C v) x) :
    (∃ j<D,nativeChangedAt C b w j ∧
      rootAt (prefixConfig C (cutLevel C b j)) u h=some (cutBounds C b j)) ∨
    (∃ j<D,nativeChangedAt C B v j ∧
      rootAt (prefixConfig C (cutLevel C B j)) U h=some (cutBounds C B j)) := by
  let n := Nat.find existsShared
  obtain ⟨nD,al,ar⟩:=Nat.find_spec existsShared
  have H : nativeCutFlag C b w n=nativeCutFlag C B v n :=
    native_shared_closed_cut_flag C b B nD w v
      (fun y hl hr=>geom y (side_closed_interval left al ar hl hr))
      (fun a hl hr=>tape a (side_closed_interval left al ar hl hr.le))
  have no (j : ℕ) (hj : j<n) :
      ¬(onSide left h (cutBounds C b j).1 ∧ onSide left h (cutBounds C b j).2) :=
    fun s=>Nat.not_lt_of_ge (Nat.find_min' existsShared ⟨hj.le.trans nD,s⟩) hj
  have no' (j : ℕ) (hj : j<n) :
      ¬(onSide left h (cutBounds C B j).1 ∧ onSide left h (cutBounds C B j).2) := by
    rintro ⟨ha,hb⟩
    have eq := closed_cut_bounds C B b j
      (fun y yl yr=>(geom y (side_closed_interval left ha hb yl yr)).symm)
    exact no j hj ⟨eq ▸ ha,eq ▸ hb⟩
  have crossing {U' : Geometry} {l' r' : ℤ}
      (S' : rootAt C U' x=some (l',r')) (j : ℕ)
      (N : ¬(onSide left h (cutBounds C S' j).1 ∧ onSide left h (cutBounds C S' j).2)) :
      rootAt (prefixConfig C (cutLevel C S' j)) U' h=some (cutBounds C S' j) := by
    have E := cellAt_some.mp (cut_bracket C S' j)
    apply native_crossing_cut_is_split_cell C S' j h
    change (x≤h ∧ h<(cutBounds C S' j).2) ∨ (h<x ∧ (cutBounds C S' j).1≤h)
    cases left
    · have xs : h<x := xside
      exact Or.inr ⟨xs,le_of_not_gt (fun hh=>N ⟨hh,xs.trans E.2.1⟩)⟩
    · have xs : x≤h := xside
      exact Or.inl ⟨xs,lt_of_not_ge (fun hh=>N ⟨E.1.trans xs,hh⟩)⟩
  rcases native_flag_mismatch_forces_ancestor_change C b B w v n n H diff with
    ⟨j,hj,A⟩ | ⟨j,hj,A⟩
  · exact Or.inl ⟨j,hj.trans_le nD,A,crossing b j (no j hj)⟩
  · exact Or.inr ⟨j,hj.trans_le nD,A,crossing B j (no' j hj)⟩

end
end C186BL
