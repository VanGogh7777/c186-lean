module
public import C186BI.Forest

@[expose] public section


/-! A replay keyed only by the physical origin and the native finite
closed root table. Both the original right wall and all inner marker
thresholds are retained in every local crop. -/
namespace C186BJ
open MeasureTheory C186AR C186AL C186AS C186BF C186BG C186BH C186BI
open scoped Classical C186AR C186AS C186BF C186BG C186BH
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

def keyTrace (C : Config D) (c : Shape D) (h : admissible c) :
    PhysicalTrace (table c) D 0 c.1 (shapeTree C.s C.s0 c) := by
  rw [shapeTree,dite_eq_left h]
  exact parserTrace C.s C.s0 (table c) h.1 D 0 c.1 h.2

theorem true_root_key_trace (C : Config D) {u : Geometry} {x l r : ℤ}
    (br : rootAt C u x=some (l,r)) :
    keyTrace C (shapeOf C.rates u l r) (actual_shape_admissible C.rates C.descending (cellAt_some.mp br)) =
      physicalRootTrace C br := rfl

def crop (c : Shape D) (k a b : ℕ) : Shape k :=
  ⟨b-a,fun j i=>table c j.val (a+i.val)⟩

theorem true_crop_shape (C : Config D) (k : Fin (D+1)) (u : Geometry) (l r : ℤ)
    {a b : ℕ} (ab : a≤b) (fit : b≤(r-l).toNat) :
    crop (shapeOf C.rates u l r) k.val a b=
      shapeOf (prefixConfig C k).rates u (l+(a:ℤ)) (l+(b:ℤ)) := by
  have n : ((l+(b:ℤ))-(l+(a:ℤ))).toNat=b-a := by omega
  unfold crop
  conv_rhs => rw [shapeOf,shapeAt,n]
  congr 1
  funext j i
  have jt := j.isLt
  have kt := k.isLt
  have it := i.isLt
  rw [table_inside (by omega : j.val<D+1) (by omega : a+i.val<(r-l).toNat+1)]
  change marker _ u (l+((a+i.val:ℕ):ℤ))=marker _ u (l+(a:ℤ)+(i.val:ℤ))
  rw [Int.natCast_add,add_assoc]
  rfl

private theorem crop_read (c : Shape D) {k a b j i : ℕ} (hj : j≤k) (hi : i≤b-a) :
    table (crop c k a b) j i=table c j (a+i) :=
  table_inside (Nat.lt_succ_of_le hj) (Nat.lt_succ_of_le hi)

private theorem crop_admissible {c : Shape D} (h : admissible c) {k a b : ℕ}
    (w : Walls (table c k) a b) : admissible (crop c k a b) := by
  have hab := w.1
  constructor
  · intro j i hji
    by_cases hj : j+1≤k
    · by_cases hi : i≤b-a
      · rw [crop_read c hj hi] at hji
        rw [crop_read c (by omega : j≤k) hi]
        exact h.1 j (a+i) hji
      · simp [table,crop,show ¬ i<b-a+1 by omega] at hji
    · simp [table,show ¬ j+1<k+1 by omega] at hji
  · refine ⟨by change 0<b-a;omega,?_,?_,?_⟩
    · rw [crop_read c le_rfl (Nat.zero_le _),Nat.add_zero]
      exact w.2.1
    · change table (crop c k a b) k (b-a)=true
      rw [crop_read c le_rfl le_rfl,show a+(b-a)=b by omega]
      exact w.2.2.1
    · intro i lo hi
      change i<b-a at hi
      rw [crop_read c le_rfl hi.le]
      exact w.2.2.2 (a+i) (by omega) (by omega)

private theorem crop_subparse (C : Config D) {c : Shape D} (h : admissible c)
    {k a b : ℕ} (w : Walls (table c k) a b) :
    (parseCore C.s C.s0 (table c) h.1 k a b w).tree=shapeTree C.s C.s0 (crop c k a b) := by
  let c' := crop c k a b
  have hp : admissible c' := crop_admissible h w
  have ha : a+0=a := Nat.add_zero _
  have hb : a+c'.1=b := by change a+(b-a)=b;have := w.1;omega
  have W : Walls (table c k) (a+0) (a+c'.1) := by rw [ha,hb];exact w
  have rebase := native_subparser_rebase C.s C.s0 (table c) (table c') h.1 hp.1 a k 0 c'.1 W hp.2
    (fun j i hj _ hi=>(crop_read c hj hi).symm)
  change (parseCore C.s C.s0 (table c) h.1 k a b w).tree=shapeTree C.s C.s0 c'
  rw [shapeTree,dite_eq_left hp]
  let A := {lr : ℕ×ℕ // Walls (table c k) lr.1 lr.2}
  let x : A := ⟨(a,b),w⟩
  let y : A := ⟨(a+0,a+c'.1),W⟩
  have ex : x=y := Subtype.ext (Prod.ext ha.symm hb.symm)
  exact (congrArg (fun t : A=>(parseCore C.s C.s0 (table c) h.1 k t.1.1 t.1.2 t.2).tree) ex).trans rebase

theorem key_path_tree (C : Config D) (c : Shape D) (h : admissible c)
    (q : NodePath (shapeTree C.s C.s0 c)) :
    let v := nodeInterval (keyTrace C c h) q
    nodeTree (shapeTree C.s C.s0 c) q=shapeTree C.s C.s0 (crop c v.1 v.2.1 v.2.2) := by
  let T := (parseCore C.s C.s0 (table c) h.1 D 0 c.1 h.2).tree
  have e : shapeTree C.s C.s0 c=T := by rw [shapeTree,dite_eq_left h];rfl
  let V := parserTrace C.s C.s0 (table c) h.1 D 0 c.1 h.2
  have tr : keyTrace C c h=cast (congrArg (PhysicalTrace (table c) D 0 c.1) e.symm) V := rfl
  have move (T₁ T₂ : PacketTree (flagP C.s)) (E : T₁=T₂)
      (V₂ : PhysicalTrace (table c) D 0 c.1 T₂) (p : NodePath T₁) :
      let P := cast (congrArg (PhysicalTrace (table c) D 0 c.1) E.symm) V₂
      let v := nodeInterval P p
      nodeTree T₁ p=shapeTree C.s C.s0 (crop c v.1 v.2.1 v.2.2) ↔
      (let p₂ := cast (congrArg NodePath E) p
       let v₂ := nodeInterval V₂ p₂
       nodeTree T₂ p₂=shapeTree C.s C.s0 (crop c v₂.1 v₂.2.1 v₂.2.2)) := by
    subst T₂
    rfl
  dsimp only
  rw [tr]
  let q₂ : NodePath T := cast (congrArg NodePath e) q
  exact (move _ _ e V q).mpr ((native_path_subparser C.s C.s0 (table c) h.1 D 0 c.1 h.2 q₂).trans
    (crop_subparse C h (native_node_interval V q₂).2.2.2))

def keySites (C : Config D) (l : ℤ) (c : Shape D) (h : admissible c)
    (w : PhysicalUpdateField C) : GeneTape C (shapeTree C.s C.s0 c) :=
  fun q =>
    let v := nodeInterval (keyTrace C c h) q
    let loc : PhysicalNode D :=
      (⟨v.1,Nat.lt_succ_of_le (native_node_interval (keyTrace C c h) q).1⟩,l+(v.2.1:ℤ))
    projectNode C loc (crop c v.1 v.2.1 v.2.2) (nodeTree _ q) (key_path_tree C c h q) (w loc)

/-- Root replay from the physical left wall and finite closed marker
table on the single common field. Off admissible tables the tree is
a leaf; its fallback is unused on every real root. -/
def replayRoot (C : Config D) (l : ℤ) (c : Shape D) (w : PhysicalUpdateField C) : RootRegister C c :=
  if h : admissible c then
    bottomUp C (shapeTree C.s C.s0 c) (keySites C l c h w)
  else
    (show EvalWord C (shapeTree C.s C.s0 c) from by
      rw [shapeTree,dite_eq_right h]
      exact false)

theorem replay_root_measurable (C : Config D) (l : ℤ) (c : Shape D) :
    Measurable (replayRoot C l c) := by
  unfold replayRoot
  split
  · rename_i h
    have ms : Measurable (keySites C l c h) := by
      apply Measurable.of_eval
      intro q
      exact (project_node_measurable _ _ _ _ _).comp (measurable_pi_apply _)
    let f (z : EvalWord C (shapeTree C.s C.s0 c)) : RootRegister C c := z
    exact (measurable_of_finite f).comp ((bottom_up_measurable C _).comp ms)
  · exact measurable_const

theorem replay_root_is_native_read (C : Config D) {I : Type*} (u : Geometry) (x l r : I→ℤ)
    (br : ∀ i,rootAt C u (x i)=some (l i,r i)) (w : PhysicalUpdateField C) (i : I) :
    replayRoot C (l i) (shapeOf C.rates u (l i) (r i)) w=
      commonForestRegisters C u x l r br w i := by
  let c := shapeOf C.rates u (l i) (r i)
  have h : admissible c := actual_shape_admissible C.rates C.descending (cellAt_some.mp (br i))
  unfold replayRoot commonForestRegisters
  rw [dite_eq_left h]
  change bottomUp C (shapeTree C.s C.s0 c) (keySites C (l i) c h w)=
    bottomUp C (shapeTree C.s C.s0 c) (commonForestTapes C u x l r br w i)
  congr 1
  funext q
  unfold keySites commonForestTapes
  change projectNode C _ _ (nodeTree _ q) _ _=projectNode C _ _ (nodeTree _ q) _ _
  have et : keyTrace C c h=physicalRootTrace C (br i) := true_root_key_trace C (br i)
  have ei : nodeInterval (keyTrace C c h) q=pathInterval C (br i) q := by rw [et];rfl
  let v := pathInterval C (br i) q
  have er : crop c v.1 v.2.1 v.2.2=pathShape C (br i) q :=
    true_crop_shape C (pathAddress C (br i) q).1 u (l i) (r i)
      (native_node_interval (physicalRootTrace C (br i)) q).2.2.2.1.le
      (native_node_interval (physicalRootTrace C (br i)) q).2.2.1
  -- Compare both raw projections with the same typed address and input tree.
  have align (v₁ v₂ : ℕ×ℕ×ℕ) (hv : v₁=v₂) (h₁ : v₁.1≤D) (h₂ : v₂.1≤D)
      (c₁ : Shape v₁.1) (c₂ : Shape v₂.1) (hc : HEq c₁ c₂)
      (e₁ : nodeTree (shapeTree C.s C.s0 c) q=shapeTree C.s C.s0 c₁)
      (e₂ : nodeTree (shapeTree C.s C.s0 c) q=shapeTree C.s C.s0 c₂) :
      let A : PhysicalNode D := (⟨v₁.1,Nat.lt_succ_of_le h₁⟩,l i+(v₁.2.1:ℤ))
      let B : PhysicalNode D := (⟨v₂.1,Nat.lt_succ_of_le h₂⟩,l i+(v₂.2.1:ℤ))
      projectNode C A c₁ _ e₁ (w A)=projectNode C B c₂ _ e₂ (w B) := by
    subst v₂
    cases eq_of_heq hc
    rfl
  exact align _ _ ei (native_node_interval (keyTrace C c h) q).1
    (native_node_interval (physicalRootTrace C (br i)) q).1 _ _
    (HEq.trans (by rw [ei]) (heq_of_eq er)) _ _

end
end C186BJ
