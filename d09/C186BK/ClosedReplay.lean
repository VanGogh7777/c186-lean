module
public import C186BK.SiteProduct

@[expose] public section


/-! Agreement of actual closed local subcells on either shared side.
Geometry includes the right wall; update addresses only use starts
strictly before it. -/
namespace C186BK
open C186AR C186AS C186BG C186BH C186BI C186BJ
open scoped Classical C186AR C186AS C186BF C186BG C186BH
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

theorem replay_root_uses_its_halfopen_starts (C : Config D) (l : ℤ) (c : Shape D)
    (w v : PhysicalUpdateField C)
    (agree : ∀ a : PhysicalNode D,l≤a.2 → a.2<l+(c.1:ℤ) → w a=v a) :
    replayRoot C l c w=replayRoot C l c v := by
  unfold replayRoot
  split
  · rename_i h
    congr 1
    funext q
    let P := keyTrace C c h
    let z := nodeInterval P q
    let a : PhysicalNode D := (⟨z.1,Nat.lt_succ_of_le (native_node_interval P q).1⟩,l+(z.2.1:ℤ))
    change projectNode C a _ _ _ (w a)=projectNode C a _ _ _ (v a)
    have L : l≤a.2 := by dsimp [a];omega
    have H : z.2.1<c.1 := (native_node_interval P q).2.2.2.1.trans_le
      (native_node_interval P q).2.2.1
    have R : a.2<l+(c.1:ℤ) := by
      dsimp [a]
      omega
    rw [agree a L R]
  · rfl

/-- This applies at any native level by using its prefix configuration.
Identical actual closed geometry and starts imply the same entire
local register, not just agreement of selected flag marginals. -/
theorem closed_native_cell_replay_agrees (C : Config D) {u U : Geometry}
    {x l r : ℤ} (br : rootAt C u x=some (l,r))
    (w v : PhysicalUpdateField C)
    (geom : ∀ i : ℤ, l ≤ i → i ≤ r → u i = U i)
    (tape : ∀ a : PhysicalNode D,l≤a.2 → a.2<r → w a=v a) :
    (shapeOf C.rates u l r=shapeOf C.rates U l r) ∧
      rootAt C U x=some (l,r) ∧
      HEq (replayRoot C l (shapeOf C.rates u l r) w)
        (replayRoot C l (shapeOf C.rates U l r) v) := by
  have walls := cellAt_some.mp br
  have lr : l≤r := walls.1.trans walls.2.1.le
  have br' : rootAt C U x=some (l,r) :=
    cellAt_finite_agreement br (fun i hl hr=>by unfold marker;rw [geom i hl hr])
  let c := shapeOf C.rates u l r
  have e : c=shapeOf C.rates U l r := shapeOf_finite_agreement C.rates lr geom
  have endE : l+(c.1:ℤ)=r := by
    change l+((r-l).toNat:ℤ)=r
    rw [Int.toNat_of_nonneg (sub_nonneg.mpr lr)]
    omega
  have H : replayRoot C l c w=replayRoot C l c v :=
    replay_root_uses_its_halfopen_starts C l c w v (fun a ha hb=>tape a ha (endE ▸ hb))
  have transport (a b : Shape D) (E : a=b)
      (K : replayRoot C l a w=replayRoot C l a v) :
      HEq (replayRoot C l a w) (replayRoot C l b v) := by
    subst b
    exact heq_of_eq K
  exact ⟨e,br',transport _ _ e H⟩

theorem closed_native_cell_flag_agrees (C : Config D) {u U : Geometry}
    {x l r : ℤ} (br : rootAt C u x=some (l,r))
    (w v : PhysicalUpdateField C)
    (geom : ∀ i : ℤ, l ≤ i → i ≤ r → u i = U i)
    (tape : ∀ a : PhysicalNode D,l≤a.2 → a.2<r → w a=v a) :
    anchoredFlag C u (replayRootField C w) x=anchoredFlag C U (replayRootField C v) x := by
  obtain ⟨e,br',H⟩:=closed_native_cell_replay_agrees C br w v geom tape
  unfold anchoredFlag
  rw [br,br']
  change readRegister C (shapeOf C.rates u l r) (offset x l)
      (replayRoot C l (shapeOf C.rates u l r) w)=
    readRegister C (shapeOf C.rates U l r) (offset x l)
      (replayRoot C l (shapeOf C.rates U l r) v)
  let c := shapeOf C.rates u l r
  let c' := shapeOf C.rates U l r
  have comp (a b : Shape D) (h : a=b) (u : RootRegister C a) (v : RootRegister C b)
      (h' : HEq u v) : readRegister C a (offset x l) u=readRegister C b (offset x l) v := by
    subst b
    rw [eq_of_heq h']
  exact comp c c' e _ _ H

theorem common_splice_left_cell_flag (C : Config D) (h : ℤ) (w v : CommonWorld C)
    {x l r : ℤ} (br : rootAt C w.1 x=some (l,r)) (side : r≤h) :
    anchoredFlag C w.1 (replayRootField C w.2.1) x=
      anchoredFlag C (commonSplice C h w v).1 (replayRootField C (commonSplice C h w v).2.1) x := by
  apply closed_native_cell_flag_agrees C br
  · intro i _ hi
    simp [commonSplice,hi.trans side]
  · intro a _ ha
    simp [commonSplice,ha.le.trans side]

theorem common_splice_right_cell_flag (C : Config D) (h : ℤ) (w v : CommonWorld C)
    {x l r : ℤ} (br : rootAt C v.1 x=some (l,r)) (side : h<l) :
    anchoredFlag C v.1 (replayRootField C v.2.1) x=
      anchoredFlag C (commonSplice C h w v).1 (replayRootField C (commonSplice C h w v).2.1) x := by
  apply closed_native_cell_flag_agrees C br
  · intro i hi _
    simp [commonSplice,not_le.mpr (side.trans_le hi)]
  · intro a ha _
    simp [commonSplice,not_le.mpr (side.trans_le ha)]

end
end C186BK
