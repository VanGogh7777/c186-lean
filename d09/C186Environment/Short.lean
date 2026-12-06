module
public import C186Environment.ContactSections

@[expose] public section

/-! The actual frozen native owner of each physical site. It is selected
only by the old starts, flags and code masks, never by a payload value. -/
noncomputable section
namespace C186Environment
open Set Finset MeasureTheory ProbabilityTheory C186AR C186AS C186AT C186AV C186BD C186Mixed C186DenseCost
open scoped Classical ENNReal C186AR C186AS
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000

abbrev Owner := ℤ ⊕ ((ℕ×ℤ) ⊕ ((ℕ×ℕ)×ℤ))

def baseOwner (x : ℤ) : Owner := .inl x
def grainOwner (j : ℕ) (k : ℤ) : Owner := .inr (.inl (j,k))
def leafOwner (j : ℕ×ℕ) (k : ℤ) : Owner := .inr (.inr (j,k))

section Frozen
variable {b₀ ξ : ℝ} (b0 : 0<b₀) (b1 : b₀<1)

abbrev FrozenFill (b0 : 0<b₀) (b1 : b₀<1) (ξ : ℝ) :=
  BinaryLine×PayloadGrid b0 b1 ξ

def frozenFillLaw : Measure (FrozenFill b0 b1 ξ) :=
  (iid ℤ fairCoin).prod (payloadGridLaw b0 b1 (ξ:=ξ))

def frozenOldWorld (m : MaskGrid b0 b1 ξ) (w : FrozenFill b0 b1 ξ) : CutWorld b0 b1 ξ :=
  joinLiteralGrid b0 b1 (w.1,(m,w.2))

def siteDenseOwner (m : MaskGrid b0 b1 ξ) (j : ℕ) (x : ℤ) : Option Owner :=
  (latest (denseWidth j) (m.1 j) x).map (grainOwner j)

def siteSparseOwner (m : MaskGrid b0 b1 ξ) (j : ℕ×ℕ) (x : ℤ) : Option Owner :=
  let C := sparseC b0 b1 ξ j
  match latest C.width (bottomMark C (m.2 j).1) x with
  | none => none
  | some k => if frozenCode C (m.2 j) k then some (leafOwner j k) else none

def scaleOwner (m : MaskGrid b0 b1 ξ) (j : ℕ) (x : ℤ) : ℕ→Option Owner
  | 0 => siteDenseOwner b0 b1 m j x
  | n+1 => (siteSparseOwner b0 b1 m (j,n+1) x).or (scaleOwner m j x n)

def stageOwner (m : MaskGrid b0 b1 ξ) (x : ℤ) : ℕ→Owner
  | 0 => baseOwner x
  | n+1 => (scaleOwner b0 b1 m n x (originalDepth n)).getD (stageOwner m x n)

def readFrozenOwner (m : MaskGrid b0 b1 ξ) (w : FrozenFill b0 b1 ξ) (x : ℤ) : Owner→Bool
  | .inl k => w.1 k
  | .inr (.inl (j,k)) => valueAt (w.2.1 j k) (offset x k)
  | .inr (.inr (j,k)) =>
    let C := sparseC b0 b1 ξ j
    valueAt (choosePayload (frozenFlag C (m.2 j) k) ((w.2.2 j).1 k)) (offset x k)

theorem dense_owner_renders (m : MaskGrid b0 b1 ξ) (w : FrozenFill b0 b1 ξ) (j : ℕ) (x : ℤ) :
    (siteDenseOwner b0 b1 m j x).map (readFrozenOwner b0 b1 m w x) =
      markDense (denseWidth j) ((frozenOldWorld b0 b1 m w).2.1 j) x := by
  change ((latest (denseWidth j) (m.1 j) x).map (grainOwner j)).map
      (readFrozenOwner b0 b1 m w x) =
      (match latest (denseWidth j) (m.1 j) x with
        | none => none | some k => some (valueAt (w.2.1 j k) (offset x k)))
  cases a : latest (denseWidth j) (m.1 j) x <;> rfl

theorem sparse_owner_renders (m : MaskGrid b0 b1 ξ) (w : FrozenFill b0 b1 ξ)
    (j : ℕ×ℕ) (x : ℤ) :
    (siteSparseOwner b0 b1 m j x).map (readFrozenOwner b0 b1 m w x) =
      renderSparse (sparseC b0 b1 ξ j) ((frozenOldWorld b0 b1 m w).2.2 j).1 x := by
  let C := sparseC b0 b1 ξ j
  change _ = renderSparse C (joinSparseInputs C (m.2 j,(w.2.2 j).1)) x
  rw [frozen_paint_is_original]
  change ((match latest C.width (bottomMark C (m.2 j).1) x with
        | none => none
        | some k => if frozenCode C (m.2 j) k then some (leafOwner j k) else none)).map
      (readFrozenOwner b0 b1 m w x) =
      (match latest C.width (bottomMark C (m.2 j).1) x with
        | none => none
        | some k => if frozenCode C (m.2 j) k then
          some (valueAt (oldPayloadTape (frozenFlag C (m.2 j)) (w.2.2 j).1 k) (offset x k)) else none)
  cases a : latest C.width (bottomMark C (m.2 j).1) x with
  | none => rfl
  | some k =>
    by_cases f : frozenCode C (m.2 j) k
    · simp only [ite_eq_left f]; rfl
    · simp only [ite_eq_right f]; rfl

private theorem option_map_or (f : Owner→Bool) (u v : Option Owner) :
    (u.or v).map f = (u.map f).or (v.map f) := by cases u <;> rfl

theorem scale_owner_renders (m : MaskGrid b0 b1 ξ) (w : FrozenFill b0 b1 ξ)
    (D j n : ℕ) (x : ℤ) :
    let c := cutCharts b0 b1 ξ D false (frozenOldWorld b0 b1 m w)
    (scaleOwner b0 b1 m j x n).map (readFrozenOwner b0 b1 m w x)=
      scaleMerge n (c.1.2 j,fun R=>c.2 (j,R)) x := by
  intro c
  induction n with
  | zero => exact dense_owner_renders b0 b1 m w j x
  | succ n ih =>
    simp only [scaleOwner,option_map_or,scaleMerge,mergeMark,mergeMarkAt,ih]
    rw [sparse_owner_renders]
    have e : c.2 (j,n+1) =
        renderSparse (sparseC b0 b1 ξ (j,n+1)) ((frozenOldWorld b0 b1 m w).2.2 (j,n+1)).1 := by
      funext y
      simp [c,cutCharts,markCutSparse]
    rw [e]

theorem stage_owner_renders (m : MaskGrid b0 b1 ξ) (w : FrozenFill b0 b1 ξ)
    (D n : ℕ) (x : ℤ) :
    readFrozenOwner b0 b1 m w x (stageOwner b0 b1 m x n) =
      stagePaint n (splitGroup originalDepth (cutCharts b0 b1 ξ D false
        (frozenOldWorld b0 b1 m w))) x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change readFrozenOwner b0 b1 m w x
        ((scaleOwner b0 b1 m n x (originalDepth n)).getD (stageOwner b0 b1 m x n)) =
      (scaleMerge (originalDepth n) ((cutCharts b0 b1 ξ D false (frozenOldWorld b0 b1 m w)).1.2 n,
        fun R=>(cutCharts b0 b1 ξ D false (frozenOldWorld b0 b1 m w)).2 (n,R)) x).getD _
    rw [←scale_owner_renders b0 b1 m w D n (originalDepth n) x,←ih]
    cases scaleOwner b0 b1 m n x (originalDepth n) <;> rfl

def OwnerPhysical (D : ℕ) (x : ℤ) (o : Owner) : Prop :=
  match o with
  | .inl k => k=x
  | .inr (.inl (j,k)) => denseWidth j≤D ∧ k≤x ∧ x<k+(denseWidth j:ℤ)
  | .inr (.inr (j,k)) =>
    let C := sparseC b0 b1 ξ j
    C.width≤D ∧ k≤x ∧ x<k+(C.width:ℤ)

theorem owner_shared_implies_near (D : ℕ) (x y : ℤ) (o : Owner)
    (hx : OwnerPhysical b0 b1 (ξ:=ξ) D x o) (hy : OwnerPhysical b0 b1 (ξ:=ξ) D y o) :
    x=y ∨ (x<y+(D:ℤ) ∧ y<x+(D:ℤ)) := by
  rcases o with k|⟨j,k⟩|⟨j,k⟩
  · exact Or.inl (hx.symm.trans hy)
  · obtain ⟨hw,hx1,hx2⟩:=hx
    obtain ⟨_,hy1,hy2⟩:=hy
    have w : (denseWidth j:ℤ)≤D := by exact_mod_cast hw
    right
    omega
  · obtain ⟨hw,hx1,hx2⟩:=hx
    obtain ⟨_,hy1,hy2⟩:=hy
    have w : ((sparseC b0 b1 ξ j).width:ℤ)≤D := by exact_mod_cast hw
    right
    omega

end Frozen
end C186Environment
