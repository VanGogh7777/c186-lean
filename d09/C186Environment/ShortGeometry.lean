module
public import C186Environment.Short

@[expose] public section

/-! Off actual contact, every owned site in the observed span is a
literal background/dense/sparse source of diameter at most the cutoff.
The final renderer equals its actual finite physical owner, with no
extra stationarity or independence premise. -/
noncomputable section
namespace C186Environment
open Set Finset MeasureTheory C186AR C186AS C186AT C186AV C186AZ C186BD C186Mixed
open scoped Classical ENNReal C186AR C186AS
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5200000

section
variable {b₀ ξ : ℝ} (b0 : 0<b₀) (b1 : b₀<1)

private theorem native_off_dummy {D M : ℕ} {a : ℤ} {m : MaskGrid b0 b1 ξ}
    (off : m∉nativeLongMaskEvent b0 b1 D a M) :
    frozenOldWorld b0 b1 m ((fun _=>false),noPayload (b0:=b0) (b1:=b1) (ξ:=ξ)) ∉
      Attached.longContact (ξ:=ξ) b0 b1 D a M := off

private theorem site_in_window {x a : ℤ} {M : ℕ} (lo : a≤x) (hi : x<a+(M:ℤ)) :
    ∃ i : Fin M,x=a+(i.val:ℤ) := by
  have H : (x-a).toNat<M := by omega
  refine ⟨⟨(x-a).toNat,H⟩,?_⟩
  change x=a+((x-a).toNat:ℤ)
  omega

private theorem off_long_dense_owner {D M : ℕ} {a x : ℤ} {m : MaskGrid b0 b1 ξ}
    (off : m∉nativeLongMaskEvent b0 b1 D a M) (lo : a≤x) (hi : x<a+(M:ℤ))
    (j : ℕ) (large : D<denseWidth j) : siteDenseOwner b0 b1 m j x=none := by
  let w : FrozenFill b0 b1 ξ := ((fun _=>false),noPayload (b0:=b0) (b1:=b1) (ξ:=ξ))
  by_contra h
  have n : markDense (denseWidth j) ((frozenOldWorld b0 b1 m w).2.1 j) x≠none := by
    rw [←dense_owner_renders b0 b1 m w j x]
    cases e : siteDenseOwner b0 b1 m j x
    · exact (h e).elim
    · simp
  obtain ⟨i,e⟩:=site_in_window lo hi
  rw [e] at n
  apply native_off_dummy b0 b1 off
  left
  refine Set.mem_iUnion.mpr ⟨j,?_⟩
  rw [Attached.denseContact,ite_eq_left large]
  exact ⟨i,n⟩

private theorem off_long_sparse_owner {D M : ℕ} {a x : ℤ} {m : MaskGrid b0 b1 ξ}
    (off : m∉nativeLongMaskEvent b0 b1 D a M) (lo : a≤x) (hi : x<a+(M:ℤ))
    (j : ℕ×ℕ) (use : j.2∈positiveDepths (originalDepth j.1))
    (large : D<(sparseC b0 b1 ξ j).width) : siteSparseOwner b0 b1 m j x=none := by
  let w : FrozenFill b0 b1 ξ := ((fun _=>false),noPayload (b0:=b0) (b1:=b1) (ξ:=ξ))
  by_contra h
  have n : renderSparse (sparseC b0 b1 ξ j) ((frozenOldWorld b0 b1 m w).2.2 j).1 x≠none := by
    rw [←sparse_owner_renders b0 b1 m w j x]
    cases e : siteSparseOwner b0 b1 m j x
    · exact (h e).elim
    · simp
  obtain ⟨i,e⟩:=site_in_window lo hi
  rw [e] at n
  apply native_off_dummy b0 b1 off
  right
  refine Set.mem_iUnion.mpr ⟨j,?_⟩
  rw [Attached.sparseContact,ite_eq_left ⟨use,large⟩]
  exact ⟨i,n⟩

private theorem dense_owner_is_physical {D M : ℕ} {a x : ℤ} {m : MaskGrid b0 b1 ξ}
    (off : m∉nativeLongMaskEvent b0 b1 D a M) (lo : a≤x) (hi : x<a+(M:ℤ))
    (j : ℕ) (o : Owner) (owner : siteDenseOwner b0 b1 m j x=some o) :
    OwnerPhysical b0 b1 (ξ:=ξ) D x o := by
  have sd : denseWidth j≤D := by
    by_contra! ld
    rw [off_long_dense_owner b0 b1 off lo hi j ld] at owner
    cases owner
  unfold siteDenseOwner at owner
  cases e : latest (denseWidth j) (m.1 j) x with
  | none => simp [e] at owner
  | some k =>
    simp only [e,Option.map_some,Option.some.injEq] at owner
    subst o
    exact ⟨sd,(mem_sleeve.mp (latest_spec e).1)⟩

private theorem sparse_owner_is_physical {D M : ℕ} {a x : ℤ} {m : MaskGrid b0 b1 ξ}
    (off : m∉nativeLongMaskEvent b0 b1 D a M) (lo : a≤x) (hi : x<a+(M:ℤ))
    (j : ℕ×ℕ) (use : j.2∈positiveDepths (originalDepth j.1)) (o : Owner)
    (owner : siteSparseOwner b0 b1 m j x=some o) :
    OwnerPhysical b0 b1 (ξ:=ξ) D x o := by
  let C := sparseC b0 b1 ξ j
  have sd : C.width≤D := by
    by_contra! ld
    rw [off_long_sparse_owner b0 b1 off lo hi j use ld] at owner
    cases owner
  change (match latest C.width (bottomMark C (m.2 j).1) x with
    | none => none
    | some k => if frozenCode C (m.2 j) k then some (leafOwner j k) else none)=some o at owner
  cases e : latest C.width (bottomMark C (m.2 j).1) x with
  | none => simp [e] at owner
  | some k =>
    by_cases H : frozenCode C (m.2 j) k
    · simp only [e,ite_eq_left H,Option.some.injEq] at owner
      subst o
      exact ⟨sd,(mem_sleeve.mp (latest_spec e).1)⟩
    · simp [e,H] at owner

private theorem use_subdepth {r j : ℕ} (r0 : 0<r) (le : r≤originalDepth j) :
    r∈positiveDepths (originalDepth j) := by
  unfold positiveDepths
  exact Finset.mem_map.mpr ⟨r-1,Finset.mem_range.mpr (by omega),by simp;omega⟩

private theorem scale_owner_is_physical {D M : ℕ} {a x : ℤ} {m : MaskGrid b0 b1 ξ}
    (off : m∉nativeLongMaskEvent b0 b1 D a M) (lo : a≤x) (hi : x<a+(M:ℤ))
    (j n : ℕ) (use : n≤originalDepth j) (o : Owner)
    (owner : scaleOwner b0 b1 m j x n=some o) :
    OwnerPhysical b0 b1 (ξ:=ξ) D x o := by
  induction n with
  | zero => exact dense_owner_is_physical b0 b1 off lo hi j o owner
  | succ n ih =>
    have tag := use_subdepth (j:=j) (Nat.zero_lt_succ _) use
    unfold scaleOwner at owner
    cases e : siteSparseOwner b0 b1 m (j,n+1) x with
    | none =>
      exact ih ((Nat.le_succ n).trans use) (by simpa only [e,Option.none_or] using owner)
    | some k =>
      simp only [e,Option.some_or,Option.some.injEq] at owner
      subst k
      exact sparse_owner_is_physical b0 b1 (D:=D) (M:=M) (a:=a) (x:=x) (m:=m)
        off lo hi (j,n+1) tag o e

theorem actual_stage_owner_physical {D M : ℕ} {a x : ℤ} {m : MaskGrid b0 b1 ξ}
    (off : m∉nativeLongMaskEvent b0 b1 D a M) (lo : a≤x) (hi : x<a+(M:ℤ))
    (N : ℕ) : OwnerPhysical b0 b1 (ξ:=ξ) D x (stageOwner b0 b1 m x N) := by
  induction N with
  | zero => rfl
  | succ n ih =>
    unfold stageOwner
    cases e : scaleOwner b0 b1 m n x (originalDepth n) with
    | none => exact ih
    | some o => exact scale_owner_is_physical b0 b1 off lo hi n _ le_rfl o e

private theorem layer_after_cut_inactive {D M : ℕ} {a x : ℤ} {m : MaskGrid b0 b1 ξ}
    (off : m∉nativeLongMaskEvent b0 b1 D a M) (lo : a≤x) (hi : x<a+(M:ℤ))
    (j : ℕ) (long : D+2≤j) :
    scaleOwner b0 b1 m j x (originalDepth j)=none := by
  have dh : D<denseWidth j := by
    have w : j≤2^j := (Nat.lt_two_pow_self (n:=j)).le
    unfold denseWidth
    omega
  have f (R : ℕ) : D<(sparseC b0 b1 ξ (j,R)).width := by
    have j2 : 2≤j := by omega
    have eq := (native_configs_scales b0 b1 (mixEta_nonneg ξ) j2 R).1
    have le := sparseWidth_ge j2
    have target : (sparseC b0 b1 ξ (j,R)).width=sparseWidth j := eq
    rw [target]
    omega
  have h (n : ℕ) (u : n≤originalDepth j) : scaleOwner b0 b1 m j x n=none := by
    induction n with
    | zero => exact off_long_dense_owner b0 b1 off lo hi j dh
    | succ n ih =>
      have S := off_long_sparse_owner b0 b1 off lo hi (j,n+1)
        (use_subdepth (j:=j) (Nat.zero_lt_succ _) u) (f (n+1))
      simp only [scaleOwner,S,Option.none_or,ih ((Nat.le_succ n).trans u)]
  exact h _ le_rfl

/-- Actual observation off contact, not a truncated proxy: each location
of the padded physical span already has its final owner by stage D+2. -/
theorem native_final_off_contact_owner {D M : ℕ} {a x : ℤ} {m : MaskGrid b0 b1 ξ}
    (off : m∉nativeLongMaskEvent b0 b1 D a M) (lo : a≤x) (hi : x<a+(M:ℤ))
    (w : FrozenFill b0 b1 ξ) :
    materialCut b0 b1 ξ D false (frozenOldWorld b0 b1 m w) x =
      readFrozenOwner b0 b1 m w x (stageOwner b0 b1 m x (D+2)) := by
  let c := splitGroup originalDepth (cutCharts b0 b1 ξ D false (frozenOldWorld b0 b1 m w))
  change settled c x=_
  rw [stage_owner_renders b0 b1 m w D (D+2) x]
  apply settled_eq_prefix
  intro j H
  have e := scale_owner_renders b0 b1 m w D j (originalDepth j) x
  have z := layer_after_cut_inactive b0 b1 off lo hi j H
  rw [z] at e
  exact e.symm

end
end C186Environment
