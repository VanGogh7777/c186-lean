module
public import C186Environment.Channels

@[expose] public section

/-! Geometry-only representation of the actual long contact event.
No short-layer flags are included in this conditioning event. -/
noncomputable section
namespace C186Environment
open Set Finset MeasureTheory ProbabilityTheory C186AR C186AS C186AT C186AV C186BD C186Mixed C186DenseCost
open scoped Classical ENNReal C186AR C186AS
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3900000

private theorem paint_support_eq {S : ℕ} (z c : BinaryLine)
    (v v' : ℤ→ℕ→Bool) (x : ℤ) :
    (paintZ S z c v x).isSome=(paintZ S z c v' x).isSome := by
  unfold paintZ
  cases e : latest S z x with
  | none => rfl
  | some k => cases b : c k <;> simp [b]

private theorem window_hit_same_support (a : ℤ) (M : ℕ)
    (u v : MarkedLine) (e : ∀ x,(u x).isSome=(v x).isSome) :
    u∈windowHit a M ↔ v∈windowHit a M := by
  change (∃ i : Fin M,u (a+i.val)≠none)↔(∃ i : Fin M,v (a+i.val)≠none)
  refine exists_congr fun i=>?_
  simp only [Option.ne_none_iff_isSome,e (a+i.val)]

private theorem dense_same_contact {T : ℕ} (z : BinaryLine)
    (w u : ℤ→Grain T) (a : ℤ) (M : ℕ) :
    markDense T (zipper (z,w))∈windowHit a M ↔
      markDense T (zipper (z,u))∈windowHit a M := by
  apply window_hit_same_support
  exact fun x=>paint_support_eq z (fun _=>true) _ _ x

private theorem sparse_same_contact {R : ℕ} (C : Config R) (m : MaskInput C)
    (w u : LeafPayloadField C.width) (a : ℤ) (M : ℕ) :
    renderSparse C (joinSparseInputs C (m,w))∈windowHit a M ↔
      renderSparse C (joinSparseInputs C (m,u))∈windowHit a M := by
  rw [frozen_paint_is_original, frozen_paint_is_original]
  apply window_hit_same_support
  exact fun x=>paint_support_eq (bottomMark C m.1) (frozenCode C m) _ _ x

section FullMasks
variable {b₀ bstar ξ : ℝ} (b0 : 0<b₀) (b1 : b₀<1)
  (bs : bstar∈Icc (0:ℝ) 1) (hξ : 0≤ξ)

theorem raw_long_contact_measurable (D : ℕ) (a : ℤ) (M : ℕ) :
    MeasurableSet (Attached.longContact (ξ:=ξ) b0 b1 D a M) := by
  apply MeasurableSet.union
  · apply MeasurableSet.iUnion
    intro j
    by_cases p : D<denseWidth j
    · rw [Attached.denseContact,ite_eq_left p]
      have f : Measurable (fun w : CutWorld b0 b1 ξ=>w.2.1 j) :=
        (measurable_pi_apply j).comp (measurable_fst.comp measurable_snd)
      exact ((markDense_measurable _).comp f) (windowHit_measurable _ _)
    · simp [Attached.denseContact,p]
  · apply MeasurableSet.iUnion
    intro k
    by_cases p : k.2∈positiveDepths (originalDepth k.1) ∧ D<(sparseC b0 b1 ξ k).width
    · rw [Attached.sparseContact,ite_eq_left p]
      have f : Measurable (fun w : CutWorld b0 b1 ξ=>(w.2.2 k).1) :=
        measurable_fst.comp ((measurable_pi_apply k).comp (measurable_snd.comp measurable_snd))
      exact ((renderSparse_measurable _).comp f) (windowHit_measurable _ _)
    · simp [Attached.sparseContact,p]

theorem native_long_contact_depends_only_long_masks (D : ℕ) (a : ℤ) (M : ℕ)
    (m n : MaskGrid b0 b1 ξ) (p q : PayloadGrid b0 b1 ξ) (u v : BinaryLine)
    (hd : ∀ j,D<denseWidth j→m.1 j=n.1 j)
    (hs : ∀ k,D<(sparseC b0 b1 ξ k).width→m.2 k=n.2 k) :
    joinLiteralGrid b0 b1 (ξ:=ξ) (u,(m,p))∈Attached.longContact (ξ:=ξ) b0 b1 D a M ↔
      joinLiteralGrid b0 b1 (ξ:=ξ) (v,(n,q))∈Attached.longContact (ξ:=ξ) b0 b1 D a M := by
  simp only [Attached.longContact,Set.mem_union,Set.mem_iUnion]
  apply or_congr
  · apply exists_congr
    intro j
    by_cases h : D<denseWidth j
    · simp only [Attached.denseContact,ite_eq_left h,Set.mem_preimage,joinLiteralGrid]
      rw [hd j h]
      exact dense_same_contact _ _ _ a M
    · simp [Attached.denseContact,h]
  · apply exists_congr
    intro k
    by_cases h : k.2∈positiveDepths (originalDepth k.1) ∧ D<(sparseC b0 b1 ξ k).width
    · simp only [Attached.sparseContact,ite_eq_left h,Set.mem_preimage,joinLiteralGrid]
      rw [hs k h.2]
      exact sparse_same_contact _ _ _ _ a M
    · simp [Attached.sparseContact,h]

def noPayload : PayloadGrid b0 b1 ξ :=
  ((fun _ _ _=>false),(fun _=>(fun _=>(fun _=>false,fun _=>false),fun _=>false)))

def nativeLongMaskEvent (D : ℕ) (a : ℤ) (M : ℕ) : Set (MaskGrid b0 b1 ξ) :=
  {m | joinLiteralGrid b0 b1 (ξ:=ξ) ((fun _=>false),(m,noPayload (b0:=b0) (b1:=b1) (ξ:=ξ)))∈
    Attached.longContact (ξ:=ξ) b0 b1 D a M}

include bs hξ in
theorem native_long_mask_event_measurable (D : ℕ) (a : ℤ) (M : ℕ) :
    MeasurableSet (nativeLongMaskEvent (b0:=b0) (b1:=b1) (ξ:=ξ) D a M) :=
  ((native_full_raw_mask_payload_chart b0 b1 bs hξ).measurable.comp
    (measurable_const.prodMk (measurable_id.prodMk measurable_const)))
      (raw_long_contact_measurable (ξ:=ξ) b0 b1 D a M)

theorem native_long_contact_remix_iff (D : ℕ) (a : ℤ) (M : ℕ)
    (m fresh : MaskGrid b0 b1 ξ) (p : PayloadGrid b0 b1 ξ) (u : BinaryLine) :
    joinLiteralGrid b0 b1 (ξ:=ξ) (u,(replaceShortMasks b0 b1 (ξ:=ξ) D (m,fresh),p))∈
      Attached.longContact (ξ:=ξ) b0 b1 D a M ↔
      m∈nativeLongMaskEvent (b0:=b0) (b1:=b1) (ξ:=ξ) D a M := by
  apply native_long_contact_depends_only_long_masks <;> intro j h <;>
    simp [replaceShortMasks,h]

end FullMasks
end C186Environment
