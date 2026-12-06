module
public import C186Environment.Leaf

@[expose] public section

/-! Rerender the literal partial layer with exactly its original flags,
code decisions, geometry, support and chronological owner. -/
noncomputable section
namespace C186Environment
open Set Finset MeasureTheory ProbabilityTheory C186AR C186AS C186AT
open scoped Classical ENNReal C186AR C186AS
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000

abbrev SparseCutWorld (C : Config D) := SparseWorld C×BinaryLine

def sparseCutLaw (C : Config D) (r : UnitRate) (Q₁ Q₀ : Measure (Grain C.width))
    [IsProbabilityMeasure Q₁] [IsProbabilityMeasure Q₀] : Measure (SparseCutWorld C) :=
  (sparseWorldLaw C Q₁ Q₀).prod (iid ℤ (startCoin r))

instance sparseCutLaw_prob (C : Config D) (r : UnitRate) (Q₁ Q₀ : Measure (Grain C.width))
    [IsProbabilityMeasure Q₁] [IsProbabilityMeasure Q₀] :
    IsProbabilityMeasure (sparseCutLaw C r Q₁ Q₀) := by unfold sparseCutLaw; infer_instance

def auxiliaryPayloadAt (C : Config D) (w : SparseCutWorld C) (k : ℤ) (i : ℕ) : Bool :=
  valueAt (choosePayload (w.2 k) (w.1.2.2 k).2) i

def auxiliarySparse (C : Config D) (w : SparseCutWorld C) : MarkedLine :=
  paintZ C.width (bottomMark C w.1.1) (codeAt C w.1) (auxiliaryPayloadAt C w)

theorem auxiliary_payload_measurable (C : Config D) (k : ℤ) (i : ℕ) :
    Measurable (fun w : SparseCutWorld C=>auxiliaryPayloadAt C w k i) := by
  have a : Measurable (fun w : SparseCutWorld C=>w.2 k) :=
    (measurable_pi_apply k).comp measurable_snd
  have b : Measurable (fun w : SparseCutWorld C=>(w.1.2.2 k).2) :=
    measurable_snd.comp ((measurable_pi_apply k).comp
      (measurable_snd.comp (measurable_snd.comp measurable_fst)))
  exact (measurable_of_finite (fun v : Bool × (Grain C.width×Grain C.width)=>
    valueAt (choosePayload v.1 v.2) i)).comp (a.prodMk b)

theorem auxiliary_sparse_measurable (C : Config D) : Measurable (auxiliarySparse C) := by
  apply Measurable.of_eval
  intro x
  apply paintZ_measurable x
  · intro k
    exact ((measurable_pi_apply k).comp (marker_measurable (C.rates 0))).comp
      (measurable_fst.comp measurable_fst)
  · intro k
    have f := selectedCode_measurable C (fun _=>k) measurable_const
    have T : MeasurableSet {w : SparseCutWorld C | codeAt C w.1 k=true} :=
      measurable_fst f
    apply measurable_to_countable'
    intro u
    cases u with
    | true => exact T
    | false =>
      change MeasurableSet {w : SparseCutWorld C | codeAt C w.1 k=false}
      rw [show {w : SparseCutWorld C | codeAt C w.1 k=false}=
        {w : SparseCutWorld C | codeAt C w.1 k=true}ᶜ by ext w; cases codeAt C w.1 k <;> simp]
      exact T.compl
  · exact auxiliary_payload_measurable C

theorem auxiliary_sparse_same_mask (C : Config D) (w : SparseCutWorld C) (x : ℤ) :
    (auxiliarySparse C w x).isSome=(renderSparse C w.1 x).isSome := by
  unfold auxiliarySparse renderSparse paintZ
  cases e : latest C.width (bottomMark C w.1.1) x with
  | none => rfl
  | some k => cases b : codeAt C w.1 k <;> simp [b]

theorem auxiliary_payload_on_matching_branch (C : Config D) (w : SparseCutWorld C)
    (k : ℤ) (i : ℕ) (h : w.2 k=anchoredFlag C w.1.1 w.1.2.1 k) :
    auxiliaryPayloadAt C w k i=payloadAt C w.1 k i := by
  unfold auxiliaryPayloadAt choosePayload payloadAt
  rw [h]

def badSelectedBranch (C : Config D) (site : Geometry→ℤ) : Set (SparseCutWorld C) :=
  {w | codeAt C w.1 (site w.1.1)=true ∧
    w.2 (site w.1.1)≠anchoredFlag C w.1.1 w.1.2.1 (site w.1.1)}

def prefixMismatch (C : Config D) (a : ℤ) (M : ℕ) : Set (SparseCutWorld C) :=
  {w | ∃ i : Fin M, auxiliarySparse C w (a+(i.val:ℤ))≠renderSparse C w.1 (a+(i.val:ℤ))}

theorem prefix_mismatch_measurable (C : Config D) (a : ℤ) (M : ℕ) :
    MeasurableSet (prefixMismatch C a M) := by
  have e : prefixMismatch C a M = ⋃ i : Fin M,
      {w : SparseCutWorld C | auxiliarySparse C w (a+(i.val:ℤ))≠
        renderSparse C w.1 (a+(i.val:ℤ))} := by ext w; simp [prefixMismatch]
  rw [e]
  refine MeasurableSet.iUnion fun i=>?_ 
  exact (measurableSet_eq_fun
    ((measurable_pi_apply _).comp (auxiliary_sparse_measurable C))
    ((measurable_pi_apply _).comp ((renderSparse_measurable C).comp measurable_fst))).compl

theorem mismatch_requires_bad_actual_owner (C : Config D) (w : SparseCutWorld C) (x : ℤ)
    (h : auxiliarySparse C w x≠renderSparse C w.1 x) :
    ∃ k∈sleeve C.width x, bottomMark C w.1.1 k=true ∧ geomLatest C x w.1.1=some k ∧
      w∈badSelectedBranch C (fun _=>k) := by
  unfold auxiliarySparse renderSparse paintZ at h
  cases e : latest C.width (bottomMark C w.1.1) x with
  | none => exact (h (by simp [e])).elim
  | some k =>
    have E := latest_spec e
    refine ⟨k,E.1,E.2.1,e,?_⟩
    by_cases kC : codeAt C w.1 k
    · refine ⟨kC,fun b=>?_⟩
      have eq := auxiliary_payload_on_matching_branch C w k (x-k).toNat b
      exact h (by simp [e,kC,eq])
    · exact (h (by simp [e,kC])).elim

/-- Only the actual owner of the left edge or a new interior mark can
charge the disagreement; no union over all prefix coordinates. -/
theorem prefix_mismatch_actual_candidates (C : Config D) (a : ℤ) (M : ℕ) :
    prefixMismatch C a M ⊆ badSelectedBranch C (firstCandidate C a) ∪
      ⋃ k∈Finset.Ioo a (a+M),badSelectedBranch C (fun _=>k) ∩
        {w : SparseCutWorld C | bottomMark C w.1.1 k=true} := by
  intro w hw
  obtain ⟨i,hi⟩:=hw
  let x:=a+(i.val:ℤ)
  obtain ⟨k,hk,hm,own,bad⟩:=mismatch_requires_bad_actual_owner C w x hi
  have H:=mem_sleeve.mp hk
  have ix:=i.isLt
  by_cases ka : k≤a
  · have ha : geomLatest C a w.1.1=some k := by
      apply latest_of_max (mem_sleeve.mpr ⟨ka,by omega⟩) hm
      intro j js jm
      by_contra! nj
      have jL := mem_sleeve.mp js
      have kmax := (latest_spec own).2.2
      exact (not_le_of_gt nj) (kmax j (mem_sleeve.mpr ⟨by omega,by omega⟩) jm)
    left
    simpa [badSelectedBranch,firstCandidate,ha] using bad
  · exact Or.inr (Set.mem_iUnion₂.mpr ⟨k,Finset.mem_Ioo.mpr ⟨by omega,by omega⟩,bad,hm⟩)

end C186Environment
