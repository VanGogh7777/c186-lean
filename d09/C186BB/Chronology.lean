module
public import C186BA.MeasuredActivation
public import C186AW.SparseSettle

@[expose] public section


/-! Assemble the B336 native sparse target on the actual grouped
stationary tape, retaining the geometry/innovations on the source
side. Exact order is dense, then ascending sparse depth, then scale. -/
namespace C186BB
open Set MeasureTheory ProbabilityTheory C186AR C186AS C186AT C186AU C186AV C186AW
open scoped Classical ENNReal C186AR C186AS
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 600000

abbrev LaterTape := StackWorld×SparseSequence
abbrev SelectedWorld (C : Config R) := SparseWorld C×LaterTape

def settledFromTarget (C : Config R) (depth : ℕ→ℕ) (J K : ℕ)
    (w : SelectedWorld C) : BinaryLine :=
  settled (splitGroup depth (sparseInsert J K (renderSparse C w.1,w.2)))

def afterTarget (depth : ℕ→ℕ) (J K M : ℕ) (a : ℤ) : Set LaterTape :=
  nativeTileLate (sparseLaterDepths depth J K) J M a

theorem after_target_meas (depth : ℕ→ℕ) (J K M : ℕ) (a : ℤ) :
    MeasurableSet (afterTarget depth J K M a) :=
  nativeTileLate_measurable _ _ _ _

private theorem insert_meas (J K : ℕ) : Measurable (sparseInsert J K) :=
  (measurable_fst.comp measurable_snd).prodMk
    (measurable_update'.comp ((measurable_snd.comp measurable_snd).prodMk measurable_fst))

theorem settled_from_target_meas (C : Config R) (depth : ℕ→ℕ) (J K : ℕ) :
    Measurable (settledFromTarget C depth J K) := by
  let r (w : SelectedWorld C) := (renderSparse C w.1,w.2)
  have mr : Measurable r :=
    ((renderSparse_measurable C).comp measurable_fst).prodMk measurable_snd
  exact settled_measurable.comp ((splitGroup_measurable depth).comp ((insert_meas J K).comp mr))

private theorem insert_native_law (J K : ℕ) (M : MarkLayer) (D : ℕ→MarkLayer) (L : ℕ→ℕ→MarkLayer) :
    (M.law.prod ((stackLaw D).prod (sparseGridLaw L))).map (sparseInsert J K)=
      (stackLaw D).prod (sparseGridLaw (updateSparse L J K M)) := by
  let _ := M.prob
  let A (j : ℕ×ℕ) := (L j.1 j.2).law
  let F (p : MarkedLine×SparseSequence) := Function.update p.2 (J,K) p.1
  have mF : Measurable F := measurable_update'.comp (measurable_snd.prodMk measurable_fst)
  let V := (Measure.measurePreserving_swap.prod (MeasurePreserving.id (sparseGridLaw L))).comp
    (measurePreserving_prodAssoc M.law (stackLaw D) (sparseGridLaw L)).symm
  let W (w : SparseSplit) := (w.2.1,(w.1,w.2.2))
  have mW : MeasurePreserving W (M.law.prod ((stackLaw D).prod (sparseGridLaw L)))
      ((stackLaw D).prod (M.law.prod (sparseGridLaw L))) :=
    (measurePreserving_prodAssoc (stackLaw D) M.law (sparseGridLaw L)).comp V
  have eq : sparseInsert J K=(Prod.map id F) ∘ W := rfl
  rw [eq,←Measure.map_map (measurable_id.prodMap mF) mW.measurable,mW.map_eq,
    ←Measure.map_prod_map _ _ measurable_id mF,Measure.map_id]
  unfold sparseGridLaw
  rw [independent_update_pi A (J,K) M.law]
  congr 2
  funext j
  by_cases h : j=(J,K)
  · subst j; simp [updateSparse]
  · simp [Function.update_of_ne h,updateSparse,h,A]

/-- Push forward the actual joint target-world and later-tape law.
Only the original sparse target coordinate is replaced, so the
continued solution has the literal native grouped stationary law. -/
theorem selected_world_stationary_push (C : Config R) {q : ℕ} (hq : 0<q)
    (hS : C.width=2^q) (bit : BinaryRead q)
    (depth : ℕ→ℕ) (J K : ℕ) (D : ℕ→MarkLayer) (L : ℕ→ℕ→MarkLayer) :
    let a := actualFields q hq C.width hS
    let T := sparseWorldLaw C (flaggedWordLaw a bit) (unflaggedCodeLaw a bit)
    (T.prod ((stackLaw D).prod (sparseGridLaw L))).map (settledFromTarget C depth J K)=
      stationaryStack (mixedSchedule depth D (updateSparse L J K (originalEightMarked C q hq hS bit))) := by
  dsimp only
  let a := actualFields q hq C.width hS
  let T := sparseWorldLaw C (flaggedWordLaw a bit) (unflaggedCodeLaw a bit)
  let V := (stackLaw D).prod (sparseGridLaw L)
  let f (w : SelectedWorld C) : SparseSplit := (renderSparse C w.1,w.2)
  have mf : Measurable f := (renderSparse_measurable C).prodMap measurable_id
  have e : settledFromTarget C depth J K =
      settled ∘ splitGroup depth ∘ sparseInsert J K ∘ f := rfl
  have fe : (T.prod V).map f=(originalEightMarked C q hq hS bit).law.prod V := by
    change (T.prod V).map (Prod.map (renderSparse C) id)=_
    rw [←Measure.map_prod_map _ _ (renderSparse_measurable C) measurable_id,Measure.map_id]
    rfl
  rw [e,←Measure.map_map settled_measurable ((splitGroup_measurable depth).comp ((insert_meas J K).comp mf)),
    ←Measure.map_map (splitGroup_measurable depth) ((insert_meas J K).comp mf),
    ←Measure.map_map (insert_meas J K) mf,fe,insert_native_law,split_group_law]
  rfl

private theorem preserve_paint_at_depth (d K : ℕ) (a : MarkedLine) (s : ℕ→MarkedLine) (x : ℤ)
    (h0 : 0<K) (hk : K≤d) (paint : s K x=some false)
    (guard : ∀ r, K<r → r≤d → s r x=none) :
    scaleMerge d (a,s) x=some false := by
  induction d with
  | zero => omega
  | succ d ih =>
    change (s (d+1) x).or (scaleMerge d (a,s) x)=some false
    by_cases e : K=d+1
    · rw [←e,paint]
      rfl
    · have h : K<d+1 := lt_of_le_of_ne hk e
      rw [guard (d+1) h le_rfl,Option.none_or]
      exact ih (by omega) (fun _ r q=>guard _ r (by omega))

theorem actual_native_paint_survives (C : Config R) (depth : ℕ→ℕ) (J K M : ℕ) (a : ℤ)
    (K0 : 0<K) (Kd : K≤depth J) (w : SelectedWorld C)
    (guard : w.2∉afterTarget depth J K M a)
    (pure : ∀ i : Fin M,renderSparse C w.1 (a+i.val)=some false) :
    ∀ i : Fin M,settledFromTarget C depth J K w (a+i.val)=false := by
  intro i
  let x := a+(i.val:ℤ)
  let g := splitGroup depth (sparseInsert J K (renderSparse C w.1,w.2))
  obtain ⟨D,Q⟩ := nativeTileLate_exact_noncontact _ J M a w.2 guard i
  have after (j : ℕ) (hj : J+1≤j) : g.2 j x=none := by
    change scaleMerge (depth j) (w.2.1.2 j,fun r=>Function.update w.2.2 (J,K) (renderSparse C w.1) (j,r)) x=none
    rw [scale_merge_at_transparent]
    · exact D j (by omega)
    · intro r hr
      have ne : (j,r)≠(J,K) := fun u=>by
        have f := congrArg Prod.fst u
        omega
      rw [Function.update_of_ne ne]
      exact Q j (by omega) r (by simpa [sparseLaterDepths,show j≠J by omega] using hr)
  have own : g.2 J x=some false := by
    change scaleMerge (depth J) (w.2.1.2 J,fun r=>Function.update w.2.2 (J,K) (renderSparse C w.1) (J,r)) x=some false
    apply preserve_paint_at_depth _ _ _ _ _ K0 Kd
    · simpa only [Function.update_self] using pure i
    · intro r hr rd
      have ne : (J,r)≠(J,K) := fun u=>hr.ne' (congrArg Prod.snd u)
      rw [Function.update_of_ne ne]
      exact Q J le_rfl r (by
        rw [sparseLaterDepths,ite_eq_left rfl]
        exact Finset.mem_filter.mpr ⟨mem_positive_depths.mpr ⟨by omega,rd⟩,hr⟩)
  change settled g x=false
  rw [settled_eq_prefix g x (J+1) after,stagePaint,own]
  rfl

end
end C186BB
