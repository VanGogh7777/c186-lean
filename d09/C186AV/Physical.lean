module
public import C186AV.Grouping

@[expose] public section


/-! Exact selected dense-coordinate insertion and true retained physical tiles
in the final stationary scene, with all sparse depths kept chronological. -/
namespace C186AV
open MeasureTheory Set Finset C186AR C186AS C186AT C186AU
open scoped Classical ENNReal C186AR C186AS
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3200000

abbrev SplitDenseWorld := MarkedLine × (StackWorld × SparseSequence)

def insertDense (J : ℕ) (w : MarkedLine×StackWorld) : StackWorld :=
  (w.2.1,Function.update w.2.2 J w.1)

def withTarget (J : ℕ) (w : SplitDenseWorld) : StackWorld×SparseSequence :=
  (insertDense J (w.1,w.2.1),w.2.2)

theorem insertDense_measurable (J : ℕ) : Measurable (insertDense J) :=
  (measurable_fst.comp measurable_snd).prodMk
    (measurable_update'.comp ((measurable_snd.comp measurable_snd).prodMk measurable_fst))

theorem withTarget_measurable (J : ℕ) : Measurable (withTarget J) :=
  ((insertDense_measurable J).comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).prodMk
    (measurable_snd.comp measurable_snd)

theorem inserted_dense_world (J : ℕ) (T : MarkLayer) (D : ℕ→MarkLayer) :
    (T.law.prod (stackLaw D)).map (insertDense J)=stackLaw (Function.update D J T) := by
  let _ := T.prob
  let H := iid ℤ fairCoin
  let μ (j : ℕ) := (D j).law
  let A := Measure.infinitePi μ
  let P := T.law
  let B := Measure.infinitePi (Function.update μ J P)
  let g (w : MarkedLine×(ℕ→MarkedLine)) := Function.update w.2 J w.1
  have mg : Measurable g := measurable_update'.comp (measurable_snd.prodMk measurable_fst)
  have l : (P.prod A).map g=B := independent_update_pi μ J P
  have pres : MeasurePreserving (fun w : MarkedLine×(BinaryLine×(ℕ→MarkedLine))=>
      (w.2.1,(w.1,w.2.2))) (P.prod (H.prod A)) (H.prod (P.prod A)) := by
    have s : MeasurePreserving (Prod.map Prod.swap id) ((P.prod H).prod A) ((H.prod P).prod A) :=
      Measure.measurePreserving_swap.prod (MeasurePreserving.id A)
    exact (measurePreserving_prodAssoc H P A).comp
      (s.comp (measurePreserving_prodAssoc P H A).symm)
  have eq : insertDense J = (Prod.map id g) ∘
      (fun w : MarkedLine×(BinaryLine×(ℕ→MarkedLine))=>(w.2.1,(w.1,w.2.2))) := rfl
  change (P.prod (H.prod A)).map (insertDense J)=_
  rw [eq,←Measure.map_map (measurable_id.prodMap mg) pres.measurable,pres.map_eq,
    ←Measure.map_prod_map _ _ measurable_id mg,Measure.map_id,l]
  unfold stackLaw
  congr 2
  unfold B
  congr 1
  funext j
  by_cases hj : j=J
  · subst j;simp [μ,P]
  · simp [μ,P,Function.update_of_ne hj]

theorem with_target_law (J : ℕ) (T : MarkLayer) (D : ℕ→MarkLayer) (S : ℕ→ℕ→MarkLayer) :
    (T.law.prod ((stackLaw D).prod (sparseGridLaw S))).map (withTarget J)=
      (stackLaw (Function.update D J T)).prod (sparseGridLaw S) := by
  let _ := T.prob
  let e := (MeasurableEquiv.prodAssoc :
      ((MarkedLine×StackWorld)×SparseSequence) ≃ᵐ _)
  have eq : withTarget J=(Prod.map (insertDense J) id) ∘ e.symm := rfl
  rw [eq,←Measure.map_map ((insertDense_measurable J).prodMap measurable_id) e.symm.measurable,
    (measurePreserving_prodAssoc T.law (stackLaw D) (sparseGridLaw S)).symm.map_eq,
    ←Measure.map_prod_map _ _ (insertDense_measurable J) measurable_id,Measure.map_id,inserted_dense_world]

def nativeTargetLine (depth : ℕ→ℕ) (J : ℕ) : SplitDenseWorld→BinaryLine :=
  settled ∘ splitGroup depth ∘ withTarget J

theorem nativeTargetLine_measurable (depth : ℕ→ℕ) (J : ℕ) :
    Measurable (nativeTargetLine depth J) :=
  settled_measurable.comp ((splitGroup_measurable depth).comp (withTarget_measurable J))

theorem split_target_stationary_push (depth : ℕ→ℕ) (J : ℕ) (T : MarkLayer)
    (D : ℕ→MarkLayer) (S : ℕ→ℕ→MarkLayer) :
    (T.law.prod ((stackLaw D).prod (sparseGridLaw S))).map (nativeTargetLine depth J)=
      stationaryStack (mixedSchedule depth (Function.update D J T) S) := by
  unfold nativeTargetLine stationaryStack
  rw [←Measure.map_map settled_measurable ((splitGroup_measurable depth).comp (withTarget_measurable J)),
    ←Measure.map_map (splitGroup_measurable depth) (withTarget_measurable J),with_target_law,split_group_law]

theorem mem_positive_depths {k n : ℕ} : k∈positiveDepths n ↔ 0<k ∧ k≤n := by
  unfold positiveDepths
  simp only [Finset.mem_map,Finset.mem_range,Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨j,h,rfl⟩
    omega
  · rintro ⟨h,kn⟩
    exact ⟨k-1,by omega,by omega⟩

theorem scale_merge_at_transparent (n : ℕ) (d : MarkedLine) (q : ℕ→MarkedLine) (x : ℤ)
    (silent : ∀ R∈positiveDepths n,q R x=none) :
    scaleMerge n (d,q) x=d x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [scaleMerge,mergeMark,mergeMarkAt]
    rw [silent _ (mem_positive_depths.mpr ⟨by omega,le_rfl⟩),Option.none_or]
    apply ih
    intro j hj
    obtain ⟨jp,jn⟩ := mem_positive_depths.mp hj
    exact silent j (mem_positive_depths.mpr ⟨jp,jn.trans (Nat.le_succ _)⟩)

theorem actual_protected_tile_final_zero (depth : ℕ→ℕ) (J S : ℕ) (y : ℤ) (w : SplitDenseWorld)
    (p : ∀ i : Fin S,w.1 (y+i.val)=some false)
    (ret : w.2∉nativeTileLate (fun j=>positiveDepths (depth j)) J S y) :
    ∀ i : Fin S,nativeTargetLine depth J w (y+i.val)=false := by
  intro i
  let g := splitGroup depth (withTarget J w)
  let x := y+(i.val:ℤ)
  obtain ⟨D,A⟩ := nativeTileLate_exact_noncontact (fun j=>positiveDepths (depth j)) J S y w.2 ret i
  have after (j : ℕ) (hj : J+1≤j) : g.2 j x=none := by
    change scaleMerge (depth j) (Function.update w.2.1.2 J w.1 j,fun R=>w.2.2 (j,R)) x=none
    rw [scale_merge_at_transparent _ _ _ _ (A j (by omega)),
      Function.update_of_ne (by omega)]
    exact D j (by omega)
  have own : g.2 J x=some false := by
    change scaleMerge (depth J) (Function.update w.2.1.2 J w.1 J,fun R=>w.2.2 (J,R)) x=some false
    rw [scale_merge_at_transparent _ _ _ _ (A J le_rfl),Function.update_self]
    exact p i
  change settled g x=false
  rw [settled_eq_prefix g x (J+1) after,stagePaint,own]
  rfl

end
end C186AV
