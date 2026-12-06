module
public import C186AW.SparseStrip
public import C186AV.Physical

@[expose] public section


/-! Put the actual sparse packet into its own chronological coordinate,
not an independently sampled fake settled field. Only later paints can
erase an activated prefix, including later depths of the same scale. -/
namespace C186AW
open Set MeasureTheory ProbabilityTheory C186AR C186AS C186AT C186AU C186AV
open scoped Classical ENNReal C186AR C186AS
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 5800000

def updateSparse (L : ℕ→ℕ→MarkLayer) (J K : ℕ) (M : MarkLayer) : ℕ→ℕ→MarkLayer :=
  fun j k=>if (j,k)=(J,K) then M else L j k

abbrev SparseSplit := MarkedLine×(StackWorld×SparseSequence)

def sparseInsert (J K : ℕ) (p : SparseSplit) : StackWorld×SparseSequence :=
  (p.2.1,Function.update p.2.2 (J,K) p.1)

private theorem sparse_insert_meas (J K : ℕ) : Measurable (sparseInsert J K) :=
  (measurable_fst.comp measurable_snd).prodMk
    (measurable_update'.comp ((measurable_snd.comp measurable_snd).prodMk measurable_fst))

private theorem sparse_insert_law (J K : ℕ) (M : MarkLayer) (D : ℕ→MarkLayer) (L : ℕ→ℕ→MarkLayer) :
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

def sparseLaterDepths (depth : ℕ→ℕ) (J K : ℕ) (j : ℕ) : Finset ℕ :=
  if j=J then (positiveDepths (depth j)).filter (fun r=>K<r) else positiveDepths (depth j)

private theorem paint_after_sparse (d K : ℕ) (a : MarkedLine) (s : ℕ→MarkedLine) (x : ℤ)
    (h0 : 0<K) (hk : K≤d) (paint : s K x=some false)
    (guard : ∀ r, K < r → r ≤ d → s r x=none) :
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

private theorem sparse_mark_survives (depth : ℕ→ℕ) (J K m : ℕ) (a : ℤ)
    (h0 : 0<K) (hd : K≤depth J) (p : SparseSplit)
    (silence : p.2∉nativeTileLate (sparseLaterDepths depth J K) J m a)
    (i : Fin m) (paint : p.1 (a+i.val)=some false) :
    settled (splitGroup depth (sparseInsert J K p)) (a+i.val)=false := by
  let x := a+(i.val:ℤ)
  let w := sparseInsert J K p
  let z := splitGroup depth w
  obtain ⟨D,Q⟩ := nativeTileLate_exact_noncontact _ J m a p.2 silence i
  have after (j : ℕ) (hj : J+1≤j) : z.2 j x=none := by
    change scaleMerge (depth j) (p.2.1.2 j,fun r=>Function.update p.2.2 (J,K) p.1 (j,r)) x=none
    rw [scale_merge_at_transparent]
    · exact D j (by omega)
    · intro r hr
      have ne : (j,r)≠(J,K) := fun u=>by
        have f := congrArg Prod.fst u
        omega
      rw [Function.update_of_ne ne]
      exact Q j (by omega) r (by simpa [sparseLaterDepths,show j≠J by omega] using hr)
  have now : z.2 J x=some false := by
    change scaleMerge (depth J) (p.2.1.2 J,fun r=>Function.update p.2.2 (J,K) p.1 (J,r)) x=some false
    apply paint_after_sparse _ _ _ _ _ h0 hd
    · simpa only [Function.update_self] using paint
    · intro r hr rd
      have ne : (J,r)≠(J,K) := fun u=>hr.ne' (congrArg Prod.snd u)
      rw [Function.update_of_ne ne]
      exact Q J le_rfl r (by
        rw [sparseLaterDepths,ite_eq_left rfl]
        exact Finset.mem_filter.mpr ⟨mem_positive_depths.mpr ⟨by omega,rd⟩,hr⟩)
  change settled z x=false
  rw [settled_eq_prefix z x (J+1) after,stagePaint,now]
  rfl

/-- Any genuine zero strip of the target sparse layer retains all its
sites on the independent exact later no-touch event. Both the measured
probability and the physical color predicate are those of the updated
native stationary grouped law. No independence of different sites of
the later guard is needed. -/
theorem actual_sparse_protected_strip_lower (depth : ℕ→ℕ) (J K m : ℕ) (a : ℤ)
    (Kpos : 0<K) (hd : K≤depth J) (M : MarkLayer)
    (D : ℕ→MarkLayer) (L : ℕ→ℕ→MarkLayer) :
    M.law {w | ∀ i : Fin m,w (a+i.val)=some false} *
        ((stackLaw D).prod (sparseGridLaw L))
          (nativeTileLate (sparseLaterDepths depth J K) J m a)ᶜ ≤
      stationaryStack (mixedSchedule depth D (updateSparse L J K M))
        {z | ∀ i : Fin m,z (a+i.val)=false} := by
  let _ := M.prob
  let P := M.law.prod ((stackLaw D).prod (sparseGridLaw L))
  let N := nativeTileLate (sparseLaterDepths depth J K) J m a
  let A : Set MarkedLine := {w | ∀ i : Fin m,w (a+i.val)=some false}
  let B : Set BinaryLine := {z | ∀ i : Fin m,z (a+i.val)=false}
  let F := settled ∘ splitGroup depth ∘ sparseInsert J K
  have mf : Measurable F := settled_measurable.comp
    ((splitGroup_measurable depth).comp (sparse_insert_meas J K))
  have mb : MeasurableSet B := by
    change MeasurableSet {z : BinaryLine | ∀ i : Fin m,z (a+i.val)=false}
    have eq : {z : BinaryLine | ∀ i : Fin m,z (a+i.val)=false}=
      ⋂ i : Fin m,{z : BinaryLine | z (a+i.val)=false} := by ext z; simp
    rw [eq]
    exact MeasurableSet.iInter fun _=>(measurable_pi_apply _) (measurableSet_singleton _)
  have law : P.map F=stationaryStack (mixedSchedule depth D (updateSparse L J K M)) := by
    unfold F stationaryStack
    rw [←Measure.map_map settled_measurable ((splitGroup_measurable depth).comp (sparse_insert_meas J K)),
      ←Measure.map_map (splitGroup_measurable depth) (sparse_insert_meas J K),sparse_insert_law,split_group_law]
  have inc : A ×ˢ Nᶜ ⊆ F ⁻¹' B := by
    intro p hp
    exact fun i=>sparse_mark_survives depth J K m a Kpos hd p hp.2 i (hp.1 i)
  calc
    _=P (A ×ˢ Nᶜ) := (Measure.prod_prod _ _).symm
    _≤P (F ⁻¹' B) := measure_mono inc
    _=_ := by rw [←Measure.map_apply mf mb,law]

private theorem contiguous_prefix_covers (C : Config R) (n : ℕ) (z : MarkedLine)
    (H : ∀ i : Fin n,prefixObserved C z (stripStart C.width n i)=true) :
    ∀ i : Fin (n*C.width),z (i.val:ℤ)=some false := by
  intro i
  let k := i.val/C.width
  have kn : k<n := (Nat.div_lt_iff_lt_mul C.positiveWidth).mpr i.isLt
  let j : Fin n := ⟨k,kn⟩
  let l : Fin C.width := ⟨i.val%C.width,Nat.mod_lt _ C.positiveWidth⟩
  have E : (stripStart C.width n j)+(l.val:ℤ)=(i.val:ℤ) := by
    have h : j.val*C.width + l.val=i.val := by
      dsimp [j,l,k]
      rw [Nat.mul_comm]
      exact Nat.div_add_mod _ _
    change ((j.val*C.width:ℕ):ℤ)+(l.val:ℤ)=(i.val:ℤ)
    exact_mod_cast h
  have h := H j
  rw [prefixObserved,decide_eq_true_eq] at h
  exact E ▸ h l

/-- Actual original pure sparse prefixes give a positive homogeneous
block in their real grouped stationary material whenever the independent
later no-touch event has positive measure on that block. The original
geometry and protected mass are constructed, not premises. -/
theorem original_sparse_settled_strip_pos {H S R s q : ℕ} (S2 : 1<S) (SH : S<H)
    (d : 0<R) (s0 : 0<s) (δ : UnitRate) (hp : flagP s=(δ:ℝ)/(S:ℝ)^3)
    {b η : ℝ} (b0 : 0<b) (b1 : b<1) (η0 : 0≤η)
    (hq : 0<q) (hS : S=2^q) (n J : ℕ) (depth : ℕ→ℕ) (hd : R≤depth J)
    (D : ℕ→MarkLayer) (L : ℕ→ℕ→MarkLayer)
    (guard : 0<((stackLaw D).prod (sparseGridLaw L))
      (nativeTileLate (sparseLaterDepths depth J R) J (n*S) 0)ᶜ) :
    let C := originalConfig H S R s (by omega) SH.le s0 δ hp b η b0 b1 η0
    let M := originalEightMarked C q hq hS (nativeBinaryRead q hq)
    0<stationaryStack (mixedSchedule depth D (updateSparse L J R M))
      {z | ∀ i : Fin (n*S), z (i.val:ℤ)=false} := by
  dsimp only
  let C := originalConfig H S R s (by omega) SH.le s0 δ hp b η b0 b1 η0
  let M := originalEightMarked C q hq hS (nativeBinaryRead q hq)
  have p := original_sparse_all_zero_strict S2 SH d s0 δ hp b0 b1 η0 hq hS n
  have inc : {z | ∀ i : Fin n,prefixObserved C z (stripStart S n i)=true} ⊆
      {z | ∀ i : Fin (n*S), z ((0:ℤ)+i.val)=some false} := by
    intro z z0 i
    simpa only [zero_add] using contiguous_prefix_covers C n z z0 i
  have pp := p.trans_le (measure_mono (μ:=M.law) inc)
  have Lw := actual_sparse_protected_strip_lower depth J R (n*S) 0 d hd M D L
  exact (pos_iff_ne_zero.mpr (mul_ne_zero pp.ne' guard.ne')).trans_le (by simpa only [zero_add] using Lw)

end
end C186AW
