module
public import C186Converse.Rates
public import C186Tail.RateBounds
public import C186FairCost.FairEndpoint

@[expose] public section

/-! Exact native observation-law integration on the already fixed
Q-star material, with the actual two environmental thresholds. -/
namespace C186Converse
open Classical Finset Filter MeasureTheory C186AV C186AO C186AL C186AT C186Tail C186DenseCost
open scoped Topology ENNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3900000

private theorem native_fraction_measurable {N k : ℕ} (hk : k∈C186Pivot.scales N)
    (a : ℤ) (t : ℝ) :
    Measurable (badFraction a N k t) := by
  let S := starts N k
  let f : (Fin (4*N)→Bool)→ℝ := fun x=>
    ((∑ b∈S.attach, if (labelWidth k:ℝ)/Real.log t<
      C186Intensity.discrepancy (C186Intensity.view (start_two_right b.property hk) x)
      then (1:ℕ) else 0):ℕ)/(S.card:ℝ)
  have eq : badFraction a N k t=fun y=>f (C186AR.view a (4*N) y) := by
    funext y
    unfold badFraction
    apply congrArg (fun n : ℕ=>(n:ℝ)/(S.card:ℝ))
    unfold badLabels
    rw [Finset.card_filter]
    let g (b : ℕ) := if (labelWidth k:ℝ)/Real.log t<
      C186Intensity.discrepancy (localWord a b k y) then (1:ℕ) else 0
    change (∑ b∈S,g b)=_
    rw [←sum_attach S g]
    apply sum_congr rfl
    intro b _
    dsimp [g]
    rw [local_word_is_actual_padded_label b.property hk a y]
  rw [eq]
  exact (measurable_of_finite f).comp (C186AR.view_measurable _ _)

private theorem native_excess_measurable (a : ℤ) (N : ℕ) (lo hi t : ℝ) {s : ℝ}
    (s0 : 0≤s) :
    MeasurableSet {y : BinaryLine | s<nativeB a N lo hi t y} := by
  have eq : {y : BinaryLine | s<nativeB a N lo hi t y}=
      ⋃ k∈middleScales N lo hi t,{y : BinaryLine | s<badFraction a N k t y} := by
    ext y
    simp only [Set.mem_ofPred_eq,Set.mem_iUnion,nativeB_excess s0]
    exact ⟨fun ⟨k,hk,hh⟩=>⟨k,hk,hh⟩,fun ⟨k,hk,hh⟩=>⟨k,hk,hh⟩⟩
  rw [eq]
  apply MeasurableSet.iUnion
  intro k
  apply MeasurableSet.iUnion
  intro hk
  exact measurableSet_lt measurable_const
    (native_fraction_measurable (mem_filter.mp hk).1 a t)

/-- The genuine observed N-site probability is integrated against the
same fixed material. Three cases use the exact native environmental B;
the middle term is bounded by the larger partial-tail event, which
does not assert any conditional independence between B and the count. -/
theorem native_three_band_integral
    {b₀ bstar ξ : ℝ} (b0 : 0<b₀) (b1 : b₀<1) (bs : bstar∈Set.Icc (0:ℝ) 1) (ξ1 : 1≤ξ)
    {N r : ℕ} {u v t γ lo hi e A B : ℝ} (γ0 : 0≤γ) (γ1 : γ≤1)
    (tp : 0<t) (A0 : 0≤A) (B0 : 0≤B) (a : ℤ)
    (reg : ∀ y : BinaryLine,nativeB a N lo hi t y≤level t 2 e→
      observedTail γ u v t r (C186AR.view a N y)≤A)
    (part : ∀ y : BinaryLine,nativeB a N lo hi t y≤level t 1 e→
      observedTail γ u v t r (C186AR.view a N y)≤B) :
    let P := denseMixedMaterial b0 b1 ξ1 bs
    (actualObservedWindow (P.map (C186AR.view a N)) γ).real
      {x | r≤countLow u v (Real.exp (-t)) x} ≤
      A+P.real {y | level t 2 e<nativeB a N lo hi t y}*B+
        P.real {y | level t 1 e<nativeB a N lo hi t y} := by
  dsimp only
  let P := denseMixedMaterial b0 b1 ξ1 bs
  let L := {y | level t 2 e<nativeB a N lo hi t y}
  let H := {y | level t 1 e<nativeB a N lo hi t y}
  let f := C186AR.view a N (Y:=Bool)
  let F := observedTail (N:=N) γ u v t r
  have mF : Measurable F := measurable_of_finite _
  have mf : Measurable f := C186AR.view_measurable _ _
  let _ : IsProbabilityMeasure (P.map f) :=
    (Measure.isProbabilityMeasure_map_iff mf.aemeasurable).mpr inferInstance
  have mL : MeasurableSet L := native_excess_measurable _ _ _ _ _ (positive_level tp 2 e).le
  have mH : MeasurableSet H := native_excess_measurable _ _ _ _ _ (positive_level tp 1 e).le
  have law : (actualObservedWindow (P.map f) γ).real {x | r≤countLow u v (Real.exp (-t)) x}=
      ∫ y,F (f y) ∂P := by
    rw [actual_observed_event _ γ0 γ1]
    exact integral_map mf.aemeasurable mF.aestronglyMeasurable
  have integrable : Integrable (fun y=>F (f y)) P := by
    apply Integrable.of_bound (C:=1) (mF.comp mf).aestronglyMeasurable
    exact ae_of_all _ (fun y=>by
      have h := observedTail_unit γ0 γ1 u v t r (f y)
      change ‖F (f y)‖≤1
      rw [Real.norm_of_nonneg h.1]
      exact h.2)
  have iA : Integrable (fun _ : BinaryLine=>A) P := integrable_const _
  have iPL : Integrable (L.indicator fun _=>B) P := (integrable_const B).indicator mL
  have iPH : Integrable (H.indicator fun _=> (1:ℝ)) P := (integrable_const (1:ℝ)).indicator mH
  have pt (y : BinaryLine) : F (f y)≤A+L.indicator (fun _=>B) y+H.indicator (fun _=>1) y := by
    by_cases high : y∈H
    · rw [Set.indicator_of_mem high]
      exact (observedTail_unit γ0 γ1 u v t r (f y)).2.trans
        (by have g : 0≤L.indicator (fun _=>B) y := Set.indicator_nonneg (fun _ _=>B0) _; linarith only [A0,g])
    · rw [Set.indicator_of_notMem high,add_zero]
      by_cases low : y∈L
      · rw [Set.indicator_of_mem low]
        exact (part y (not_lt.mp high)).trans (by linarith only [A0])
      · rw [Set.indicator_of_notMem low,add_zero]
        exact reg y (not_lt.mp low)
  have I := integral_mono integrable ((iA.add iPL).add iPH) pt
  rw [law]
  apply I.trans_eq
  change (∫ y : BinaryLine, A+L.indicator (fun _=>B) y+H.indicator (fun _=>(1:ℝ)) y ∂P)
    =A+P.real L*B+P.real H
  have first : (∫ y : BinaryLine, A+L.indicator (fun _=>B) y+H.indicator (fun _=>(1:ℝ)) y ∂P) =
      (∫ y : BinaryLine, A+L.indicator (fun _=>B) y ∂P) +
        (∫ y : BinaryLine,H.indicator (fun _=>(1:ℝ)) y ∂P) := by
    simpa only [Pi.add_apply] using integral_add (iA.add iPL) iPH
  have second : (∫ y : BinaryLine,A+L.indicator (fun _=>B) y ∂P)=
      (∫ _ : BinaryLine,A ∂P)+(∫ y : BinaryLine,L.indicator (fun _=>B) y ∂P) := by
    simpa only [Pi.add_apply] using integral_add iA iPL
  rw [first,second,integral_const,integral_indicator_const B mL,integral_indicator_const (1:ℝ) mH]
  simp [measureReal_def,smul_eq_mul]

/-- The calibrated polynomial envelope on a genuine environmental band.
In the regular band the original h≤2 is used; in the partial band h≥1
makes the exact h−1 exponent nonnegative. -/
theorem native_band_polynomial_budget {t U C e h : ℝ}
    (t1 : 1≤t) (Cp : 0<C) (e0 : 0≤e) (hh : h∈Set.Icc (1:ℝ) 2)
    (u : U≤t^(h+e)) {B : ℝ} (B0 : 0≤B) :
    (B≤level t 2 e→C*(1+U*B)≤(2*C)*t^(2*e)) ∧
    (B≤level t 1 e→C*(1+U*B)≤(2*C)*t^(h-1+2*e)) := by
  have tp : 0<t := zero_lt_one.trans_le t1
  have powB (j : ℕ) (H : B≤level t j e) :
      U*B≤t^(h-(j:ℝ)+2*e) := by
    have eq : t^(h+e)*level t j e=t^(h-(j:ℝ)+2*e) := by
      unfold level
      rw [←Real.rpow_add tp]; congr 1; ring
    rw [←eq]
    exact mul_le_mul u H B0 (Real.rpow_nonneg tp.le _)
  constructor
  · intro B2
    have amp : U*B≤t^(2*e) := (powB 2 B2).trans
      (Real.rpow_le_rpow_of_exponent_le t1 (by push_cast; linarith only [hh.2]))
    have one := Real.one_le_rpow t1 (by positivity : 0≤2*e)
    have D := mul_le_mul_of_nonneg_left (add_le_add one amp) Cp.le
    linarith only [D,show C*(t^(2*e)+t^(2*e))=(2*C)*t^(2*e) by ring]
  · intro B1
    have amp := powB 1 B1
    have one := Real.one_le_rpow t1 (show 0≤h-1+2*e by linarith only [hh.1,e0])
    have D := mul_le_mul_of_nonneg_left (add_le_add one amp) Cp.le
    norm_num only [Nat.cast_one] at D
    linarith only [D,show C*(t^(h-1+2*e)+t^(h-1+2*e))=(2*C)*t^(h-1+2*e) by ring]

end
end C186Converse

