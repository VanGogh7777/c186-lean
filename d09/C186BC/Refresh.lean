module
public import C186BC.PackedBoxes
public import C186AP.Compact

@[expose] public section


/-! Real guarded successes after independent coordinate refresh.
Conditional on the settled latent word, the actual native product
channel restricts to the disjoint guarded boxes. The min--max
spectral count is not replaced by the number of synthetic trials. -/
namespace C186BC
open Set MeasureTheory C186AR C186AS C186AT C186AU C186AV C186AO C186AP C186AX C186BA C186BB
open scoped Classical ENNReal C186AR C186AS
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 900000

/-- Apply physical completed trials to the fitted retained boxes, then
integrate the actual refresh law over the same settled latent field. -/
theorem native_observed_retained {I : Type*} [Fintype I]
    (C : Config R) (win : I→ℤ) (W : I→ℕ) (j : I)
    (P : Measure BinaryLine) [IsProbabilityMeasure P]
    {N B r m : ℕ} (Wfit : W j≤N) (B0 : 0<B) (enough : r*m≤packedCapacity C (W j) B)
    {γ u v t s : ℝ} (γ0 : 0≤γ) (γ1 : γ≤1)
    (energy : 2*Real.exp (-s)^2≤Real.exp (-t)^2) :
    P.real (settledPrefixes C win W)*(1-Real.exp (-(trialProb γ u v s B)*(m:ℝ)))^r≤
      (actualObservedWindow (P.map (view (win j) N)) γ).real
        {x | r≤countLow u v (Real.exp (-t)) x} := by
  let A := settledPrefixes C win W
  let f := view (win j) N (Y:=Bool)
  have mf : Measurable f := view_measurable _ _
  have mA : MeasurableSet A := settled_prefixes_meas C win W
  let _ : IsProbabilityMeasure (P.map f) := (Measure.isProbabilityMeasure_map_iff mf.aemeasurable).mpr inferInstance
  let E : Set (Fin N→Bool) := {x | r≤countLow u v (Real.exp (-t)) x}
  let F := observedTail (N:=N) γ u v t r
  let q := (1-Real.exp (-(trialProb γ u v s B)*(m:ℝ)))^r
  have mF : Measurable F := measurable_of_finite _
  have read : (actualObservedWindow (P.map f) γ).real E=∫ z,F (f z) ∂P := by
    rw [actual_observed_event _ γ0 γ1 E]
    exact integral_map mf.aemeasurable mF.aestronglyMeasurable
  have I : Integrable (fun z=>F (f z)) P := by
    apply Integrable.of_bound (C:=1) (mF.comp mf).aestronglyMeasurable
    exact ae_of_all _ (fun z=>by
      have h := observedTail_unit γ0 γ1 u v t r (f z)
      change ‖observedTail γ u v t r (f z)‖≤1
      rw [Real.norm_of_nonneg h.1]
      exact h.2)
  have G : (∫ z,A.indicator (fun _=>q) z ∂P)≤∫ z,F (f z) ∂P := by
    apply integral_mono_ae ((integrable_const q).indicator mA) I
    apply ae_of_all
    intro z
    by_cases h : z∈A
    · rw [Set.indicator_of_mem h]
      obtain ⟨Q,pure⟩ := packed_retained_guards C win W z h j Wfit B0 enough
      have Rk := pure_rank_lower (a:=u) (b:=v) γ0 γ1 (Real.exp_pos (-t)).le energy Q (f z) pure
      simp only [Fintype.card_fin] at Rk
      have p := trial_probability_unit (a:=u) (b:=v) (s:=s) γ0 γ1 B
      exact (exponential_batch_lower p.1 p.2 m r).trans Rk
    · rw [Set.indicator_of_notMem h]
      exact (observedTail_unit γ0 γ1 u v t r (f z)).1
  have h := integral_indicator_const (μ:=P) (s:=A) q mA
  rw [h,smul_eq_mul] at G
  exact G.trans_eq read.symm

/-- Exact normalized guarded exposure from the fitted batch pool.
The full observed word can extend the dyadic host by up to a factor
two. No claim about the later r, U and t exponent calibration is
made simply from this finite lower. -/
theorem native_observed_exposure {I : Type*} [Fintype I]
    (C : Config R) (win : I→ℤ) (W : I→ℕ) (j : I)
    (P : Measure BinaryLine) [IsProbabilityMeasure P]
    {N B r : ℕ} (Wfit : W j≤N) (NW : N≤2*W j)
    (B0 : 0<B) (Bfit : B≤C.width) (r0 : 0<r)
    (runs : 0<W j/(3*C.width)) (many : 2≤prefixFraction*(W j:ℝ)/(96*(C.width:ℝ)^2))
    (rfit : r≤packedCapacity C (W j) B)
    {γ u v t s c : ℝ} (γ0 : 0≤γ) (γ1 : γ≤1) (c0 : 0≤c)
    (sharp : c*(B:ℝ)*Real.exp (-(C186AJ.kappa γ u v)*t)≤trialProb γ u v s B)
    (energy : 2*Real.exp (-s)^2≤Real.exp (-t)^2) :
    let U := (N:ℝ)*Real.exp (-(C186AJ.kappa γ u v)*t)
    P.real (settledPrefixes C win W)*
      (1-Real.exp (-(c*prefixFraction*U/(1536*(C.width:ℝ)*(r:ℝ)))))^r ≤
      (actualObservedWindow (P.map (view (win j) N)) γ).real
        {x | r≤countLow u v (Real.exp (-t)) x} := by
  dsimp only
  let m := packedCapacity C (W j) B/r
  obtain ⟨enough,rate⟩ := packed_batch_intensity C B0 r0 Bfit runs many rfit
  let g := Real.exp (-(C186AJ.kappa γ u v)*t)
  have gp : 0<g := Real.exp_pos _
  have Sp : (0:ℝ)<C.width := by exact_mod_cast C.positiveWidth
  have Rp : (0:ℝ)<r := by exact_mod_cast r0
  have cp := prefix_fraction_pos
  have q : c*prefixFraction*((N:ℝ)*g)/(1536*(C.width:ℝ)*(r:ℝ))≤trialProb γ u v s B*(m:ℝ) := by
    have a : (N:ℝ)≤2*(W j:ℝ) := by exact_mod_cast NW
    have b : prefixFraction*(N:ℝ)/(1536*(C.width:ℝ)*(r:ℝ))≤
        prefixFraction*(W j:ℝ)/(768*(C.width:ℝ)*(r:ℝ)) := by
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      have hh := mul_le_mul_of_nonneg_left a (show 0≤prefixFraction*(768*(C.width:ℝ)*(r:ℝ)) by positivity)
      nlinarith only [hh]
    have R := mul_le_mul_of_nonneg_left (b.trans rate) (mul_nonneg c0 gp.le)
    calc
      _=c*g*(prefixFraction*(N:ℝ)/(1536*(C.width:ℝ)*(r:ℝ))) := by ring
      _≤c*g*((B:ℝ)*(m:ℝ)) := R
      _=(c*(B:ℝ)*g)*(m:ℝ) := by ring
      _≤_ := mul_le_mul_of_nonneg_right sharp (Nat.cast_nonneg _)
  have le := sub_le_sub_left (Real.exp_le_exp.mpr (neg_le_neg q)) (1:ℝ)
  have z : 0≤1-Real.exp (-(c*prefixFraction*((N:ℝ)*g)/(1536*(C.width:ℝ)*(r:ℝ)))) := by
    exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ z le r) ENNReal.toReal_nonneg).trans
  simpa only [neg_mul,measureReal_def] using
    native_observed_retained C win W j P Wfit B0 (m:=m) enough (u:=u) (v:=v) γ0 γ1 energy

end
end C186BC
