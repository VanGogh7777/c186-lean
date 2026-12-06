module
public import C186AX.BottomRuns
public import Mathlib.Probability.Moments.Variance

@[expose] public section


/-! An absolute density of true complete bottom prefixes in every
fixed window, on the original shared longitudinal cloud. Chebyshev
gives an explicit vanishing failure rate; no independence between
the bottom supply and higher marker levels is claimed. -/
namespace C186AX
open Set MeasureTheory ProbabilityTheory Finset C186AR C186AS C186AW
open scoped Classical ENNReal BigOperators
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

def prefixFraction : ℝ := (1-Real.exp (-1))*Real.exp (-2)

theorem prefix_fraction_pos : 0<prefixFraction := by
  unfold prefixFraction
  apply mul_pos _ (Real.exp_pos _)
  exact sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))

theorem reciprocal_empty_bounds {S : ℕ} (hS : 1<S) :
    Real.exp (-2)≤(1-1/(S:ℝ))^S ∧ (1-1/(S:ℝ))^S≤Real.exp (-1) := by
  have s : (2:ℝ)≤(S:ℝ) := by exact_mod_cast hS
  have spos : (0:ℝ)<S := by linarith
  let x : ℝ := 1-1/(S:ℝ)
  have xh : (1/2:ℝ)≤x := by
    have B : 1/(S:ℝ)≤1/2 := one_div_le_one_div_of_le (by norm_num) s
    dsimp [x]
    linarith
  have xp : 0<x := by linarith
  have xi : x⁻¹≤2 := by
    rw [inv_le_iff_one_le_mul₀ xp]
    linarith
  have eq : (1-x⁻¹)*(S:ℝ)= -x⁻¹ := by
    have e : (1-x⁻¹)=-(1/(S:ℝ))*x⁻¹ := by
      have xx : x-1 = -(1/(S:ℝ)) := by dsimp [x];ring
      calc
        1-x⁻¹ = (x-1)*x⁻¹ := by field_simp
        _ = _ := by rw [xx]
    rw [e]
    field_simp [spos.ne']
  have low : (-2:ℝ)≤(S:ℝ)*Real.log x := by
    have H := mul_le_mul_of_nonneg_right (Real.one_sub_inv_le_log_of_pos xp) spos.le
    rw [eq] at H
    linarith
  constructor
  · change Real.exp (-2)≤x^S
    rw [←Real.exp_log (pow_pos xp _),Real.log_pow]
    exact Real.exp_le_exp.mpr low
  · apply Real.one_sub_div_pow_le_exp_neg
    linarith

theorem bottom_run_rate_floor (C : Config R) (hS : 1<C.width) :
    prefixFraction≤(runRate C.width (C.rates 0):ℝ) := by
  obtain ⟨lo,hi⟩ := reciprocal_empty_bounds hS
  change _≤(1-(1-(C.rates 0:ℝ))^C.width)*(1-(C.rates 0:ℝ))^C.width
  rw [C.bottom]
  unfold prefixFraction
  exact mul_le_mul (sub_le_sub_left hi _) lo (Real.exp_nonneg _)
    (sub_nonneg.mpr (hi.trans (Real.exp_le_one_iff.mpr (by norm_num))))

private def headValue (b : Bool) : ℝ := if b then 1 else 0

private theorem head_meas : Measurable headValue := measurable_of_finite _

private theorem head_bounds (θ : UnitRate) : ∀ᵐ b ∂startCoin θ,headValue b∈Icc (0:ℝ) 1 :=
  Filter.Eventually.of_forall fun b=>by cases b <;> norm_num [headValue]

private theorem head_lp (θ : UnitRate) : MemLp headValue 2 (startCoin θ) :=
  memLp_of_bounded (head_bounds θ) head_meas.aestronglyMeasurable 2

private theorem head_mean (θ : UnitRate) : ∫ b,headValue b ∂startCoin θ=(θ:ℝ) := by
  have e : headValue=Set.indicator ({true}:Set Bool) (1 : Bool → ℝ) := by
    funext b
    cases b <;> simp [headValue]
  rw [e,integral_indicator_one (measurableSet_singleton _),startCoin_true]

private def sampleCount {n : ℕ} (v : Fin n→Bool) : ℝ := ∑ i,headValue (v i)

private theorem sample_count_meas {n : ℕ} : Measurable (sampleCount (n:=n)) :=
  Finset.measurable_sum _ fun i _=>head_meas.comp (measurable_pi_apply i)

private theorem count_mean (θ : UnitRate) (n : ℕ) :
    ∫ v,sampleCount v ∂(Measure.pi (fun _ : Fin n=>startCoin θ))=(n:ℝ)*(θ:ℝ) := by
  let μ := Measure.pi (fun _ : Fin n=>startCoin θ)
  unfold sampleCount
  rw [integral_finsetSum]
  · have re (i : Fin n) : ∫ v,headValue (v i) ∂μ=(θ:ℝ) := by
      rw [←head_mean θ]
      have mp := measurePreserving_eval (fun _ : Fin n=>startCoin θ) i
      rw [←mp.map_eq,integral_map mp.measurable.aemeasurable head_meas.aestronglyMeasurable]
    change (∑ i : Fin n,(∫ v,headValue (v i) ∂μ))=_
    simp only [re,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  · intro i _
    exact ((head_lp θ).comp_measurePreserving (measurePreserving_eval _ i)).integrable (by norm_num)

private theorem count_variance (θ : UnitRate) (n : ℕ) :
    variance (sampleCount (n:=n)) (Measure.pi (fun _ : Fin n=>startCoin θ))≤(n:ℝ)/4 := by
  let μ := Measure.pi (fun _ : Fin n=>startCoin θ)
  have E : (sampleCount (n:=n))=(∑ i : Fin n,fun v : Fin n→Bool=>headValue (v i)) := by
    funext v
    simp only [sampleCount,Finset.sum_apply]
  rw [E,variance_sum_pi (fun _=>head_lp θ)]
  have b := variance_le_sq_of_bounded (head_bounds θ) head_meas.aemeasurable
  have b : variance headValue (startCoin θ)≤1/4 := by norm_num at b ⊢; exact b
  calc
    _≤∑ _i : Fin n,(1/4:ℝ) := Finset.sum_le_sum fun _ _=>b
    _=_ := by simp [div_eq_mul_inv]

private theorem good_sample_tail (θ : UnitRate) {n : ℕ} (hn : 0<n)
    (rate : prefixFraction≤(θ:ℝ)) :
    Measure.pi (fun _ : Fin n=>startCoin θ) {v | sampleCount v<prefixFraction*(n:ℝ)/2} ≤
      ENNReal.ofReal (1/(prefixFraction^2*(n:ℝ))) := by
  let μ := Measure.pi (fun _ : Fin n=>startCoin θ)
  have m : MemLp (sampleCount (n:=n)) 2 μ := by
    unfold sampleCount
    exact memLp_finsetSum Finset.univ (fun i _=> (head_lp θ).comp_measurePreserving (measurePreserving_eval _ i))
  let d := prefixFraction*(n:ℝ)/2
  have npos : (0:ℝ)<n := by exact_mod_cast hn
  have dpos : 0<d := div_pos (mul_pos prefix_fraction_pos npos) (by norm_num)
  have inc : {v : Fin n→Bool | sampleCount v<d}⊆{v : Fin n→Bool | d≤|sampleCount v-(∫ w,sampleCount w ∂μ)|} := by
    intro v vgood
    rw [Set.mem_ofPred_eq,count_mean]
    have h := mul_le_mul_of_nonneg_left rate npos.le
    rw [mul_comm (n:ℝ) prefixFraction] at h
    have H : sampleCount v<d := vgood
    unfold d at H dpos ⊢
    rw [abs_of_nonpos (by linarith)]
    linarith
  change μ {v | sampleCount v<d}≤_
  refine (measure_mono inc).trans ((meas_ge_le_variance_div_sq m dpos).trans ?_)
  apply ENNReal.ofReal_le_ofReal
  calc
    _≤((n:ℝ)/4)/d^2 := div_le_div_of_nonneg_right (count_variance θ n) (sq_nonneg d)
    _=_ := by
      dsimp [d]
      field_simp [prefix_fraction_pos.ne',npos.ne']
      norm_num

/-- A window of N sites uses floor(N/(3S)) true disjoint runs. -/
def windowRuns (C : Config R) (a : ℤ) (N : ℕ) (u : Geometry) :
    Finset (Fin (N/(3*C.width))) :=
  bottomRuns C a (N/(3*C.width)) u

def windowFailure (C : Config R) (a : ℤ) (N : ℕ) : Set Geometry :=
  {u | ((windowRuns C a N u).card:ℝ)<prefixFraction*((N/(3*C.width):ℕ):ℝ)/2}

private theorem bottom_count_read (C : Config R) (a : ℤ) (n : ℕ) (u : Geometry) :
    sampleCount (fun i : Fin n=>bottomRun C a i.val u)=((bottomRuns C a n u).card:ℝ) := by
  unfold sampleCount bottomRuns headValue
  exact Finset.sum_boole _ _

theorem window_failure_meas (C : Config R) (a : ℤ) (N : ℕ) :
    MeasurableSet (windowFailure C a N) := by
  let n := N/(3*C.width)
  have mf : Measurable (fun u (i : Fin n)=>bottomRun C a i.val u) :=
    Measurable.of_eval fun i=>bottom_run_measurable C a i.val
  have e : windowFailure C a N =
      (fun u (i : Fin n)=>bottomRun C a i.val u) ⁻¹' {v | sampleCount v<prefixFraction*(n:ℝ)/2} := by
    ext u
    simp only [windowFailure,windowRuns,Set.mem_preimage,Set.mem_ofPred_eq,bottom_count_read,n]
  rw [e]
  exact mf (sample_count_meas measurableSet_Iio)

/-- Quantitative typical supply on the true cloud, uniform in depth
and window location. The failure is O(1/floor(N/(3S))). -/
theorem window_failure_bound (C : Config R) (hS : 1<C.width) (a : ℤ) (N : ℕ)
    (hn : 0<N/(3*C.width)) :
    uniformLine (windowFailure C a N) ≤
      ENNReal.ofReal (1/(prefixFraction^2*((N/(3*C.width):ℕ):ℝ))) := by
  let n := N/(3*C.width)
  let E : Set (Fin n→Bool) := {v | sampleCount v<prefixFraction*(n:ℝ)/2}
  let F (u : Geometry) (i : Fin n) := bottomRun C a i.val u
  have mF : Measurable F := Measurable.of_eval fun i=>bottom_run_measurable C a i.val
  have mE : MeasurableSet E := sample_count_meas measurableSet_Iio
  have h : windowFailure C a N=F ⁻¹' E := by
    ext u
    simp only [windowFailure,windowRuns,Set.mem_preimage,Set.mem_ofPred_eq,F,E,bottom_count_read,n]
  rw [h,←Measure.map_apply mF mE,bottom_run_product C a n]
  exact good_sample_tail _ hn (bottom_run_rate_floor C hS)

/-- Outside the small failure event, the same native window really
contains the specified number of disjoint complete physical prefixes. -/
theorem window_has_prefix_supply (C : Config R) (a : ℤ) (N : ℕ) (u : Geometry)
    (good : u∉windowFailure C a N) :
    let n := N/(3*C.width)
    ∃ m : ℕ, prefixFraction*(n:ℝ)/2≤(m:ℝ) ∧
      ∃ s : Fin m→ℤ,Function.Injective s ∧
        (∀ i,CompletePrefix C u (s i) ∧ a≤s i ∧ s i+(C.width:ℤ)≤a+(N:ℤ)) ∧
        (∀ i j,i≠j→Disjoint (Set.Ico (s i) (s i+(C.width:ℤ))) (Set.Ico (s j) (s j+(C.width:ℤ)))) := by
  let n := N/(3*C.width)
  let K := windowRuns C a N u
  obtain ⟨s,hi,hs,hd⟩ := bottom_run_prefixes C a n N (Nat.div_mul_le_self _ _) u
  let e := (Finset.equivFin K).symm
  refine ⟨K.card,le_of_not_gt good,s ∘ e,hi.comp e.injective,fun i=>hs (e i),?_⟩
  intro i j ne
  exact hd (e i) (e j) (fun eq=>ne (e.injective eq))

end
end C186AX
