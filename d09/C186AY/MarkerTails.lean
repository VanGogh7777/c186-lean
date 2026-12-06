module
public import C186AX.TopCover
public import Mathlib.MeasureTheory.Integral.Pi

@[expose] public section


/-! Sitewise exponential bounds for actual tagged marker stretches.
Each calculation uses the native longitudinal uniform measure, at one
threshold; different thresholds of this cloud are not independent. -/
namespace C186AY
open Set MeasureTheory ProbabilityTheory C186AR C186AS
open scoped Classical ENNReal BigOperators
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

def nativeCount (ρ : UnitRate) (a : ℤ) (n : ℕ) (u : Geometry) : ℕ :=
  (Finset.univ.filter (fun i : Fin n=>marker ρ u (a+(i.val:ℤ))=true)).card

def gapFailure (ρ : UnitRate) (a : ℤ) (n : ℕ) : Set Geometry :=
  {u | ∀ i : Fin n,marker ρ u (a+1+(i.val:ℤ))=false}

def crowdFailure (ρ : UnitRate) (a : ℤ) (n m : ℕ) : Set Geometry :=
  {u | m≤nativeCount ρ a n u}

private theorem native_count_sum (ρ : UnitRate) (a : ℤ) (n : ℕ) (u : Geometry) :
    nativeCount ρ a n u=∑ i : Fin n,if marker ρ u (a+(i.val:ℤ))=true then 1 else 0 :=
  by
    unfold nativeCount
    simpa only [Nat.cast_id] using
      ((Finset.sum_boole (R:=ℕ) (fun i : Fin n=>marker ρ u (a+(i.val:ℤ))=true) Finset.univ).symm)

theorem native_count_meas (ρ : UnitRate) (a : ℤ) (n : ℕ) :
    Measurable (nativeCount ρ a n) := by
  simp_rw [show nativeCount ρ a n=(fun u=>
    ∑ i : Fin n,if marker ρ u (a+(i.val:ℤ))=true then 1 else 0) from funext (native_count_sum ρ a n)]
  apply Finset.measurable_sum
  intro i _
  exact ((measurable_of_finite fun b : Bool=>if b=true then (1:ℕ) else 0)).comp
    ((measurable_pi_apply _).comp (marker_measurable ρ))

theorem gap_failure_meas (ρ : UnitRate) (a : ℤ) (n : ℕ) :
    MeasurableSet (gapFailure ρ a n) := by
  have E : gapFailure ρ a n=⋂ i : Fin n,{u | marker ρ u (a+1+(i.val:ℤ))=false} := by
    ext u
    simp [gapFailure]
  rw [E]
  exact MeasurableSet.iInter fun i=>
    ((measurable_pi_apply _).comp (marker_measurable ρ)) (measurableSet_singleton _)

theorem crowd_failure_meas (ρ : UnitRate) (a : ℤ) (n m : ℕ) :
    MeasurableSet (crowdFailure ρ a n m) :=
  native_count_meas ρ a n measurableSet_Ici

private theorem sites_injective (a : ℤ) (n : ℕ) :
    Function.Injective (fun i : Fin n=>a+(i.val:ℤ)) := by
  intro i j e
  exact Fin.ext (by change a+(i.val:ℤ)=a+(j.val:ℤ) at e;omega)

theorem native_gap_tail (ρ : UnitRate) (a : ℤ) (n : ℕ) :
    uniformLine (gapFailure ρ a n)≤ENNReal.ofReal (Real.exp (-(n:ℝ)*(ρ:ℝ))) := by
  rw [gapFailure,native_finite_noMarker ρ (sites_injective (a+1) n),
    ←ENNReal.ofReal_pow (sub_nonneg.mpr ρ.2.2)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _≤(Real.exp (-(ρ:ℝ)))^n :=
      pow_le_pow_left₀ (sub_nonneg.mpr ρ.2.2) (Real.one_sub_le_exp_neg _) n
    _=_ := by rw [←Real.exp_nat_mul];congr 1;ring

private def siteWeight (ρ : UnitRate) (x : ℝ) : ℝ := if x≤(ρ:ℝ) then 2 else 1

private theorem weight_meas (ρ : UnitRate) : Measurable (siteWeight ρ) :=
  Measurable.ite measurableSet_Iic measurable_const measurable_const

private theorem weight_expectation (ρ : UnitRate) :
    ∫ x,siteWeight ρ x ∂unitUniform=1+(ρ:ℝ) := by
  have e : siteWeight ρ=(fun x : ℝ=> (1:ℝ)+((Iic (ρ:ℝ)).indicator (1:ℝ→ℝ)) x) := by
    funext x
    by_cases h : x≤(ρ:ℝ) <;> norm_num [siteWeight,h,Set.indicator]
  have m : unitUniform.real (Iic (ρ:ℝ))=(ρ:ℝ) := by
    have j : Iic (ρ:ℝ)∩Icc (0:ℝ) 1=Icc 0 (ρ:ℝ) := by
      ext x
      simp only [mem_inter_iff,mem_Iic,mem_Icc]
      constructor
      · exact fun t=>⟨t.2.1,t.1⟩
      · exact fun t=>⟨t.2,t.1,t.2.trans ρ.2.2⟩
    rw [measureReal_def,unitUniform,Measure.restrict_apply measurableSet_Iic,j,Real.volume_Icc,
      sub_zero,ENNReal.toReal_ofReal ρ.2.1]
  rw [e]
  change (∫ x,(1:ℝ)+(Iic (ρ:ℝ)).indicator (1:ℝ→ℝ) x ∂unitUniform)=_
  have it : Integrable ((Iic (ρ:ℝ)).indicator (1:ℝ→ℝ)) unitUniform :=
    (integrable_const (1:ℝ)).indicator measurableSet_Iic
  rw [integral_add (integrable_const (1:ℝ)) it,
    integral_indicator_one measurableSet_Iic,m]
  simp

private theorem weight_prod_count (ρ : UnitRate) (a : ℤ) (n : ℕ) (u : Geometry) :
    (∏ i : Fin n,siteWeight ρ (u (a+(i.val:ℤ))))=(2:ℝ)^nativeCount ρ a n u := by
  unfold nativeCount siteWeight
  rw [Finset.prod_ite]
  simp [marker]

private theorem count_moment_meas (ρ : UnitRate) (a : ℤ) (n : ℕ) :
    Measurable (fun u=>(2:ℝ)^nativeCount ρ a n u) :=
  (measurable_of_countable (fun k : ℕ=>(2:ℝ)^k)).comp (native_count_meas ρ a n)

private theorem count_moment_integrable (ρ : UnitRate) (a : ℤ) (n : ℕ) :
    Integrable (fun u=>(2:ℝ)^nativeCount ρ a n u) uniformLine := by
  have h (u : Geometry) : nativeCount ρ a n u≤n := by
    unfold nativeCount
    exact (Finset.card_filter_le _ _).trans_eq (by simp)
  apply Integrable.of_bound (count_moment_meas ρ a n).aestronglyMeasurable ((2:ℝ)^n)
  exact Filter.Eventually.of_forall fun u=>by
    rw [Real.norm_of_nonneg (by positivity)]
    exact pow_le_pow_right₀ (by norm_num) (h u)

theorem native_count_moment (ρ : UnitRate) (a : ℤ) (n : ℕ) :
    ∫ u,(2:ℝ)^nativeCount ρ a n u ∂uniformLine = (1+(ρ:ℝ))^n := by
  let F (u : Geometry) (i : Fin n) := u (a+(i.val:ℤ))
  have mF : Measurable F := Measurable.of_eval fun _=>measurable_pi_apply _
  let G (v : Fin n→ℝ) := ∏ i,siteWeight ρ (v i)
  have mG : Measurable G :=
    Finset.measurable_prod _ (fun i _=>(weight_meas ρ).comp (measurable_pi_apply i))
  have E : (fun u=>(2:ℝ)^nativeCount ρ a n u)=fun u=>G (F u) :=
    funext fun u=>(weight_prod_count ρ a n u).symm
  rw [E,←integral_map mF.aemeasurable mG.aestronglyMeasurable]
  change (∫ v,G v ∂((iid ℤ unitUniform).map (fun u i=>u (a+(i.val:ℤ)))))=_
  rw [iid_read unitUniform (sites_injective a n)]
  change (∫ v,G v ∂Measure.infinitePi (fun _ : Fin n=>unitUniform))=_
  rw [Measure.infinitePi_eq_pi]
  unfold G
  rw [integral_fintype_prod_eq_pow,weight_expectation,Fintype.card_fin]

/-- Nonasymptotic upper tail of actual starts in a fixed padded interval. -/
theorem native_crowd_tail (ρ : UnitRate) (a : ℤ) (n m : ℕ) :
    uniformLine (crowdFailure ρ a n m)≤
      ENNReal.ofReal (Real.exp ((n:ℝ)*(ρ:ℝ)-(m:ℝ)*Real.log 2)) := by
  let A := crowdFailure ρ a n m
  have ma : MeasurableSet A := crowd_failure_meas ρ a n m
  have H : (2:ℝ)^m*uniformLine.real A≤(1+(ρ:ℝ))^n := by
    have B : ∀ u : Geometry,
        A.indicator (fun _=>(2:ℝ)^m) u≤(2:ℝ)^nativeCount ρ a n u := by
      intro u
      by_cases h : u∈A
      · rw [Set.indicator_of_mem h]
        exact pow_le_pow_right₀ (by norm_num) h
      · rw [Set.indicator_of_notMem h]
        positivity
    have I := integral_mono ((integrable_const ((2:ℝ)^m)).indicator ma)
      (count_moment_integrable ρ a n) B
    have e : A.indicator (fun _ : Geometry=>(2:ℝ)^m)=fun u=>(2:ℝ)^m*(A.indicator (1:Geometry→ℝ) u) := by
      funext u
      by_cases h : u∈A <;> simp [Set.indicator,h]
    rw [e,integral_const_mul,integral_indicator_one ma,native_count_moment] at I
    exact I
  have bound : (1+(ρ:ℝ))^n≤Real.exp ((n:ℝ)*(ρ:ℝ)) := by
    rw [Real.exp_nat_mul]
    apply pow_le_pow_left₀ (add_nonneg zero_le_one ρ.2.1)
    simpa [add_comm] using Real.add_one_le_exp (ρ:ℝ)
  have p : 0<(2:ℝ)^m := by positivity
  have c : uniformLine.real A≤Real.exp ((n:ℝ)*(ρ:ℝ)-(m:ℝ)*Real.log 2) := by
    rw [Real.exp_sub,Real.exp_nat_mul (Real.log 2) m,Real.exp_log (by norm_num : (0:ℝ)<2)]
    exact (le_div_iff₀ p).2 (by simpa [mul_comm] using H.trans bound)
  have hc := ENNReal.ofReal_le_ofReal c
  rw [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] at hc
  exact hc

end
end C186AY
