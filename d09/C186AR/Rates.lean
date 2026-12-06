module
public import C186AR.Stack
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section


/-! The literal 06 dense and sparse scale budgets have a uniform moving-guard tail.
The sparse rate conclusion takes actual contact bounds as input; it is not a
construction of the original sparse root-conditioned fields. -/
namespace C186AR
open Set Finset MeasureTheory Filter
open scoped Classical ENNReal Topology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 3000000

def squareBudget (j : ℕ) : ℝ := 1/((j:ℝ)+1)^2

theorem square_partial (J n : ℕ) (hJ : 0<J) :
    ∑ k ∈ range n,squareBudget (J+k) ≤ 1/(J:ℝ)-1/((J+n:ℕ):ℝ) := by
  have hp : 0<(J:ℝ) := by exact_mod_cast hJ
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hstep : squareBudget (J+n) ≤ 1/((J+n:ℕ):ℝ)-1/((J+n+1:ℕ):ℝ) := by
      push_cast
      unfold squareBudget
      push_cast
      have ha : 0<(J:ℝ)+(n:ℝ) := by positivity
      have hb : 0<(J:ℝ)+(n:ℝ)+1 := by positivity
      calc
        _ = (1/((J:ℝ)+(n:ℝ)+1))*(1/((J:ℝ)+(n:ℝ)+1)) := by rw [←pow_two,div_pow,one_pow]
        _ ≤ (1/((J:ℝ)+(n:ℝ)))*(1/((J:ℝ)+(n:ℝ)+1)) :=
          mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le ha (by linarith)) (by positivity)
        _ = _ := by field_simp; ring
    push_cast at *
    rw [←add_assoc]
    linarith

theorem weighted_square_tail (A : ℝ) (hA : 0≤A) (J : ℕ) (hJ : 0<J) :
    (∑' k,ENNReal.ofReal (A*squareBudget (J+k))) ≤ ENNReal.ofReal (A/(J:ℝ)) := by
  rw [ENNReal.tsum_eq_iSup_nat]
  apply iSup_le
  intro n
  rw [←ENNReal.ofReal_sum_of_nonneg (fun k _=>mul_nonneg hA (by unfold squareBudget;positivity)),
      ←Finset.mul_sum]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ A*(1/(J:ℝ)-1/((J+n:ℕ):ℝ)) := mul_le_mul_of_nonneg_left (square_partial J n hJ) hA
    _ ≤ A*(1/(J:ℝ)) := mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) hA
    _ = _ := by ring

def denseWidth (j : ℕ) : ℕ := 4*2^j
def denseIntensity (bstar ξ : ℝ) (j : ℕ) : ℝ :=
  bstar*squareBudget j*((denseWidth j:ℕ):ℝ)^(-1-ξ)

theorem denseWidth_ge (j : ℕ) : j+1≤denseWidth j := by
  have h : ∀ i : ℕ,i+1≤2^i := by
    intro i
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ]; omega
  unfold denseWidth
  have := h j
  omega

theorem dense_scaled_risk (bstar ξ C : ℝ) (hb : 0≤bstar) (hξ : 0≤ξ) {j M : ℕ}
    (hm : (M:ℝ)≤C*((j:ℝ)+1)) :
    (((denseWidth j+M:ℕ):ℝ))*denseIntensity bstar ξ j ≤
      (1+C)*bstar*squareBudget j := by
  let T : ℝ := (denseWidth j:ℕ)
  have hT : (j:ℝ)+1≤T := by
    have H : (↑(j+1):ℝ)≤↑(denseWidth j) := by exact_mod_cast denseWidth_ge j
    simpa [T] using H
  have h1 : 1≤T := by
    have hj : 0≤(j:ℝ) := by positivity
    linarith
  have hC : 0≤C := by
    by_contra! h
    have d : C*((j:ℝ)+1)<0 := mul_neg_of_neg_of_pos h (by positivity)
    exact (not_lt_of_ge (Nat.cast_nonneg M)) (lt_of_le_of_lt hm d)
  have hM : (M:ℝ)≤C*T := hm.trans (mul_le_mul_of_nonneg_left hT hC)
  have hr : T^(-1-ξ)≤T^(-1:ℝ) := Real.rpow_le_rpow_of_exponent_le h1 (by linarith)
  have hr0 : 0≤T^(-1-ξ) := Real.rpow_nonneg (by linarith) _
  have hf : 0≤bstar*squareBudget j := mul_nonneg hb (by unfold squareBudget;positivity)
  have hT0 : 0<T := by linarith
  rw [Nat.cast_add]
  change (T+(M:ℝ))*(bstar*squareBudget j*T^(-1-ξ))≤_
  calc
    _ ≤ ((1+C)*T)*(bstar*squareBudget j*T^(-1-ξ)) :=
      mul_le_mul_of_nonneg_right (by nlinarith only [hM]) (mul_nonneg hf hr0)
    _ ≤ ((1+C)*T)*(bstar*squareBudget j*T^(-1:ℝ)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr hf) (by positivity)
    _ = _ := by rw [Real.rpow_neg_one];field_simp

def denseTheta {bstar ξ : ℝ} (hb : bstar ∈ Icc (0:ℝ) 1) (hξ : 0≤ξ) (j : ℕ) : UnitRate :=
  ⟨denseIntensity bstar ξ j,by
    have hT : 0≤((denseWidth j:ℕ):ℝ) := Nat.cast_nonneg _
    exact mul_nonneg (mul_nonneg hb.1 (by unfold squareBudget;positivity)) (Real.rpow_nonneg hT _),by
    have h:=dense_scaled_risk bstar ξ 0 hb.1 hξ (j:=j) (M:=0) (by simp)
    have hT : (1:ℝ)≤denseWidth j := by have :=denseWidth_ge j; exact_mod_cast (by omega : 1≤denseWidth j)
    have hh : squareBudget j≤1 := by
      unfold squareBudget
      apply (div_le_iff₀ (by positivity)).2
      nlinarith only [Nat.cast_nonneg (α:=ℝ) j,sq_nonneg (j:ℝ)]
    push_cast at h
    simp only [add_zero,zero_add,one_mul] at h
    have hi : 0≤denseIntensity bstar ξ j :=
      mul_nonneg (mul_nonneg hb.1 (by unfold squareBudget;positivity)) (Real.rpow_nonneg (by positivity) _)
    exact (le_mul_of_one_le_left hi hT).trans (h.trans ((mul_le_of_le_one_right hb.1 hh).trans hb.2))⟩

def denseSchedule {bstar ξ : ℝ} (hb : bstar ∈ Icc (0:ℝ) 1) (hξ : 0≤ξ)
    (Q : (j : ℕ)→Measure (Grain (denseWidth j))) [∀ j, IsProbabilityMeasure (Q j)] :
    ℕ→MarkLayer := fun j=>denseMarked (denseWidth j) (denseTheta hb hξ j) (Q j)

theorem dense_actual_later_contact {bstar ξ C : ℝ} (hb : bstar ∈ Icc (0:ℝ) 1) (hξ : 0≤ξ)
    (hC : 0≤C) (Q : (j : ℕ)→Measure (Grain (denseWidth j))) [∀ j, IsProbabilityMeasure (Q j)]
    {J M : ℕ} (hJ : 0<J) (hm : (M:ℝ)≤C*(J:ℝ)) (a : ℤ) :
    stackLaw (denseSchedule hb hξ Q) (laterContact J a M) ≤ ENNReal.ofReal ((1+C)*bstar/(J:ℝ)) := by
  have hb0 := hb.1
  refine (stack_later_contact_budget _ _ _ _).trans
    ((ENNReal.tsum_le_tsum (fun k=>ENNReal.ofReal_le_ofReal ?_)).trans
      (weighted_square_tail _ (by positivity) J hJ))
  have hJk : (J:ℝ)≤((J+k:ℕ):ℝ)+1 := by push_cast; linarith [Nat.cast_nonneg (α:=ℝ) k]
  simpa only [Nat.cast_add,denseTheta] using dense_scaled_risk bstar ξ C hb.1 hξ (hm.trans (mul_le_mul_of_nonneg_left hJk hC))

theorem dense_actual_window_tail {bstar ξ C : ℝ} (hb : bstar ∈ Icc (0:ℝ) 1) (hξ : 0≤ξ)
    (hC : 0≤C) (Q : (j : ℕ)→Measure (Grain (denseWidth j))) [∀ j, IsProbabilityMeasure (Q j)]
    {J M : ℕ} (hJ : 0<J) (hm : (M:ℝ)≤C*(J:ℝ)) (a : ℤ) :
    stackLaw (denseSchedule hb hξ Q) (boxDifferent J a M) ≤ ENNReal.ofReal ((1+C)*bstar/(J:ℝ)) := by
  exact (measure_mono (boxDifferent_subset J a M)).trans
    (dense_actual_later_contact hb hξ hC Q hJ hm a)

theorem dense_actual_sites_fixed {bstar ξ : ℝ} (hb : bstar ∈ Icc (0:ℝ) 1) (hξ : 0≤ξ)
    (Q : (j : ℕ)→Measure (Grain (denseWidth j))) [∀ j, IsProbabilityMeasure (Q j)] :
    ∀ᵐ w ∂stackLaw (denseSchedule hb hξ Q),∀ x : ℤ, ∃ n : ℕ,∀ m : ℕ,
      n≤m→stagePaint m w x=settled w x := by
  apply stack_sites_eventually_fixed
  rw [tsum_eq_zero_add' ENNReal.summable]
  have hb0:=hb.1
  refine ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,?_⟩
  have U : (∑' k,(denseSchedule hb hξ Q (k+1)).risk 1)≤ENNReal.ofReal (((1+1)*bstar)/(1:ℕ)) := by
    refine (ENNReal.tsum_le_tsum (fun k=>ENNReal.ofReal_le_ofReal ?_)).trans
      (weighted_square_tail ((1+1)*bstar) (by positivity) 1 (by decide))
    rw [add_comm k 1]
    simpa only [Nat.cast_add,denseTheta] using
      dense_scaled_risk bstar ξ 1 hb.1 hξ (j:=1+k) (M:=1) (by push_cast; linarith [Nat.cast_nonneg (α:=ℝ) k])
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top U

def sparseWidth (j : ℕ) : ℕ := 2^⌈Real.logb 2 ((j:ℝ)*Real.log (j+1))⌉₊

theorem sparseWidth_ge {j : ℕ} (hj : 2≤j) : j≤sparseWidth j := by
  have h2 : (2:ℝ)≤j := by exact_mod_cast hj
  have hl : 1≤Real.log ((j:ℝ)+1) := by
    have H : Real.exp 1≤(j:ℝ)+1 := Real.exp_one_lt_d9.le.trans (by linarith)
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) H
  have hpos : 0<(j:ℝ)*Real.log ((j:ℝ)+1) := mul_pos (by linarith) (by linarith)
  suffices (j:ℝ)≤(sparseWidth j:ℝ) by exact_mod_cast this
  unfold sparseWidth
  rw [Nat.cast_pow,Nat.cast_ofNat,←Real.rpow_natCast]
  calc
    (j:ℝ) ≤ (j:ℝ)*Real.log ((j:ℝ)+1) := le_mul_of_one_le_right (by linarith) hl
    _ = (2:ℝ)^Real.logb 2 ((j:ℝ)*Real.log ((j:ℝ)+1)) :=
      (Real.rpow_logb (by norm_num) (by norm_num) hpos).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)

def sparseBudget (b0 : ℝ) (j R : ℕ) : ℝ := b0*squareBudget j/((R:ℝ)+1)^4

theorem sparseBudget_of_literal_cap {δ b0 η : ℝ} {j R : ℕ} (hb : 0≤b0)
    (hη : 0≤η) (hδ : δ≤sparseBudget b0 j R*(1+(sparseWidth j:ℝ))^(-η)) :
    δ≤sparseBudget b0 j R := by
  have hs : (1:ℝ)≤1+(sparseWidth j:ℝ) := le_add_of_nonneg_right (Nat.cast_nonneg _)
  have hr : (1+(sparseWidth j:ℝ))^(-η)≤1 := by
    simpa using Real.rpow_le_rpow_of_exponent_le hs (neg_nonpos.mpr hη)
  have hbb : 0≤sparseBudget b0 j R := by unfold sparseBudget squareBudget;positivity
  exact hδ.trans (mul_le_of_le_one_right hbb hr)

theorem sparse_single_scaled (b0 C δ : ℝ) (_hb : 0≤b0) (hc : 0≤C) (hδ : 0≤δ)
    {J j R M : ℕ} (hJ : 2≤J) (hj : J≤j) (hm : (M:ℝ)≤C*(J:ℝ))
    (hd : δ≤sparseBudget b0 j R) :
    δ*(1+(M:ℝ)/sparseWidth j)≤(1+C)*b0*squareBudget j/((R:ℝ)+1)^4 := by
  have hs : (J:ℝ)≤sparseWidth j := by exact_mod_cast hj.trans (sparseWidth_ge (hJ.trans hj))
  have hp : (0:ℝ)<sparseWidth j := by
    have q : (2:ℝ)≤J := by exact_mod_cast hJ
    linarith
  have hm' : (M:ℝ)/sparseWidth j≤C :=
    (div_le_iff₀ hp).2 (hm.trans (mul_le_mul_of_nonneg_left hs hc))
  calc
    _ ≤ δ*(1+C) := mul_le_mul_of_nonneg_left (by linarith) hδ
    _ ≤ sparseBudget b0 j R*(1+C) := mul_le_mul_of_nonneg_right hd (by positivity)
    _ = _ := by unfold sparseBudget; ring

theorem sparse_depth_sum (D : Finset ℕ) :
    ∑ R ∈ D,1/((R:ℝ)+1)^4≤4 := by
  obtain ⟨n,hn⟩:=Finset.exists_nat_subset_range D
  calc
    _ ≤ ∑ R ∈ range n,1/((R:ℝ)+1)^4 :=
        Finset.sum_le_sum_of_subset_of_nonneg hn (fun R _ _=>by positivity)
    _ ≤ ∑ R ∈ range n,4*squareBudget (1+R) := by
      apply Finset.sum_le_sum
      intro R _
      unfold squareBudget
      push_cast
      have hp : 0<(R:ℝ)+1 := by positivity
      rw [mul_one_div]
      apply (div_le_div_iff₀ (by positivity) (by positivity)).2
      rw [one_mul]
      have hu : 1+(R:ℝ)+1≤2*((R:ℝ)+1) := by linarith [Nat.cast_nonneg (α:=ℝ) R]
      have hz : ((R:ℝ)+1)^2≤((R:ℝ)+1)^4 := by
        have hh : 1≤((R:ℝ)+1)^2 := by nlinarith [Nat.cast_nonneg (α:=ℝ) R,sq_nonneg (R:ℝ)]
        nlinarith [sq_nonneg (((R:ℝ)+1)^2-1)]
      calc
        _ ≤ (2*((R:ℝ)+1))^2 := pow_le_pow_left₀ (by positivity) hu 2
        _ ≤ _ := by nlinarith only [hz]
    _ ≤ _ := by
      rw [←Finset.mul_sum]
      have B :=square_partial 1 n (by decide)
      have B' := B.trans (sub_le_self _ (by positivity))
      norm_num at B'
      calc
        _ ≤ 4*1 := mul_le_mul_of_nonneg_left B' (by norm_num)
        _ = _ := by norm_num

theorem sparse_moving_guard_budget (D : ℕ→Finset ℕ) (δ : ℕ→ℕ→ℝ) (b0 C : ℝ)
    (hb : 0≤b0) (hc : 0≤C) {J M : ℕ} (hJ : 2≤J) (hm : (M:ℝ)≤C*(J:ℝ))
    (hd : ∀ j R, R∈D j→0≤δ j R ∧ δ j R≤sparseBudget b0 j R) :
    (∑' k,∑ R ∈ D (J+k),ENNReal.ofReal (δ (J+k) R*(1+(M:ℝ)/sparseWidth (J+k)))) ≤
      ENNReal.ofReal (4*(1+C)*b0/(J:ℝ)) := by
  refine (ENNReal.tsum_le_tsum (fun k=>?_)).trans
    (weighted_square_tail (4*(1+C)*b0) (by positivity) J (by omega))
  rw [←ENNReal.ofReal_sum_of_nonneg (fun R r=>mul_nonneg (hd _ _ r).1 (by positivity))]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ ∑ R ∈ D (J+k),(1+C)*b0*squareBudget (J+k)/((R:ℝ)+1)^4 := by
      apply Finset.sum_le_sum
      intro R r
      exact sparse_single_scaled b0 C _ hb hc (hd _ _ r).1 hJ (by omega) hm (hd _ _ r).2
    _ = ((1+C)*b0*squareBudget (J+k))*(∑ R ∈ D (J+k),1/((R:ℝ)+1)^4) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro R _
      ring
    _ ≤ (4*(1+C)*b0)*squareBudget (J+k) := by
      have B:=mul_le_mul_of_nonneg_left (sparse_depth_sum (D (J+k)))
        (show 0≤(1+C)*b0*squareBudget (J+k) by unfold squareBudget;positivity)
      convert B using 1 <;> ring

theorem sparse_later_contact {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (D : ℕ→Finset ℕ) (δ : ℕ→ℕ→ℝ) (touch : ℕ→ℕ→Set Ω) (b0 C : ℝ)
    (hb : 0≤b0) (hc : 0≤C) {J M : ℕ} (hJ : 2≤J) (hm : (M:ℝ)≤C*(J:ℝ))
    (hd : ∀ j R, R∈D j→0≤δ j R ∧ δ j R≤sparseBudget b0 j R)
    (h_touch : ∀ j R, R∈D j→μ (touch j R)≤ENNReal.ofReal (δ j R*(1+(M:ℝ)/sparseWidth j))) :
    μ (⋃ k : ℕ,⋃ R∈D (J+k),touch (J+k) R)≤ENNReal.ofReal (4*(1+C)*b0/(J:ℝ)) := by
  refine (measure_iUnion_le _).trans ((ENNReal.tsum_le_tsum (fun k=>?_)).trans
    (sparse_moving_guard_budget D δ b0 C hb hc hJ hm hd))
  exact (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum (fun R hR=>h_touch _ R hR))

theorem inverse_scale_tail_vanishes (A : ℝ) :
    Tendsto (fun J : ℕ=>ENNReal.ofReal (A/(J:ℝ))) atTop (𝓝 0) := by
  have h : Tendsto (fun J : ℕ=>A/(J:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto (0:ℝ)).comp h

end
end C186AR
