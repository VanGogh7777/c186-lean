/- SPDX-License-Identifier: Apache-2.0 -/
module
public import C186L.Thermal

@[expose] public section


noncomputable section
namespace C186L
open C186B C186F Filter
open scoped Topology

/-- Absorb the one logarithmic-scale factor in the trial density by an
arbitrarily small positive exponential loss, using exp(x) >= (1+x/2)^2. -/
theorem absorb_linear {c d : ℝ} (hc : 0<c) (hd : 0<d) :
    ∀ᶠ T : ℝ in atTop, T≤c*Real.exp (d*T) := by
  refine eventually_atTop.mpr ⟨max 1 (4/(c*d^2)),?_⟩
  intro T hT
  have h1 := (le_max_left ..).trans hT
  have h2 := (div_le_iff₀ (mul_pos hc (sq_pos_of_pos hd))).mp ((le_max_right ..).trans hT)
  let x := d*T/2
  have hx : 0≤x := by dsimp [x]; positivity
  have h := Real.add_one_le_exp x
  have hs := mul_self_le_mul_self hx (by linarith : x≤Real.exp x)
  have e : Real.exp x*Real.exp x=Real.exp (d*T) := by rw [←Real.exp_add]; congr 1; dsimp [x]; ring
  rw [e] at hs; dsimp [x] at hs
  nlinarith only [mul_le_mul_of_nonneg_left hs hc.le,mul_le_mul_of_nonneg_right h2 (show 0≤T by linarith)]

def density (Q : Cube 12→ℝ) (r a b : ℝ) (N : ℕ) (t : ℝ) :=
  expCount Q r a b N t/N

/-- Unconditional ordered box/energy power sandwich. For each sufficiently large
T the inner inequality holds for *all* sufficiently large N. No box limit,
random ergodic limit, or identification of subsequences is assumed. -/
theorem ordered_power_sandwich {Q : Cube 12→ℝ} {δ r a b : ℝ}
    (hd : 0<δ) (hQ : primaryLaw δ Q) (ha : 0<a) (hab : a<b)
    (h0 : 0≤r) (h1 : r≤1) (sub : cycleRoot Q r a b≤1) {ε : ℝ} (he : 0<ε) :
    let z := cycleRoot Q r a b
    ∀ᶠ T : ℝ in atTop, ∀ᶠ N : ℕ in atTop,
      Real.exp (-(z+ε)*T) ≤ density Q r a b N (Real.exp (-T)) ∧
      density Q r a b N (Real.exp (-T)) ≤ Real.exp (-(z-ε)*T) := by
  let z := cycleRoot Q r a b
  have hz : 0<z := (cycleRoot_is hd hQ ha hab h0 h1).1
  let η := ε/(6*z)
  have hη : 0<η := div_pos he (mul_pos (by norm_num) hz)
  have idη : η*(6*z)=ε := div_mul_cancel₀ _ (by positivity)
  obtain ⟨c,L,hc,hL⟩ := expected_lower_tail hd hQ ha hab h0 h1 hη
  let u := min (ε/2) (z/2)
  let p := z-u
  have u1 : 0<u := lt_min (by positivity) (by positivity)
  have u2 : u≤ε/2 := min_le_left ..; have u3 : u≤z/2 := min_le_right ..
  have hp : 0<p := by dsimp [p]; linarith
  have pz : p<z := by dsimp [p]; linarith
  obtain ⟨C,hC,hU⟩ := true_count_bound hd hQ ha hab h0 h1 hp (pz.le.trans sub) pz
  change ∀ᶠ T : ℝ in atTop, ∀ᶠ N : ℕ in atTop, _ ∧ _
  filter_upwards [eventually_ge_atTop L,eventually_gt_atTop (0:ℝ),
    eventually_ge_atTop (C/(ε/2)),absorb_linear hc (show 0<ε/2 by positivity)] with T hTL ht hTC hE
  obtain ⟨n,hn⟩ := hL T hTL
  filter_upwards [eventually_ge_atTop n,eventually_gt_atTop (0:ℕ)] with N hN npos
  constructor
  · apply le_trans _ (hn N hN)
    change Real.exp (-(z+ε)*T) ≤ c/T * Real.exp (-((1+3*η)*T)*z)
    rw [←div_le_iff₀ (Real.exp_pos _),←Real.exp_sub,le_div_iff₀ ht]
    have id : -(z+ε)*T - -((1+3*η)*T)*z= -((ε/2)*T) := by nlinarith only [congrArg (·*T) idη]
    rw [id,Real.exp_neg,inv_mul_eq_div,div_le_iff₀ (Real.exp_pos _)]
    exact hE
  · apply (hU N npos _ (Real.exp_pos _)).trans
    rw [←Real.exp_mul]
    have id : -(z-ε)*T=(-T*p)+((ε-u)*T) := by dsimp [p]; ring
    rw [id,Real.exp_add,mul_comm C]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    have hconst := (div_le_iff₀ (by positivity : 0<ε/2)).mp hTC
    have e := Real.add_one_le_exp ((ε-u)*T)
    nlinarith only [hconst,e,mul_le_mul_of_nonneg_right u2 ht.le]

/-- If the pointwise expected thermodynamic IDOS exists at all sufficiently
small energies, its logarithmic slope is the actual cycle root. This extra
hypothesis is only existence/identification of the fixed-energy box limit,
not its positivity, any low-energy estimate, or the claimed exponent. -/
theorem exponent_of_box_limit {Q : Cube 12→ℝ} {δ r a b : ℝ}
    (hd : 0<δ) (hQ : primaryLaw δ Q) (ha : 0<a) (hab : a<b)
    (h0 : 0≤r) (h1 : r≤1) (sub : cycleRoot Q r a b≤1)
    (F : ℝ→ℝ) (lim : ∀ᶠ T : ℝ in atTop,
      Tendsto (fun N : ℕ => density Q r a b N (Real.exp (-T))) atTop (𝓝 (F (Real.exp (-T))))) :
    Tendsto (fun T : ℝ => -Real.log (F (Real.exp (-T)))/T) atTop (𝓝 (cycleRoot Q r a b)) := by
  let z := cycleRoot Q r a b
  apply Metric.tendsto_nhds.mpr; intro ε hε
  have e : 0<ε/2 := by positivity
  filter_upwards [ordered_power_sandwich hd hQ ha hab h0 h1 sub e,lim,eventually_gt_atTop (0:ℝ)] with T H hF hT
  have hL := ge_of_tendsto hF (H.mono (fun N h => h.1))
  have hU := le_of_tendsto hF (H.mono (fun N h => h.2))
  have pos := (Real.exp_pos _).trans_le hL
  have a1 := Real.log_le_log (Real.exp_pos _) hL
  have a2 := Real.log_le_log pos hU
  rw [Real.log_exp] at a1 a2
  change dist (-Real.log (F (Real.exp (-T)))/T) z<ε
  rw [Real.dist_eq,abs_lt]
  constructor
  · apply lt_sub_iff_add_lt.mpr
    apply (lt_div_iff₀ hT).mpr
    change _≤ -(z-ε/2)*T at a2
    nlinarith only [a2,mul_pos e hT]
  · apply sub_lt_iff_lt_add.mpr
    apply (div_lt_iff₀ hT).mpr
    change -(z+ε/2)*T≤_ at a1
    nlinarith only [a1,mul_pos e hT]

end C186L
