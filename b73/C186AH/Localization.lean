/- SPDX-License-Identifier: Apache-2.0 -/
module
public import C186AH.Response
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section
noncomputable section
namespace C186AH
open C186F Finset Filter
open scoped Topology
theorem iid_profile (n : ℕ) (u : ℝ) : profile (uniform n) u=1 := by
  unfold profile transform; rw [←zero_channel (∅ : Cube n),channel_transform]
  have h : b0 0 (1+u) (1-u)=1 := by unfold b0; ring
  have k : b1 0 (1+u) (1-u)=1 := by unfold b1; ring
  simp [h,k]

theorem profile_error {n : ℕ} (Q : Cube n → ℝ) {u : ℝ} (hu : 0≤u) (h1 : u≤1) :
    |profile Q u-1|≤2*wordTV Q (uniform n)*(1+u)^n := by
  conv_lhs => rw [←iid_profile n u]
  unfold profile transform; rw [←sum_sub_distrib]
  have cap (v : Cube n) : (1+u)^(n-v.card)*(1-u)^v.card≤(1+u)^n := by
    calc _ ≤ (1+u)^(n-v.card)*(1+u)^v.card := by
               apply mul_le_mul_of_nonneg_left _ (by positivity); apply pow_le_pow_left₀ (by linarith) (by linarith)
         _ = _ := by rw [←pow_add,Nat.sub_add_cancel (card_le v)]
  calc _ ≤ ∑w, |Q w*((1+u)^(n-w.card)*(1-u)^w.card)-uniform n w*((1+u)^(n-w.card)*(1-u)^w.card)| := abs_sum_le_sum_abs ..
       _ ≤ ∑w, |Q w-uniform n w| *(1+u)^n := by
         apply sum_le_sum; intro w _
         have hn : 0≤(1+u)^(n-w.card)*(1-u)^w.card := mul_nonneg (by positivity) (pow_nonneg (sub_nonneg.mpr h1) _)
         rw [←sub_mul,abs_mul,abs_of_nonneg hn]
         exact mul_le_mul_of_nonneg_left (cap w) (abs_nonneg _)
       _ = _ := by unfold wordTV; rw [←sum_mul]; ring

theorem exponential_edit {W : C186AG.Width} {δ u ρ : ℝ} {Q : Cube W.n → ℝ} (hd : 0<δ)
    (H : W.Primary δ Q) (hu : 0≤u) (h1 : u≤1) (hr : (1+u)/2≤ρ) :
    |profile Q u-1|≤12*(W.n:ℝ)*ρ^W.n := by
  have hc := (W.saturation_iff_cap hd).mp ⟨Q,H⟩
  have hpos := W.weights.2.1
  have cn := (le_div_iff₀ hpos).mp hc
  have d : δ≤6*(W.n:ℝ)/(2:ℝ)^W.n := by
    have hh : W.stock=2*(W.n:ℝ)/(2:ℝ)^W.n := by unfold C186AG.Width.stock flat; rw [Nat.choose_one_right]; ring
    rw [hh] at cn
    have m := mul_le_mul_of_nonneg_left W.rho_lower.le hd.le
    calc δ ≤ 3*(2*(W.n:ℝ)/(2:ℝ)^W.n) := by linarith only [m,cn]
         _ = _ := by ring
  apply (profile_error Q hu h1).trans
  calc _ ≤ 2*(6*(W.n:ℝ)/(2:ℝ)^W.n)*(1+u)^W.n := by
             apply mul_le_mul_of_nonneg_right _ (by positivity); exact mul_le_mul_of_nonneg_left (H.1.2.2.trans d) (by norm_num)
       _ = 12*(W.n:ℝ)*((1+u)/2)^W.n := by rw [div_pow]; ring
       _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hr _) (by positivity)
end C186AH
