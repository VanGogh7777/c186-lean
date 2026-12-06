/- SPDX-License-Identifier: Apache-2.0 -/
module
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
public import C186X.Radial

@[expose] public section

namespace C186X
noncomputable def rho (t : ℝ) := 81/125+(7/25)*t
/-- Coordinates are radial totals and left-minus-right imbalances, normalized by the edit size. -/
theorem even_kernel (m3 m4 m5 m6 m0 : ℝ) :
    (m6=4/15 ∧ m3+m4+m6=1 ∧ m5+m0= -1 ∧ 9*m3+16*m4+25*m5+36*m6=0) ↔
    (m3=11/15-m4 ∧ m5= -rho m4 ∧ m6=4/15 ∧ m0=rho m4-1) := by
  unfold rho; constructor <;> (rintro ⟨a,b,c,d⟩; refine ⟨?_,?_,?_,?_⟩ <;> linarith)
theorem fourth_forced (t : ℝ) :
    81*(11/15-t)+256*t-625*rho t+1296*(4/15)=0 := by unfold rho; ring
theorem odd_kernel (d3 d4 d5 d6 : ℝ) :
    (3*d3+4*d4+5*d5+6*d6=0 ∧ 27*d3+64*d4+125*d5+216*d6=0 ∧
      243*d3+1024*d4+3125*d5+7776*d6=0) ↔
    (d3= -(55/14)*d6 ∧ d4=(99/14)*d6 ∧ d5= -(9/2)*d6) := by
  constructor <;> (rintro ⟨a,b,c⟩; exact ⟨by linarith,by linarith,by linarith⟩)
theorem pair_sign (m d : ℝ) : (0≤(m+d)/2 ∧ 0≤(m-d)/2) ↔ |d|≤m := by
  rw [abs_le]; constructor <;> (rintro ⟨a,b⟩; exact ⟨by linarith,by linarith⟩)
theorem two_stock (p δ m d : ℝ) (hδ : 0≤δ) :
    (0≤p-δ*(m+d)/2 ∧ 0≤p-δ*(m-d)/2) ↔ δ*(m+|d|)≤2*p := by
  rcases le_total 0 d with hd|hd
  · rw [abs_of_nonneg hd]; constructor
    · intro h; linarith [h.1]
    · intro h; constructor <;> nlinarith [mul_nonneg hδ hd]
  · rw [abs_of_nonpos hd]; constructor
    · intro h; linarith [h.2]
    · intro h; constructor <;> nlinarith [mul_nonpos_of_nonneg_of_nonpos hδ hd]
/-- b=2p₁/δ. The full contact-sign and near-end stock constraints in normalized coordinates.
Center stock is checked separately below. -/
def Face (b t s : ℝ) : Prop :=
  0≤t ∧ 55/14*|s|≤11/15-t ∧ 99/14*|s|≤t ∧ 9/2*|s|≤rho t ∧
  |s|≤4/15 ∧ rho t+9/2*|s|≤b
theorem feasible_iff_capacity {b : ℝ} : (∃ t s, Face b t s) ↔ 81/125≤b := by
  constructor
  · rintro ⟨t,s,ht,_,_,_,_,hs⟩; unfold rho at hs; linarith [abs_nonneg s]
  · intro h; refine ⟨0,0,?_⟩; norm_num [Face,rho] at *; exact h
theorem capacity_collapse {t s : ℝ} (h : Face (81/125) t s) : t=0 ∧ s=0 := by
  obtain ⟨ht,_,_,_,_,hs⟩ := h; unfold rho at hs
  have a : |s|=0 := by linarith [abs_nonneg s]
  exact ⟨by linarith,abs_eq_zero.mp a⟩
theorem center_stock {δ t : ℝ} (hd : 0≤δ) (hcap : δ≤125/13824) (ht : 0≤t) :
    δ*(1-rho t) ≤ 924/4096 := by unfold rho; nlinarith [mul_nonneg hd ht]
end C186X
