/- SPDX-License-Identifier: Apache-2.0 -/
module
import Mathlib.Tactic.IntervalCases
public import C186F.Rows
import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace C186F
open Finset
/-- Normalized dual coefficient. At an endpoint the indicator is subtracted
before taking the oscillation, so the bound permits endpoint removals. -/
noncomputable def dual : ℕ → ℝ
  | 0 => (1/1:ℝ)
  | 1 => (-1/1:ℝ)
  | 2 => (1/1:ℝ)
  | 3 => (1/1:ℝ)
  | 4 => (1/6:ℝ)
  | 5 => (-2/3:ℝ)
  | 6 => (-1/1:ℝ)
  | 7 => (-2/3:ℝ)
  | 8 => (1/6:ℝ)
  | 9 => (1/1:ℝ)
  | 10 => (1/1:ℝ)
  | 11 => (-1/1:ℝ)
  | 12 => (1/1:ℝ)
  | _ => 0
def annihilates (d : ℕ → ℝ) : Prop := ∀ r ≤ 5, factorialMoment 12 d r = 0
theorem dual_identity {d : ℕ → ℝ} (h : annihilates d) :
    ∑ k ∈ range 13, dual k*d k = (15/2)*(d 0+d 12) := by
  have h0 := h 0 (by decide)
  have h1 := h 1 (by decide)
  have h2 := h 2 (by decide)
  have h3 := h 3 (by decide)
  have h4 := h 4 (by decide)
  norm_num [factorialMoment,sum_range_succ,Nat.choose,dual] at h0 h1 h2 h3 h4 ⊢
  linear_combination (-13/2:ℝ) * h0 + (11/2:ℝ) * h1 + (-7/2:ℝ) * h2 + (3/2:ℝ) * h3 + (-1/3:ℝ) * h4
theorem dual_grid {k : ℕ} (h : k ≤ 12) : -1 ≤ dual k ∧ dual k ≤ 1 := by
  interval_cases k <;> norm_num [dual]
theorem dual_slack {k : ℕ} (hk : k ≤ 12) (x : ℝ) : 0 ≤ |x|-dual k*x := by
  obtain ⟨a,b⟩ := dual_grid hk; rcases le_total 0 x with hx|hx
  · rw [abs_of_nonneg hx]; nlinarith [mul_nonneg (sub_nonneg.mpr b) hx]
  · rw [abs_of_nonpos hx]; nlinarith [mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ dual k+1) hx]
theorem dual_cap {d : ℕ → ℝ} (h : annihilates d) :
    d 0+d 12 ≤ (2/15)*(∑ k ∈ range 13, |d k|) := by
  have hs : 0 ≤ ∑ k ∈ range 13, (|d k|-dual k*d k) := sum_nonneg (fun k hk => dual_slack (by have := mem_range.mp hk; omega) _)
  rw [sum_sub_distrib,dual_identity h] at hs; linarith
theorem saturated_atoms {d : ℕ → ℝ} (h : annihilates d) (hb : (∑ k ∈ range 13, |d k|) ≤ 2)
    (he : d 0+d 12=4/15) {k : ℕ} (hk : k ≤ 12) : |d k|=dual k*d k := by
  have hs := single_le_sum (f:=fun k => |d k|-dual k*d k)
    (fun j hj => dual_slack (by have := mem_range.mp hj; omega) _) (mem_range.mpr (by omega : k < 13))
  have hn := dual_slack hk (d k)
  rw [sum_sub_distrib,dual_identity h,he] at hs; linarith
theorem negative_contact {x c : ℝ} (hc : c < 1) (h : |x|=c*x) : x ≤ 0 := by
  by_contra! hp; rw [abs_of_pos hp] at h; nlinarith [mul_pos (sub_pos.mpr hc) hp]
theorem positive_contact {x c : ℝ} (hc : -1 < c) (h : |x|=c*x) : 0 ≤ x := by
  by_contra! hp; rw [abs_of_neg hp] at h; nlinarith [mul_neg_of_pos_of_neg (by linarith : 0 < c+1) hp]
theorem interior_zero {x c : ℝ} (hl : -1 < c) (hh : c < 1) (h : |x|=c*x) : x = 0 :=
  le_antisymm (negative_contact hh h) (positive_contact hl h)
end C186F
