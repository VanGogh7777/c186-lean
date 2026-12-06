/- SPDX-License-Identifier: Apache-2.0 -/
module
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.IntervalCases
public import C186F.DualClosure

@[expose] public section

namespace C186F
open Finset C186X
theorem saturated_coordinates {d : ℕ → ℝ} (h : annihilates d) (hb : (∑ k ∈ range 13, |d k|) ≤ 2)
    (he : d 0+d 12=4/15) : ∀ k ≤ 12, d k = dir (d 2+d 10) (d 0-d 12) k := by
  have z4 := interior_zero (c:=dual 4) (by norm_num [dual]) (by norm_num [dual]) (saturated_atoms h hb he (k:=4) (by decide))
  have z5 := interior_zero (c:=dual 5) (by norm_num [dual]) (by norm_num [dual]) (saturated_atoms h hb he (k:=5) (by decide))
  have z7 := interior_zero (c:=dual 7) (by norm_num [dual]) (by norm_num [dual]) (saturated_atoms h hb he (k:=7) (by decide))
  have z8 := interior_zero (c:=dual 8) (by norm_num [dual]) (by norm_num [dual]) (saturated_atoms h hb he (k:=8) (by decide))
  have m0 := h 0 (by decide)
  have m1 := h 1 (by decide)
  have m2 := h 2 (by decide)
  have m3 := h 3 (by decide)
  have m4 := h 4 (by decide)
  have m5 := h 5 (by decide)
  norm_num [factorialMoment,sum_range_succ,Nat.choose] at m0 m1 m2 m3 m4 m5
  intro k hk; interval_cases k <;> simp only [dir,rho]
  · linear_combination (1/2:ℝ)*he
  · linear_combination (693/200:ℝ)*m0 + (-493/200:ℝ)*m1 + (321/200:ℝ)*m2 + (-177/200:ℝ)*m3 + (109/300:ℝ)*m4 + (-1/12:ℝ)*m5 + (-7/120:ℝ)*z4 + (-11/150:ℝ)*z5 + (7/75:ℝ)*z7 + (13/120:ℝ)*z8 + (-243/200:ℝ)*he
  · linear_combination (-99/28:ℝ)*m0 + (99/28:ℝ)*m1 + (-85/28:ℝ)*m2 + (57/28:ℝ)*m3 + (-20/21:ℝ)*m4 + (5/21:ℝ)*m5 + (5/12:ℝ)*z4 + (8/21:ℝ)*z5 + (-8/21:ℝ)*z7 + (-5/12:ℝ)*z8
  · linear_combination (33/56:ℝ)*m0 + (-33/56:ℝ)*m1 + (61/56:ℝ)*m2 + (-61/56:ℝ)*m3 + (53/84:ℝ)*m4 + (-5/28:ℝ)*m5 + (-25/24:ℝ)*z4 + (-13/21:ℝ)*z5 + (19/42:ℝ)*z7 + (11/24:ℝ)*z8 + (11/8:ℝ)*he
  · linear_combination (1/1:ℝ)*z4
  · linear_combination (1/1:ℝ)*z5
  · linear_combination (33/25:ℝ)*m0 + (-33/25:ℝ)*m1 + (26/25:ℝ)*m2 + (-12/25:ℝ)*m3 + (8/75:ℝ)*m4 + (-7/15:ℝ)*z4 + (-64/75:ℝ)*z5 + (-64/75:ℝ)*z7 + (-7/15:ℝ)*z8 + (-33/25:ℝ)*he
  · linear_combination (1/1:ℝ)*z7
  · linear_combination (1/1:ℝ)*z8
  · linear_combination (-187/56:ℝ)*m0 + (187/56:ℝ)*m1 + (-159/56:ℝ)*m2 + (103/56:ℝ)*m3 + (-67/84:ℝ)*m4 + (5/28:ℝ)*m5 + (11/24:ℝ)*z4 + (19/42:ℝ)*z5 + (-13/21:ℝ)*z7 + (-25/24:ℝ)*z8 + (11/8:ℝ)*he
  · linear_combination (99/28:ℝ)*m0 + (-99/28:ℝ)*m1 + (85/28:ℝ)*m2 + (-57/28:ℝ)*m3 + (20/21:ℝ)*m4 + (-5/21:ℝ)*m5 + (-5/12:ℝ)*z4 + (-8/21:ℝ)*z5 + (8/21:ℝ)*z7 + (5/12:ℝ)*z8
  · linear_combination (-207/200:ℝ)*m0 + (207/200:ℝ)*m1 + (-179/200:ℝ)*m2 + (123/200:ℝ)*m3 + (-91/300:ℝ)*m4 + (1/12:ℝ)*m5 + (13/120:ℝ)*z4 + (7/75:ℝ)*z5 + (-11/150:ℝ)*z7 + (-7/120:ℝ)*z8 + (-243/200:ℝ)*he
  · linear_combination (1/2:ℝ)*he
theorem signs_force_face {δ t s : ℝ} {d : ℕ → ℝ} (hd : 0 < δ)
    (h : annihilates d) (hb : (∑ k ∈ range 13, |d k|) ≤ 2) (he : d 0+d 12=4/15)
    (hall : ∀ k ≤ 12, d k = dir t s k)
    (hn : ∀ k ≤ 12, 0 ≤ flat 12 k + δ*d k) : Face ((24/4096)/δ) t s := by
  have p0 := positive_contact (c:=dual 0) (by norm_num [dual]) (saturated_atoms h hb he (k:=0) (by decide))
  have p1 := negative_contact (c:=dual 1) (by norm_num [dual]) (saturated_atoms h hb he (k:=1) (by decide))
  have p2 := positive_contact (c:=dual 2) (by norm_num [dual]) (saturated_atoms h hb he (k:=2) (by decide))
  have p3 := positive_contact (c:=dual 3) (by norm_num [dual]) (saturated_atoms h hb he (k:=3) (by decide))
  have p9 := positive_contact (c:=dual 9) (by norm_num [dual]) (saturated_atoms h hb he (k:=9) (by decide))
  have p10 := positive_contact (c:=dual 10) (by norm_num [dual]) (saturated_atoms h hb he (k:=10) (by decide))
  have p11 := negative_contact (c:=dual 11) (by norm_num [dual]) (saturated_atoms h hb he (k:=11) (by decide))
  have p12 := positive_contact (c:=dual 12) (by norm_num [dual]) (saturated_atoms h hb he (k:=12) (by decide))
  have st1 := hn 1 (by decide); have st11 := hn 11 (by decide)
  simp only [hall 0 (by decide),hall 1 (by decide),hall 2 (by decide),hall 3 (by decide),hall 9 (by decide),hall 10 (by decide),hall 11 (by decide),hall 12 (by decide),dir] at p0 p1 p2 p3 p9 p10 p11 p12 st1 st11
  norm_num [flat,Nat.choose] at st1 st11
  unfold Face; rcases le_total 0 s with hs|hs
  · rw [abs_of_nonneg hs]; refine ⟨?_,?_,?_,?_,?_,(le_div_iff₀ hd).mpr ?_⟩ <;> linarith
  · rw [abs_of_nonpos hs]; refine ⟨?_,?_,?_,?_,?_,(le_div_iff₀ hd).mpr ?_⟩ <;> linarith
end C186F
