/- SPDX-License-Identifier: Apache-2.0 -/
module
public import C186F.Symmetrize
public import C186X.Optimizer
import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace C186F
open Finset C186X
noncomputable def dir (t s : ℝ) : ℕ → ℝ
  | 0 => (4/15+s)/2
  | 1 => (-rho t-9/2*s)/2
  | 2 => (t+99/14*s)/2
  | 3 => (11/15-t-55/14*s)/2
  | 6 => rho t-1
  | 9 => (11/15-t+55/14*s)/2
  | 10 => (t-99/14*s)/2
  | 11 => (-rho t+9/2*s)/2
  | 12 => (4/15-s)/2
  | _ => 0
noncomputable def row (δ t s : ℝ) (k : ℕ) := flat 12 k + δ * dir t s k
theorem dir_factorials (t s : ℝ) {r : ℕ} (hr : r ≤ 5) : factorialMoment 12 (dir t s) r = 0 := by
  interval_cases r <;> norm_num [factorialMoment,sum_range_succ,dir,rho,Nat.choose] <;> ring
theorem row_factorials (δ t s : ℝ) {r : ℕ} (hr : r ≤ 5) :
    factorialMoment 12 (row δ t s) r = factorialMoment 12 (flat 12) r := by
  have h : factorialMoment 12 (row δ t s) r = factorialMoment 12 (flat 12) r +
      δ*factorialMoment 12 (dir t s) r := by
    unfold factorialMoment row; simp_rw [add_mul,mul_assoc,sum_add_distrib,←mul_sum]
  rw [h,dir_factorials _ _ hr,mul_zero,add_zero]
theorem row_mass (δ t s : ℝ) : ∑ k ∈ range 13, row δ t s k = 1 := by
  have H := row_factorials δ t s (r:=0) (by decide)
  norm_num [factorialMoment,flat,sum_range_succ,Nat.choose] at H ⊢; exact H
theorem dir_signs {b t s : ℝ} (h : Face b t s) :
    0 ≤ dir t s 0 ∧ dir t s 1 ≤ 0 ∧ 0 ≤ dir t s 2 ∧ 0 ≤ dir t s 3 ∧ dir t s 6 ≤ 0 ∧
    0 ≤ dir t s 9 ∧ 0 ≤ dir t s 10 ∧ dir t s 11 ≤ 0 ∧ 0 ≤ dir t s 12 := by
  obtain ⟨ht,h3,h4,h5,h6,_⟩ := h
  have hlow := neg_abs_le s; have hhi := le_abs_self s; have hn := abs_nonneg s
  simp only [dir,rho] at *; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith
theorem dir_l1 {b t s : ℝ} (h : Face b t s) : ∑ k ∈ range 13, |dir t s k| = 2 := by
  obtain ⟨a,b',c,d,e,f,g,i,j⟩ := dir_signs h
  simp only [sum_range_succ,sum_range_zero]
  rw [abs_of_nonneg a,abs_of_nonpos b',abs_of_nonneg c,abs_of_nonneg d,abs_of_nonpos e,
      abs_of_nonneg f,abs_of_nonneg g,abs_of_nonpos i,abs_of_nonneg j]
  norm_num [dir,rho]; ring
theorem row_tv {b δ t s : ℝ} (h : Face b t s) (hd : 0 ≤ δ) : countTV 12 (row δ t s) (flat 12) = δ := by
  unfold countTV row; simp_rw [add_sub_cancel_left,abs_mul,abs_of_nonneg hd,←mul_sum]; rw [dir_l1 h]; ring
theorem row_nonnegative {δ t s : ℝ} (hd : 0 < δ) (hc : δ ≤ 125/13824)
    (h : Face ((24/4096)/δ) t s) {k : ℕ} (hk : k ≤ 12) : 0 ≤ row δ t s k := by
  obtain ⟨a,b',c,d,e,f,g,i,j⟩ := dir_signs h
  have hcent := center_stock hd.le hc h.1
  have hstock := (le_div_iff₀ hd).mp h.2.2.2.2.2
  have hleft := mul_le_mul_of_nonneg_left (le_abs_self s) hd.le
  have hright := mul_le_mul_of_nonneg_left (neg_abs_le s) hd.le
  have ok (m : ℕ) (hm : 0 ≤ dir t s m) : 0 ≤ row δ t s m := by
    apply add_nonneg _ (mul_nonneg hd.le hm); unfold flat; positivity
  interval_cases k
  · exact ok _ a
  · norm_num [row,flat,Nat.choose,dir]; nlinarith only [hstock,hleft]
  · exact ok _ c
  · exact ok _ d
  · exact ok _ (by norm_num [dir])
  · exact ok _ (by norm_num [dir])
  · norm_num [row,flat,Nat.choose,dir]; linarith only [hcent]
  · exact ok _ (by norm_num [dir])
  · exact ok _ (by norm_num [dir])
  · exact ok _ f
  · exact ok _ g
  · norm_num [row,flat,Nat.choose,dir]; nlinarith only [hstock,hright]
  · exact ok _ j
theorem row_feasible {δ t s : ℝ} (hd : 0 < δ) (hc : δ ≤ 125/13824) (h : Face ((24/4096)/δ) t s) :
    reduced 12 5 δ (row δ t s) :=
  ⟨⟨fun _ => row_nonnegative hd hc h, row_mass _ _ _⟩,fun _ => row_factorials _ _ _, (row_tv h hd.le).le⟩
end C186F
