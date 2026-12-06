/- SPDX-License-Identifier: Apache-2.0 -/
module
import Mathlib.Tactic.Positivity.Basic
import Mathlib.Tactic.Ring
public import C186F.Symmetrize
public import Mathlib.Tactic.LinearCombination

@[expose] public section
namespace C186AG
open Finset C186F
noncomputable def avg (n : ℕ) (d f : ℕ → ℝ) := ∑ i ∈ range (n+1), d i*f i
noncomputable def mix (n : ℕ) (d : ℕ → ℝ) (a : ℝ) (l b : ℕ) :=
  avg n d fun i => ((i:ℝ)-a)^l*(i.choose b:ℝ)
theorem choose_shift (i b : ℕ) :
    (i.choose (b+1):ℝ)*((b:ℝ)+1)=(i.choose b:ℝ)*((i:ℝ)-b) := by
  by_cases h : b≤i
  · have e := congrArg (fun x : ℕ => (x:ℝ)) (Nat.choose_succ_right_eq i b)
    simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_sub h] using e
  · rw [Nat.choose_eq_zero_of_lt (show i<b+1 by omega),Nat.choose_eq_zero_of_lt (show i<b by omega)]
    simp
theorem mix_rec (n : ℕ) (d : ℕ → ℝ) (a : ℝ) (l b : ℕ) :
    mix n d a (l+1) b = ((b:ℝ)+1)*mix n d a l (b+1) + ((b:ℝ)-a)*mix n d a l b := by
  unfold mix avg; simp_rw [mul_sum,←sum_add_distrib]; apply sum_congr rfl; intro i _
  rw [pow_succ]
  linear_combination -(d i*((i:ℝ)-a)^l)*choose_shift i b
theorem factorial_iff_centered (n : ℕ) (d : ℕ → ℝ) (a : ℝ) (L : ℕ) :
    (∀ b ≤ L, factorialMoment n d b=0) ↔
    ∀ l ≤ L, avg n d (fun i => ((i:ℝ)-a)^l)=0 := by
  constructor
  · intro h
    have aux (l b : ℕ) (hb : l+b≤L) : mix n d a l b=0 := by
      induction l generalizing b with
      | zero => simpa [mix,avg,factorialMoment] using h b (by omega)
      | succ l ih => rw [mix_rec,ih (b+1) (by omega),ih b (by omega)]; ring
    intro l hl; simpa [mix] using aux l 0 (by omega)
  · intro h
    have aux (b l : ℕ) (hb : l+b≤L) : mix n d a l b=0 := by
      induction b generalizing l with
      | zero => simpa [mix] using h l (by omega)
      | succ b ih =>
        have e := mix_rec n d a l b
        rw [ih (l+1) (by omega),ih l (by omega),mul_zero,add_zero] at e
        exact (mul_eq_zero.mp e.symm).resolve_left (by positivity)
    intro b hb; simpa [mix,avg,factorialMoment] using aux b 0 (by omega)
theorem centered_edit {n : ℕ} {δ : ℝ} {p : ℕ → ℝ} (h : reduced n 5 δ p) (a : ℝ) :
    ∀ l ≤ 5, avg n (fun i => p i-flat n i) (fun i => ((i:ℝ)-a)^l)=0 := by
  apply (factorial_iff_centered ..).mp; intro b hb; have hh := h.2.1 b hb
  simpa [factorialMoment,sub_mul,sum_sub_distrib] using sub_eq_zero.mpr hh
end C186AG
