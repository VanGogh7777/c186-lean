/- SPDX-License-Identifier: Apache-2.0 -/
module
import Mathlib.Tactic.Ring
public import C186X.Dual
import Mathlib.Tactic.FieldSimp
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

namespace C186F
open Finset
/-- Identify a binary word with the subset of sites carrying a one. -/
abbrev Cube (n : ℕ) := Finset (Fin n)
def layer (n k : ℕ) : Finset (Cube n) := (univ : Finset (Fin n)).powersetCard k
@[simp] theorem in_layer {n k : ℕ} (w : Cube n) : w ∈ layer n k ↔ w.card = k := by simp [layer]
@[simp] theorem layer_card (n k : ℕ) : (layer n k).card = n.choose k := by
  simp [layer,card_powersetCard]
def push {n : ℕ} (q : Cube n → ℝ) (k : ℕ) : ℝ := ∑ w ∈ layer n k, q w
noncomputable def lift {n : ℕ} (p : ℕ → ℝ) (w : Cube n) : ℝ := p w.card / n.choose w.card
theorem card_le {n : ℕ} (w : Cube n) : w.card ≤ n := by simpa using w.card_le_univ
theorem cube_sum {n : ℕ} (q : Cube n → ℝ) : ∑ w, q w = ∑ k ∈ range (n+1), push q k := by
  classical
  symm
  have eqf (k : ℕ) : layer n k = univ.filter (fun w : Cube n => w.card = k) := by ext; simp
  simp_rw [push,eqf]
  apply sum_fiberwise_of_maps_to
  intro w _; exact mem_range.mpr (Nat.lt_succ_of_le (card_le w))
theorem push_lift {n k : ℕ} (p : ℕ → ℝ) (h : k ≤ n) : push (lift (n:=n) p) k = p k := by
  unfold push
  calc (∑ w ∈ layer n k, lift p w) = ∑ _w ∈ layer n k, p k / n.choose k := by
         apply sum_congr rfl; intro w hw; simp [lift,(in_layer w).mp hw]
       _ = p k := by
         rw [sum_const,layer_card,nsmul_eq_mul]; have hn : (n.choose k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos h).ne'
         field_simp
theorem lift_nonneg {n : ℕ} {p : ℕ → ℝ} (hp : ∀ k ≤ n, 0 ≤ p k) (w : Cube n) :
    0 ≤ lift p w := div_nonneg (hp _ (card_le w)) (Nat.cast_nonneg _)
theorem lift_mass {n : ℕ} (p : ℕ → ℝ) : ∑ w : Cube n, lift p w = ∑ k ∈ range (n+1), p k := by
  rw [cube_sum]; apply sum_congr rfl; intro k hk
  exact push_lift p (by simpa using Nat.le_of_lt_succ (mem_range.mp hk))
theorem lift_payoff {n : ℕ} (p g : ℕ → ℝ) :
    ∑ w : Cube n, lift p w * g w.card = ∑ k ∈ range (n+1), p k*g k := by
  convert lift_mass (n:=n) (fun k => p k*g k) using 1
  apply sum_congr rfl; intro w _; unfold lift; ring
theorem lift_tv {n : ℕ} (p q : ℕ → ℝ) :
    (∑ w : Cube n, |lift p w - lift q w|)/2 = (∑ k ∈ range (n+1), |p k-q k|)/2 := by
  congr 1
  convert lift_mass (n:=n) (fun k => |p k-q k|) using 1
  apply sum_congr rfl; intro w _; unfold lift; simp [← sub_div, abs_div]
theorem push_payoff {n : ℕ} (p : Cube n → ℝ) (g : ℕ → ℝ) :
    ∑ w, p w * g w.card = ∑ k ∈ range (n+1), push p k*g k := by
  rw [cube_sum]; apply sum_congr rfl; intro k _
  unfold push; rw [sum_mul]; apply sum_congr rfl; intro w hw; simp [(in_layer w).mp hw]
theorem push_tv_le {n : ℕ} (p q : Cube n → ℝ) :
    (∑ k ∈ range (n+1), |push p k-push q k|)/2 ≤ (∑ w, |p w-q w|)/2 := by
  rw [cube_sum]; apply div_le_div_of_nonneg_right _ (by norm_num)
  apply sum_le_sum; intro k _; unfold push; rw [← sum_sub_distrib]
  exact abs_sum_le_sum_abs _ _
end C186F
