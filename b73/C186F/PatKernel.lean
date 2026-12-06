/- SPDX-License-Identifier: Apache-2.0 -/
module
import Mathlib.Tactic.Ring
public import C186F.Fibers

@[expose] public section

namespace C186F
open Finset
/-- P ⊆ w ⊆ A fixes the positive sites P and the zero sites outside A. -/
def event {n : ℕ} (P A w : Cube n) : ℝ := if P ⊆ w ∧ w ⊆ A then 1 else 0
noncomputable def prob {n : ℕ} (q : Cube n → ℝ) (P A : Cube n) :=
  ∑ w, q w * event P A w
def hits {n : ℕ} (P A : Cube n) (k : ℕ) :=
  (layer n k).filter (fun w => P ⊆ w ∧ w ⊆ A)
theorem hits_shape {n : ℕ} (P A : Cube n) (k : ℕ) :
    hits P A k = (A.powersetCard k).filter (fun w => P ⊆ w) := by
  ext w; simp [hits,and_comm,and_left_comm]
theorem hits_size {n : ℕ} {P A : Cube n} (h : P ⊆ A) (k : ℕ) :
    (hits P A k).card = if P.card ≤ k then (A.card-P.card).choose (k-P.card) else 0 := by
  split_ifs with hk
  · rw [hits_shape,card_filter_powersetCard_subset _ _ _ h hk]
  · apply card_eq_zero.mpr; apply eq_empty_iff_forall_notMem.mpr
    intro w hw; obtain ⟨h1,h2,_⟩ := mem_filter.mp hw
    exact hk ((card_le_card h2).trans_eq ((in_layer w).mp h1))
noncomputable def kernel (n m a k : ℕ) : ℝ :=
  if a ≤ k then ((n-m).choose (k-a):ℝ) / n.choose k else 0
theorem cylinder {n : ℕ} (p : ℕ → ℝ) {P A : Cube n} (h : P ⊆ A) :
    prob (lift p) P A = ∑ k ∈ range (n+1), p k * kernel n (n-A.card+P.card) P.card k := by
  unfold prob; rw [cube_sum]; apply sum_congr rfl; intro k _
  have ha := card_le A; have hpa := card_le_card h
  have hN : n-(n-A.card+P.card) = A.card-P.card := by omega
  unfold push
  calc (∑ w ∈ layer n k, lift p w * event P A w) =
      ∑ w ∈ layer n k, if P ⊆ w ∧ w ⊆ A then p k / n.choose k else 0 := by
        apply sum_congr rfl; intro w hw; simp [event,lift,(in_layer w).mp hw,mul_ite]
    _ = ((hits P A k).card:ℝ)*(p k/n.choose k) := by
        rw [←sum_filter]; simp [hits,nsmul_eq_mul]
    _ = _ := by rw [hits_size h]; unfold kernel; rw [hN]; split_ifs <;> push_cast <;> ring
theorem allOn_kernel {n k r : ℕ} (hk : k ≤ n) (hr : r ≤ n) :
    kernel n r r k = (k.choose r:ℝ)/n.choose r := by
  unfold kernel; split_ifs with h
  · have h1 : (n.choose k:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hk).ne'
    have h2 : (n.choose r:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hr).ne'
    apply (div_eq_div_iff h1 h2).mpr
    have h3 := Nat.choose_mul (n:=n) h
    rw [mul_comm,← Nat.cast_mul,← Nat.cast_mul]
    exact_mod_cast h3.symm.trans (Nat.mul_comm _ _)
  · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge h)]; simp
noncomputable def factorialMoment (n : ℕ) (p : ℕ → ℝ) (r : ℕ) :=
  ∑ k ∈ range (n+1), p k * k.choose r
theorem lift_allOn {n : ℕ} (p : ℕ → ℝ) (P : Cube n) :
    prob (lift p) P univ = factorialMoment n p P.card / n.choose P.card := by
  rw [cylinder p (subset_univ _)]
  simp only [card_univ,Fintype.card_fin,Nat.sub_self,zero_add]
  unfold factorialMoment; rw [div_eq_mul_inv,sum_mul]
  apply sum_congr rfl; intro k hk; rw [allOn_kernel (Nat.le_of_lt_succ (mem_range.mp hk)) (card_le P)]
  ring
end C186F
