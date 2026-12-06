/- SPDX-License-Identifier: Apache-2.0 -/
module
public import C186F.Symmetrize
public import Mathlib.Data.Nat.Choose.Sum

@[expose] public section

namespace C186F
open Finset
/-- Actual character of a binary word, using -1 at an active coordinate. -/
def spin {n : ℕ} (w : Cube n) (i : Fin n) : ℝ := if i ∈ w then -1 else 1
def character {n : ℕ} (T w : Cube n) := ∏ i ∈ T, spin w i
noncomputable def coefficient {n : ℕ} (q : Cube n → ℝ) (T : Cube n) := ∑ w, q w*character T w
theorem character_expand {n : ℕ} (T w : Cube n) :
    character T w = ∑ P ∈ T.powerset, (-2:ℝ)^P.card * event P univ w := by
  let f (i : Fin n) : ℝ := if i ∈ w then -2 else 0
  have hs (i : Fin n) : spin w i=1+f i := by by_cases h : i ∈ w <;> norm_num [spin,f,h]
  unfold character; simp_rw [hs]; rw [prod_one_add]
  apply sum_congr rfl; intro P _; by_cases hp : P ⊆ w
  · simp [event,hp]; calc (∏ i ∈ P, f i) = ∏ _i ∈ P, (-2:ℝ) := by
                            apply prod_congr rfl; intro i hi; simp [f,hp hi]
                          _ = _ := by simp
  · obtain ⟨i,hi,hw⟩ := not_subset.mp hp; simp [event,hp]
    exact prod_eq_zero hi (by simp [f,hw])
theorem coefficient_expand {n : ℕ} (q : Cube n → ℝ) (T : Cube n) :
    coefficient q T = ∑ P ∈ T.powerset, (-2:ℝ)^P.card * prob q P univ := by
  unfold coefficient prob; simp_rw [character_expand,mul_sum]; rw [sum_comm]
  apply sum_congr rfl; intro P _; apply sum_congr rfl; intro w _; ring
/-- Krawtchouk coefficient in the binomial factorial basis normalized per fixed
r-site parity, not the unnormalized sum of the whole Walsh degree. -/
noncomputable def kraw (n r k : ℕ) : ℝ :=
  ∑ j ∈ range (r+1), (r.choose j:ℝ)*(-2:ℝ)^j*((k.choose j:ℝ)/n.choose j)
theorem lifted_walsh {n : ℕ} (p : ℕ → ℝ) (T : Cube n) :
    coefficient (lift p) T = ∑ k ∈ range (n+1), p k*kraw n T.card k := by
  rw [coefficient_expand]; simp_rw [lift_allOn]
  rw [sum_powerset_apply_card (fun j => (-2:ℝ)^j*(factorialMoment n p j/n.choose j))]
  unfold factorialMoment kraw
  simp only [nsmul_eq_mul,div_eq_mul_inv,mul_sum,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl; intro k _; apply sum_congr rfl; intro j _; ring
theorem low_walsh_match {n d : ℕ} {p q : Cube n → ℝ} (h : allMatch d p q) (T : Cube n) (hT : T.card ≤ d) :
    coefficient p T=coefficient q T := by
  rw [coefficient_expand,coefficient_expand]
  apply sum_congr rfl; intro P hP; rw [h P ((card_le_card (mem_powerset.mp hP)).trans hT)]
theorem allOn_inverse {n : ℕ} (T w : Cube n) :
    (2:ℝ)^T.card * event T univ w = ∑ P ∈ T.powerset, (-1:ℝ)^P.card * character P w := by
  calc _ = ∏ i ∈ T, (1+(-1:ℝ)*spin w i) := by
        by_cases ht : T ⊆ w
        · simp [event,ht]; symm
          calc _ = ∏ _i ∈ T, (2:ℝ) := by apply prod_congr rfl; intro i hi; norm_num [spin,ht hi]
               _ = _ := by simp
        · obtain ⟨i,hi,hw⟩ := not_subset.mp ht; simp [event,ht]
          exact (prod_eq_zero hi (by norm_num [spin,hw])).symm
       _ = _ := by rw [prod_one_add]; apply sum_congr rfl; intro P _; simp only [prod_mul_distrib,prod_const,character]
theorem walsh_to_all {n d : ℕ} {p q : Cube n → ℝ}
    (h : ∀ T : Cube n, T.card ≤ d → coefficient p T=coefficient q T) : allMatch d p q := by
  intro T hT
  have expansion (v : Cube n → ℝ) : (2:ℝ)^T.card * prob v T univ =
      ∑ P ∈ T.powerset, (-1:ℝ)^P.card*coefficient v P := by
    unfold coefficient prob; rw [mul_sum]
    calc (∑ w, (2:ℝ)^T.card*(v w*event T univ w)) =
          ∑ w, v w*((2:ℝ)^T.card*event T univ w) := by apply sum_congr rfl; intro w _; ring
      _ = _ := by
        simp_rw [allOn_inverse,mul_sum]; rw [sum_comm]
        apply sum_congr rfl; intro P _; apply sum_congr rfl; intro w _; ring
  have H : (2:ℝ)^T.card*prob p T univ = (2:ℝ)^T.card*prob q T univ := by
    rw [expansion,expansion]; apply sum_congr rfl; intro P hP
    rw [h P ((card_le_card (mem_powerset.mp hP)).trans hT)]
  exact mul_left_cancel₀ (by positivity : (2:ℝ)^T.card ≠ 0) H
theorem walsh_iff_patterns {n d : ℕ} (p q : Cube n → ℝ) :
    (∀ T : Cube n, T.card ≤ d → coefficient p T=coefficient q T) ↔ completeMatch d p q :=
  ⟨fun h => all_to_complete (walsh_to_all h),fun h T hT => low_walsh_match (complete_to_all h) T hT⟩
end C186F
