/- SPDX-License-Identifier: Apache-2.0 -/
module
import Mathlib.Tactic.FieldSimp
public import C186F.HistClosure

@[expose] public section

namespace C186F
open Finset
noncomputable def flat (n : ℕ) (k : ℕ) : ℝ := (n.choose k:ℝ)/(2:ℝ)^n
noncomputable def uniform (n : ℕ) : Cube n → ℝ := fun _ => 1/(2:ℝ)^n
theorem flat_is_uniform (n : ℕ) : lift (flat n) = uniform n := by
  funext w; have hn : (n.choose w.card:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos (card_le w)).ne'
  unfold lift flat uniform; field_simp
theorem uniform_push (n k : ℕ) (h : k ≤ n) : push (uniform n) k = flat n k := by
  rw [←flat_is_uniform,push_lift _ h]
theorem flat_factorials {n : ℕ} (r : ℕ) : factorialMoment n (push (uniform n)) r =
    factorialMoment n (flat n) r := by
  unfold factorialMoment; apply sum_congr rfl; intro k hk; rw [uniform_push _ _ (Nat.le_of_lt_succ (mem_range.mp hk))]
theorem symm_preserves_fair {n d : ℕ} {q : Cube n → ℝ} (h : completeMatch d q (uniform n)) :
    completeMatch d (lift (push q)) (uniform n) := by
  rw [←flat_is_uniform]; apply factorial_lift_complete; intro r hr
  exact (factorial_of_all (complete_to_all h) hr).trans (flat_factorials r)
noncomputable def wordTV {n : ℕ} (p q : Cube n → ℝ) : ℝ := (∑ w, |p w-q w|)/2
noncomputable def countTV (n : ℕ) (p q : ℕ → ℝ) : ℝ := (∑ k ∈ range (n+1), |p k-q k|)/2
def law {α : Type*} [Fintype α] (p : α → ℝ) : Prop := (∀ w, 0 ≤ p w) ∧ ∑ w, p w = 1
def countLaw (n : ℕ) (p : ℕ → ℝ) : Prop := (∀ k ≤ n, 0 ≤ p k) ∧ ∑ k ∈ range (n+1), p k = 1
theorem push_law {n : ℕ} {q : Cube n → ℝ} (h : law q) : countLaw n (push q) :=
  ⟨fun _ _ => sum_nonneg (fun w _ => h.1 w), (cube_sum q).symm.trans h.2⟩
theorem lift_law {n : ℕ} {p : ℕ → ℝ} (h : countLaw n p) : law (lift (n:=n) p) :=
  ⟨lift_nonneg h.1, (lift_mass p).trans h.2⟩
theorem countTV_uniform_push {n : ℕ} (q : Cube n → ℝ) : countTV n (push q) (flat n) ≤ wordTV q (uniform n) := by
  unfold wordTV
  convert push_tv_le q (uniform n) using 1; unfold countTV; congr 1; apply sum_congr rfl; intro k hk
  rw [uniform_push _ _ (Nat.le_of_lt_succ (mem_range.mp hk))]
def admissible (n d : ℕ) (δ : ℝ) (q : Cube n → ℝ) : Prop :=
  law q ∧ completeMatch d q (uniform n) ∧ wordTV q (uniform n) ≤ δ
def reduced (n d : ℕ) (δ : ℝ) (p : ℕ → ℝ) : Prop :=
  countLaw n p ∧ (∀ r ≤ d, factorialMoment n p r = factorialMoment n (flat n) r) ∧ countTV n p (flat n) ≤ δ
theorem push_feasible {n d : ℕ} {δ : ℝ} {q : Cube n → ℝ} (h : admissible n d δ q) :
    reduced n d δ (push q) :=
  ⟨push_law h.1,fun r hr => (factorial_of_all (complete_to_all h.2.1) hr).trans (flat_factorials r),
    (countTV_uniform_push q).trans h.2.2⟩
theorem lift_feasible {n d : ℕ} {δ : ℝ} {p : ℕ → ℝ} (h : reduced n d δ p) :
    admissible n d δ (lift p) := by
  refine ⟨lift_law h.1,?_,?_⟩
  · rw [←flat_is_uniform]; exact factorial_lift_complete _ _ h.2.1
  · unfold wordTV; rw [←flat_is_uniform,lift_tv]; exact h.2.2
/-- Exact equality of attainable linear payoff values; both witnesses are constructed,
including their TV bounds, without an exchangeability assumption on competitors. -/
theorem attainable_iff (n d : ℕ) (δ v : ℝ) (g : ℕ → ℝ) :
    (∃ q, admissible n d δ q ∧ ∑ w, q w*g w.card = v) ↔
    (∃ p, reduced n d δ p ∧ ∑ k ∈ range (n+1), p k*g k = v) := by
  constructor
  · rintro ⟨q,hq,hv⟩; exact ⟨push q,push_feasible hq,(push_payoff q g).symm.trans hv⟩
  · rintro ⟨p,hp,hv⟩; exact ⟨lift p,lift_feasible hp,(lift_payoff p g).trans hv⟩
end C186F
