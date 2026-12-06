/- SPDX-License-Identifier: Apache-2.0 -/
module
public import C186F.PatKernel

@[expose] public section

namespace C186F
open Finset
def allMatch {n : ℕ} (d : ℕ) (q r : Cube n → ℝ) := ∀ P : Cube n, P.card ≤ d →
  prob q P univ = prob r P univ
def completeMatch {n : ℕ} (d : ℕ) (q r : Cube n → ℝ) :=
  ∀ P Z : Cube n, Disjoint P Z → P.card + Z.card ≤ d → prob q P (univ \ Z) = prob r P (univ \ Z)
theorem split_zero {n : ℕ} (q : Cube n → ℝ) (P Z : Cube n) (i : Fin n) :
    prob q P (univ \ insert i Z) = prob q P (univ \ Z) - prob q (insert i P) (univ \ Z) := by
  unfold prob; rw [←sum_sub_distrib]; apply sum_congr rfl; intro w _
  by_cases hi : i ∈ w
  · have hn : ¬w ⊆ univ \ insert i Z := by
      intro h; exact (mem_sdiff.mp (h hi)).2 (mem_insert_self _ _)
    simp [event,hi,hn,insert_subset_iff]
  · have hh : w ⊆ univ \ insert i Z ↔ w ⊆ univ \ Z := by
      simp only [subset_iff,mem_sdiff,mem_univ,true_and,mem_insert]
      constructor
      · intro h a ha hZ; exact h ha (Or.inr hZ)
      · intro h a ha; rintro (rfl|hz); exact hi ha; exact h ha hz
    simp [event,hi,hh,insert_subset_iff]
theorem all_to_complete {n d : ℕ} {q r : Cube n → ℝ} (h : allMatch d q r) : completeMatch d q r := by
  intro P Z; induction Z using Finset.induction_on generalizing P with
  | empty =>
    intro _ hd; simpa using h P (by simpa using hd)
  | @insert i Z hi ih =>
    intro hd hsz
    have hpi : i ∉ P := fun hp => Finset.disjoint_left.mp hd hp (mem_insert_self _ _)
    have hdis : Disjoint P Z := hd.mono_right (subset_insert _ _)
    have hdis' : Disjoint (insert i P) Z := Finset.disjoint_left.mpr (by
      intro a ha hz; rcases mem_insert.mp ha with rfl|ha
      · exact hi hz
      · exact Finset.disjoint_left.mp hdis ha hz)
    rw [card_insert_of_notMem hi] at hsz
    rw [split_zero,split_zero,ih P hdis (by omega),ih (insert i P) hdis' (by rw [card_insert_of_notMem hpi]; omega)]
theorem complete_to_all {n d : ℕ} {q r : Cube n → ℝ} (h : completeMatch d q r) : allMatch d q r := by
  intro P hp; simpa using h P ∅ (by simp) (by simpa using hp)
theorem factorial_lift_complete {n d : ℕ} (p q : ℕ → ℝ)
    (h : ∀ r ≤ d, factorialMoment n p r = factorialMoment n q r) :
    completeMatch d (lift (n:=n) p) (lift q) := by
  apply all_to_complete; intro P hp; rw [lift_allOn,lift_allOn,h _ hp]
theorem sum_allOn {n : ℕ} (q : Cube n → ℝ) (r : ℕ) :
    ∑ P ∈ layer n r, prob q P univ = factorialMoment n (push q) r := by
  unfold prob; rw [sum_comm]
  calc (∑ w, ∑ P ∈ layer n r, q w * event P univ w) =
        ∑ w, q w * (w.card.choose r : ℝ) := by
          apply sum_congr rfl; intro w _; rw [←mul_sum]; congr 1
          have hl : ((layer n r).filter (fun P => P ⊆ w)) = w.powersetCard r := by
            ext P; simp [and_comm]
          simp only [event,subset_univ,and_true,←sum_filter, sum_const,nsmul_eq_mul,hl,card_powersetCard,mul_one]
    _ = _ := push_payoff q (fun k => (k.choose r:ℝ))
theorem factorial_of_all {n d : ℕ} {q p : Cube n → ℝ} (h : allMatch d q p) {r : ℕ} (hr : r ≤ d) :
    factorialMoment n (push q) r = factorialMoment n (push p) r := by
  rw [←sum_allOn,←sum_allOn]; apply sum_congr rfl; intro P hp; exact h P (((in_layer P).mp hp).trans_le hr)
theorem factorialSymm {n : ℕ} (q : Cube n → ℝ) (P : Cube n) :
    prob (lift (push q)) P univ = (∑ s ∈ layer n P.card, prob q s univ)/n.choose P.card := by
  rw [lift_allOn,sum_allOn]
end C186F
