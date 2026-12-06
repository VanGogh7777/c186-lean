/- SPDX-License-Identifier: Apache-2.0 -/
module
public import C186F.Primary

@[expose] public section

namespace C186F
open Finset C186X
noncomputable def pure (q : Cube 12 → ℝ) := ∑ w, q w * (if w.card=0 ∨ w.card=12 then 1 else 0)
noncomputable def wordPGF (q : Cube 12 → ℝ) (x : ℝ) := ∑ w, q w * x^w.card
noncomputable def basePGF (x : ℝ) := ∑ k ∈ range 13, flat 12 k*x^k
theorem pure_push (q : Cube 12 → ℝ) : pure q = push q 0+push q 12 := by
  unfold pure; rw [push_payoff q (fun k => if k=0 ∨ k=12 then 1 else 0)]
  norm_num [sum_range_succ]
theorem pgf_as_row {q : Cube 12 → ℝ} {δ t s : ℝ} (h : ∀ k ≤ 12, push q k = row δ t s k) (x : ℝ) :
    wordPGF q x = basePGF x + δ*pgf t s x := by
  unfold wordPGF; rw [push_payoff q (fun k => x^k)]
  calc (∑ k ∈ range (12+1), push q k*x^k) = ∑ k ∈ range 13, row δ t s k*x^k := by
         apply sum_congr rfl; intro k hk; rw [h k (Nat.le_of_lt_succ (mem_range.mp hk))]
    _ = _ := by
      unfold basePGF row; simp_rw [add_mul,mul_assoc,sum_add_distrib,←mul_sum]
      have H : (∑ k ∈ range 13, dir t s k*x^k) = pgf t s x := by
        norm_num [sum_range_succ,dir,pgf,radialTerm]; ring
      rw [H]
theorem global_bound {q : Cube 12 → ℝ} {δ : ℝ} (h : admissible 12 5 δ q) :
    pure q ≤ 1/2048+(4/15)*δ := by rw [pure_push]; exact primary_cap (push_feasible h)
theorem global_strict_after {q : Cube 12 → ℝ} {δ : ℝ} (hd : 125/13824 < δ) (h : admissible 12 5 δ q) :
    pure q < 1/2048+(4/15)*δ := by rw [pure_push]; exact no_saturation_above hd (push_feasible h)
theorem word_face {q : Cube 12 → ℝ} {δ : ℝ} (hd : 0 < δ) (h : admissible 12 5 δ q) :
    pure q = 1/2048+(4/15)*δ ↔ ∃ t s, Face ((24/4096)/δ) t s ∧ ∀ k ≤ 12, push q k=row δ t s k := by
  rw [pure_push]; constructor
  · exact optimal_representation hd (push_feasible h)
  · rintro ⟨t,s,_,hc⟩; rw [hc 0 (by decide),hc 12 (by decide),row_endpoint]
theorem realize_face {δ t s : ℝ} (hd : 0 < δ) (hc : δ ≤ 125/13824) (h : Face ((24/4096)/δ) t s) :
    ∃ q : Cube 12 → ℝ, admissible 12 5 δ q ∧ pure q = 1/2048+(4/15)*δ ∧ wordTV q (uniform 12)=δ ∧
      (∀ k ≤ 12, push q k=row δ t s k) ∧ ∀ x, wordPGF q x=basePGF x+δ*pgf t s x := by
  let p := row δ t s
  have hq := lift_feasible (row_feasible hd hc h)
  have hh : ∀ k ≤ 12, push (lift (n:=12) p) k=row δ t s k := fun k hk => push_lift p hk
  refine ⟨lift p,hq,(word_face hd hq).mpr ⟨t,s,h,hh⟩,?_,hh,pgf_as_row hh⟩
  unfold wordTV; rw [←flat_is_uniform,lift_tv]; exact row_tv h hd.le
theorem primary_attained {δ : ℝ} (hd : 0 < δ) (hc : δ ≤ 125/13824) :
    ∃ q, admissible 12 5 δ q ∧ pure q=1/2048+(4/15)*δ := by
  have hb : 81/125 ≤ (24/4096)/δ := (le_div_iff₀ hd).mpr (by linarith)
  obtain ⟨t,s,h⟩ := feasible_iff_capacity.mpr hb
  obtain ⟨q,hq,hp,_⟩ := realize_face hd hc h
  exact ⟨q,hq,hp⟩
end C186F
