/- SPDX-License-Identifier: Apache-2.0 -/
module
public import C186AG.Dual

@[expose] public section
namespace C186AG.Width
open C186F Finset
variable (p : Width)
noncomputable def edit (P : ℕ → ℝ) (i : ℕ) := P i - flat p.n i
noncomputable def pure (q : Cube p.n → ℝ) := ∑ v, q v*p.endpoint v.card
theorem payoff_ends (d : ℕ → ℝ) : p.gain d=d 0+d p.n := by
  have hn : 0<p.n := by dsimp [n,R]; omega
  have eq (i : ℕ) (hi : i≤p.n) : d i*p.endpoint i =
       (if i=0 then d i else 0)+(if i=p.n then d i else 0) := by
    simp only [endpoint,p.rad_ends hi]
    by_cases h : i=0
    · subst i; simp [hn.ne']
    · by_cases he : i=p.n <;> simp [h,he]
  unfold gain avg
  rw [sum_congr rfl (fun i hi => eq i (by have := mem_range.mp hi; omega)),sum_add_distrib]
  simp
theorem pure_push (q : Cube p.n → ℝ) : p.pure q = push q 0 + push q p.n :=
  (push_payoff q p.endpoint).trans (p.payoff_ends _)
theorem gain_edit (P : ℕ → ℝ) : p.gain (p.edit P) = P 0+P p.n-2/(2:ℝ)^p.n := by
  rw [p.payoff_ends]; simp [edit,flat]; ring
theorem word_bound {δ : ℝ} {q : Cube p.n → ℝ} (H : admissible p.n 5 δ q) :
    p.pure q ≤ 2/(2:ℝ)^p.n + p.c*δ := by
  let P := push q
  have hr : reduced p.n 5 δ P := push_feasible H
  have hc := p.gain_cap (centered_edit hr p.R')
  have ht := hr.2.2; unfold countTV at ht
  change p.gain (p.edit P) ≤ _ at hc; rw [p.gain_edit] at hc
  rw [p.pure_push]; change P 0+P p.n ≤ _
  linarith [mul_le_mul_of_nonneg_left ht p.weights.1.1.le]
theorem equality_iff {δ : ℝ} {q : Cube p.n → ℝ} (H : admissible p.n 5 δ q) :
    p.pure q=2/(2:ℝ)^p.n+p.c*δ ↔
    countTV p.n (push q) (flat p.n)=δ ∧ p.Contacts (p.edit (push q)) := by
  let P := push q
  have hr : reduced p.n 5 δ P := push_feasible H
  have h := centered_edit hr p.R'
  have hc := p.gain_cap h; have he := p.exact_gain h
  change p.gain (p.edit P) ≤ p.c*countTV p.n P (flat p.n) at hc
  change p.gain (p.edit P) = p.c*countTV p.n P (flat p.n) ↔ _ at he
  rw [p.gain_edit] at hc he; rw [p.pure_push]
  change P 0+P p.n = _ ↔ _ ∧ _
  constructor
  · intro e
    have e₁ := (mul_le_mul_iff_right₀ p.weights.1.1).mp
      (show p.c*δ ≤ p.c*countTV p.n P (flat p.n) by linarith)
    have e₂ := le_antisymm hr.2.2 e₁
    exact ⟨e₂,he.mp (by rw [e₂]; linarith)⟩
  · rintro ⟨h1,h2⟩; have e := he.mpr h2
    change countTV p.n P (flat p.n)=δ at h1; rw [h1] at e; linarith
end C186AG.Width
