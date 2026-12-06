/- SPDX-License-Identifier: Apache-2.0 -/
module

public import C186AG.GlobalTilt

/-! Exact word observables and count coordinates in the first Pell regime. -/

@[expose] public section
noncomputable section

namespace C186PellReview
open C186AG C186F Finset Polynomial

/-- Eq. (20), including the individual near-endpoint donor constraint. -/
def printedFace (p : Width) (δ t s : ℝ) : Prop :=
  0 ≤ t ∧ t ≤ 1 - p.c ∧ p.A * |s| ≤ 1 - p.c - t ∧ p.B * |s| ≤ t ∧
    p.C * |s| ≤ p.massR t ∧ |s| ≤ p.c ∧
    δ * (p.massR t + p.C * |s|) ≤ p.stock ∧
    δ * (1 - p.massR t) ≤ flat p.n p.R

/-- This count row is realized by a secondary-optimal primary word law. -/
def winningCountRow (p : Width) (δ x t s : ℝ) : Prop :=
  ∃ q : Cube p.n → ℝ, p.Primary δ q ∧ p.WordWins δ x q ∧
    ∀ i ≤ p.n, push q i = p.row δ t s i

end C186PellReview
end
