/- SPDX-License-Identifier: Apache-2.0 -/
module
public import U8X.A02AdjacentSquares
public import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace U8X
def admissible (s r : ℕ) := r^2=s^2+(s+1)^2
def step (s r : ℕ) := (3*s+2*r+1,4*s+3*r+2)
theorem step_admissible {s r : ℕ} (h : admissible s r) : admissible (step s r).1 (step s r).2 := by
  unfold admissible at *
  simp only [step]
  nlinarith only [h]
theorem seed_valid : admissible 3 5 := by unfold admissible; decide
theorem pell_encoding (s r : ℕ) : admissible s r ↔ (2*s+1)^2+1=2*r^2 := by
  unfold admissible; constructor <;> intro h <;> nlinarith only [h]
end U8X
