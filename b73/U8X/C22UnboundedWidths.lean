/- SPDX-License-Identifier: Apache-2.0 -/
module
public import U8X.C21ConsecutiveLegs

@[expose] public section

namespace U8X
def family : ℕ → ℕ × ℕ
  | 0 => (3,5)
  | n+1 => step (family n).1 (family n).2
theorem family_valid (n : ℕ) : admissible (family n).1 (family n).2 := by
  induction n with
  | zero => exact seed_valid
  | succ n ih => exact step_admissible ih
theorem family_large (n : ℕ) : n+5 ≤ (family n).2 := by
  induction n with
  | zero => decide
  | succ n ih =>
    simp only [family,step]; omega
theorem family_strict (n : ℕ) : (family n).2 < (family (n+1)).2 := by
  simp only [family,step]; omega
theorem first_successor : family 1=(20,29) := by decide
end U8X
