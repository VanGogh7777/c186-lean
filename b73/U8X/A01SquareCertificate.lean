/- SPDX-License-Identifier: Apache-2.0 -/
module
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

@[expose] public section

namespace U8X
/-- Argument x is a squared centered count. The resulting count certificate has degree 4. -/
def cert (u v x : ℝ) := (x-u)*(x-v)
theorem cert_expand (u v x : ℝ) : cert u v x = x^2-(u+v)*x+u*v := by unfold cert; ring
theorem cert_debit_slack (u v x : ℝ) : u*v - cert u v x = x*(u+v-x) := by unfold cert; ring
end U8X
