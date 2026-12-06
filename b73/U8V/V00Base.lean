/- SPDX-License-Identifier: Apache-2.0 -/
module
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

@[expose] public section

/-! Common notation for finite real experiments; no scientific module counted here. -/
namespace U8V
noncomputable def expect {ι : Type*} [Fintype ι] (w x : ι → ℝ) := ∑ i, w i * x i
noncomputable def energy {ι : Type*} [Fintype ι] (x : ι → ℝ) := ∑ i, x i ^ 2
end U8V
