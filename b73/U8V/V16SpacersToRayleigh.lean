/- SPDX-License-Identifier: Apache-2.0 -/
module
public import U8V.V15OrthogonalTrials

@[expose] public section

/-! Frozen evidence: Actual finite-dimensional linear combinations of trial and residual vectors; spacers must separate residuals as well as trial supports. -/
noncomputable section
open scoped BigOperators
namespace U8V
theorem trial_space_energy {I X : Type*} [Fintype I] [DecidableEq I] [Fintype X]
    (v r : I → X → ℝ) (t : ℝ)
    (hv : ∀i j,i≠j → ∀x,v i x=0 ∨ v j x=0)
    (hr : ∀i j,i≠j → ∀x,r i x=0 ∨ r j x=0)
    (he : ∀i,energy (r i)≤t*energy (v i)) (c : I → ℝ) :
    energy (fun x=>∑i,c i*r i x) ≤ t*energy (fun x=>∑i,c i*v i x) := by
  rw [gram_energy r c (fun i j hn=>disjoint_gram_zero _ _ (hr i j hn)),
      gram_energy v c (fun i j hn=>disjoint_gram_zero _ _ (hv i j hn)),Finset.mul_sum]
  apply Finset.sum_le_sum; intro i _
  calc
    _ ≤ c i^2*(t*energy (v i)) := mul_le_mul_of_nonneg_left (he i) (sq_nonneg _)
    _ = _ := by ring
end U8V
