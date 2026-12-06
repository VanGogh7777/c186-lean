/- SPDX-License-Identifier: Apache-2.0 -/
module
import Solution

open C186AG C186AI C186PellPaper Filter Set
open scoped Topology

/-- The intrinsic unique-root form neither adds a premise nor drops any native conclusion. -/
theorem intrinsic_iff_native {a b : ℝ} (w : ℕ → Width) (δ : ℕ → ℝ) :
    (∃ τ : ℝ, (τ ∈ Ioo lo hi ∧ L τ = 0) ∧
      (∀ u : ℝ, u ∈ Ioo lo hi ∧ L u = 0 → u = τ) ∧
      PellOutcome (a := a) (b := b) w δ τ) ↔ PellOutcome (a := a) (b := b) w δ tau := by
  constructor
  · rintro ⟨τ, hτ, uniq, result⟩
    simpa only [uniq tau tau_spec] using result
  · intro result
    refine ⟨tau, tau_spec, ?_, result⟩
    obtain ⟨v, hv, huv⟩ := simple_root
    intro u hu
    exact (huv u hu).trans (huv tau tau_spec).symm

#print axioms C186PellReview.fixed_contrast_scaling
#print axioms C186AI.fixed_contrast_scaling
#print axioms C186AI.simple_root
#print axioms intrinsic_iff_native
#print axioms U8V.kernel_product
#print axioms U8V.abs_inverse_tail
#print axioms U8V.gram_energy
#print axioms U8V.disjoint_gram_zero
#print axioms U8V.trial_space_energy
#print axioms U8V.no_low_coordinates
#print axioms U8V.pure_low_energy
#print axioms U8V.frame_norm
#print axioms U8V.singular_energy
#print axioms U8V.actual_K_lower
#print axioms U8V.actual_K_upper

#print axioms C186PellReview.first_calibration_regime
#print axioms C186PellReview.unique_secondary_tilt
#print axioms C186Prop4.spectral_root
