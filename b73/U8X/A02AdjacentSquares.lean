/- SPDX-License-Identifier: Apache-2.0 -/
module
public import U8X.A01SquareCertificate

@[expose] public section

namespace U8X
theorem adjacent_nonneg (s k : ℕ) :
    0 ≤ cert ((s:ℝ)^2) (((s:ℝ)+1)^2) ((k:ℝ)^2) := by
  unfold cert
  rcases le_or_gt k s with h|h
  · have h' : (k:ℝ) ≤ s := by exact_mod_cast h
    have hk := sq_nonneg (k:ℝ)
    have h1 : (k:ℝ)^2 ≤ (s:ℝ)^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr h') (show 0 ≤ (s:ℝ)+k by positivity)]
    apply mul_nonneg_of_nonpos_of_nonpos <;> nlinarith [show (0:ℝ) ≤ s by positivity]
  · have h' : (s:ℝ)+1 ≤ k := by exact_mod_cast Nat.succ_le_of_lt h
    have h1 : ((s:ℝ)+1)^2 ≤ (k:ℝ)^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr h') (show 0 ≤ (k:ℝ)+s+1 by positivity)]
    apply mul_nonneg <;> nlinarith [show (0:ℝ) ≤ s by positivity]
end U8X
