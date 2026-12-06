/- SPDX-License-Identifier: Apache-2.0 -/
module
public import U8X.B11PrimalWeights

@[expose] public section

namespace U8X
theorem weights_interior {u v w : ℝ} (hu : 0<u) (hv : 0<v) (hw : u+v<w) :
    (0<tau u v w ∧ tau u v w<1) ∧ (0<rho u v w ∧ rho u v w<1) := by
  have hA : 0<w-u := by linarith
  have hB : 0<w-v := by linarith
  have hW : 0<w := by linarith
  have hD : 0<(w-u)*(w-v) := mul_pos hA hB
  have hE : 0<(u+v)*(w-v) := mul_pos (add_pos hu hv) hB
  unfold tau rho cert
  refine ⟨⟨div_pos (mul_pos hu hv) hD, (div_lt_one hD).2 ?_⟩, ⟨div_pos (mul_pos hu hW) hE,(div_lt_one hE).2 ?_⟩⟩
  · nlinarith [mul_pos hW (sub_pos.mpr hw)]
  · nlinarith [mul_pos hv (sub_pos.mpr hw)]
end U8X
