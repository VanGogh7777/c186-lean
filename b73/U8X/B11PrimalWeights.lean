/- SPDX-License-Identifier: Apache-2.0 -/
module
public import U8X.A01SquareCertificate

@[expose] public section

namespace U8X
/-- Weights on the recipient far tail and on the donor's outer endpoint, respectively. -/
noncomputable def tau (u v w : ℝ) := u*v / cert u v w
noncomputable def rho (u v w : ℝ) := u*w / ((u+v)*(w-v))
theorem tau_mass_balance {u v w : ℝ} (hu : u<w) (hv : v<w) :
    tau u v w * cert u v w = u*v := by
  have hn : cert u v w ≠ 0 := ne_of_gt (mul_pos (sub_pos.mpr hu) (sub_pos.mpr hv))
  simp [tau,hn]
end U8X
