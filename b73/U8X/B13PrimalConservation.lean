/- SPDX-License-Identifier: Apache-2.0 -/
module
public import U8X.B11PrimalWeights

@[expose] public section

namespace U8X
theorem primal_second {u v w : ℝ} (hu : 0<u) (hv : 0<v) (hw : u+v<w) :
    rho u v w*(u+v)=(1-tau u v w)*u+tau u v w*w := by
  have hA : w-u≠0 := ne_of_gt (by linarith)
  have hB : w-v≠0 := ne_of_gt (by linarith)
  have hC : u+v≠0 := ne_of_gt (by linarith)
  unfold rho tau cert; field_simp; ring
theorem primal_fourth {u v w : ℝ} (hu : 0<u) (hv : 0<v) (hw : u+v<w) :
    rho u v w*(u+v)^2=(1-tau u v w)*u^2+tau u v w*w^2 := by
  have hA : w-u≠0 := ne_of_gt (by linarith)
  have hB : w-v≠0 := ne_of_gt (by linarith)
  have hC : u+v≠0 := ne_of_gt (by linarith)
  unfold rho tau cert; field_simp; ring
end U8X
