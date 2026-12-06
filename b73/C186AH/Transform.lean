/- SPDX-License-Identifier: Apache-2.0 -/
module
public import C186AH.Mark

@[expose] public section

noncomputable section
namespace C186AH
open Finset C186X C186F
theorem physical_transform_all {n : ℕ} (q : Cube n → ℝ) (r a b z : ℝ) :
    psi q r a b z = ((2+Real.exp (a*z)+Real.exp (-b*z))/4)*
      transform q (b0 r (Real.exp (a*z)) (Real.exp (-b*z))) (b1 r (Real.exp (a*z)) (Real.exp (-b*z))) := by
  rw [←refresh_transform]; unfold psi mgf weight gain
  rw [Fintype.sum_prod_type]; unfold transform; rw [mul_sum]
  apply sum_congr rfl; intro w _
  have H (j : Fin 3) : Real.exp ((wordGain a b w + padU a b j)*z) =
    (Real.exp (a*z)^(n-w.card)*Real.exp (-b*z)^w.card) * Real.exp (padU a b j*z) := by
    rw [←Real.exp_nat_mul,←Real.exp_nat_mul,←Real.exp_add,←Real.exp_add]; congr 1; unfold wordGain; ring
  simp only [H]; norm_num [Fin.sum_univ_three,padP,padU]; ring
theorem physical_pgf {n : ℕ} (q : Cube n → ℝ) {r : ℝ} (a b z : ℝ) (h0 : 0 ≤ r) (h1 : r ≤ 1) :
    let l := Real.exp (a*z); let h := Real.exp (-b*z)
    psi q r a b z = ((2+l+h)/4)*(b0 r l h)^n * (fun x => ∑ w, q w*x^w.card) (b1 r l h / b0 r l h) := by
  dsimp only; rw [physical_transform_all,transform_pgf _ _ _ (b0_pos h0 h1 (Real.exp_pos _) (Real.exp_pos _)).ne']
  ring
open Classical in
noncomputable def root {n : ℕ} (p : Cube n → ℝ) (r a b : ℝ) :=
  if h : ∃ z, Crossing (psi p r a b) z then h.choose else 0

end C186AH
