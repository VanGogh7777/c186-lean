/- SPDX-License-Identifier: Apache-2.0 -/
module
public import C186AH.TiltLimit
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section
noncomputable section
namespace C186AI
open C186AG C186AH Finset Real
def sigma (e : ℝ) := √(1+(1+e)^2)
def hyper (A B C h k s R t : ℝ) :=
  cosh (k*t)-cosh t-h*(cosh (s*t)-1) +
    (sinh (R*t)-C*sinh (s*t)+B*sinh (k*t)-A*sinh t)/B
def Y (e t : ℝ) := hyper (nA (sigma e) e) (nB (sigma e) e) (nC (sigma e) e) (nh e)
    (1+e) (sigma e) (sigma e+e) t
def L (t : ℝ) := 1+(t+((3:ℕ):ℝ))*sinh t+t*cosh t+(t/((2:ℕ):ℝ)-1)*cosh (√((2:ℕ):ℝ)*t)-(((9:ℕ):ℝ)*√((2:ℕ):ℝ)/((4:ℕ):ℝ))*sinh (√((2:ℕ):ℝ)*t)
def xj (p : Width) (t : ℝ) := exp (-t/p.J)
theorem centered_sum (p : Width) (t : ℝ) :
    p.Hpol.eval (xj p t)/(xj p t)^p.R =
      ∑ k, edgeVector p.A p.B p.C p.h k * exp (-(p.shift k)*t/p.J) := by
  rw [p.pol_eval,div_eq_mul_inv,Finset.sum_mul]
  apply sum_congr rfl; intro k _
  rw [edge_entry,mul_assoc,←div_eq_mul_inv]; congr 1
  simp only [xj,←exp_nat_mul,←exp_sub]
  congr 1
  have h := p.site_shift k
  have v : (p.R:ℝ)=p.R' := by simp [Width.R,Width.R',Width.r']
  rw [v]; linear_combination -(t/p.J)*h
theorem finite_pairing (p : Width) (t : ℝ) :
    p.Hpol.eval (xj p t)/(xj p t)^p.R=Y (eps p) t := by
  obtain ⟨A,B,C,h⟩ := norm_coeffs p
  rw [centered_sum,Y,show sigma (eps p)=sig p from (sig_formula p).symm,←A,←B,←C,←h]
  have r : p.R'*t/p.J=(sig p+eps p)*t := by unfold sig eps Width.R'; ring
  have s : p.r'*t/p.J=sig p*t := by unfold sig; ring
  have k : p.K*t/p.J=(1+eps p)*t := by unfold Width.K eps; field_simp [p.jpos.ne']
  have j : p.J*t/p.J=t := by field_simp [p.jpos.ne']
  simp [Fin.sum_univ_succ,edgeVector,Width.shift,hyper,cosh_eq,sinh_eq,
    neg_mul,neg_div,r,s,k,j]
  have hk : (p.J+1)*t/p.J=(1+eps p)*t := k
  have hr : (p.r' + 1)*t/p.J=(sig p+eps p)*t := r
  rw [show -((-1 + -p.J)*t/p.J)=(1+eps p)*t by rw [←hk]; ring, show -((-1 + -p.r')*t/p.J)=(sig p+eps p)*t by rw [←hr]; ring]
  field_simp [p.ratios_pos.2.1.ne']
  ring
end C186AI
