/- SPDX-License-Identifier: Apache-2.0 -/
module
public import C186AI.Pairing

@[expose] public section
noncomputable section
namespace C186AI
open C186AH Real
abbrev alpha := √(2:ℝ)
theorem alpha_sq : alpha^2=2 := Real.sq_sqrt (by norm_num)
theorem alpha_pos : 0<alpha := Real.sqrt_pos.mpr (by norm_num)
@[simp] theorem sigma_zero : sigma 0=alpha := by norm_num [sigma,alpha]
@[simp] theorem A_zero : nA (sigma 0) 0=2 := by
  simp [nA]; nlinarith [alpha_sq]
@[simp] theorem B_zero : nB (sigma 0) 0=2 := by
  simp [nB]; nlinarith [alpha_sq]
@[simp] theorem C_zero : nC (sigma 0) 0=1 := by simp [nC,alpha_pos.ne']
@[simp] theorem h_zero : nh 0=0 := by norm_num [nh]
theorem sig_jet : HasDerivAt sigma (1/alpha) 0 := by
  have d := ((((hasDerivAt_id (0:ℝ)).const_add 1).pow 2).const_add 1).sqrt (by norm_num)
  change HasDerivAt sigma _ 0 at d
  convert d using 1
  norm_num [alpha]; field_simp
theorem A_jet : HasDerivAt (fun e => nA (sigma e) e) (11*alpha/2-3) 0 := by
  have d := ((((sig_jet.add (hasDerivAt_id (0:ℝ))).mul ((hasDerivAt_const (0:ℝ) (1:ℝ)).add ((((hasDerivAt_const (0:ℝ) (2:ℝ)).mul sig_jet).add (hasDerivAt_id (0:ℝ))).mul (hasDerivAt_id (0:ℝ))))).mul (((hasDerivAt_const (0:ℝ) (2:ℝ)).mul sig_jet).add (hasDerivAt_id (0:ℝ)))).div (((hasDerivAt_const (0:ℝ) (2:ℝ)).add (hasDerivAt_id (0:ℝ))).mul (((hasDerivAt_const (0:ℝ) (1:ℝ)).add (hasDerivAt_id (0:ℝ))).pow 2)) (by norm_num [alpha_pos.ne']))
  change HasDerivAt (fun e => nA (sigma e) e) _ 0 at d
  convert d using 1
  norm_num [alpha_pos.ne']
  field_simp [alpha_pos.ne']
  ring_nf
  norm_num [alpha_sq]
  nlinarith [alpha_sq,congrArg (fun x:ℝ => x*alpha) alpha_sq,congrArg (fun x:ℝ => x^2) alpha_sq]
theorem B_jet : HasDerivAt (fun e => nB (sigma e) e) (11*alpha/2+3) 0 := by
  have d := ((((sig_jet.add (hasDerivAt_id (0:ℝ))).mul ((((hasDerivAt_const (0:ℝ) (1:ℝ)).add (hasDerivAt_id (0:ℝ))).pow 2).add ((((hasDerivAt_const (0:ℝ) (2:ℝ)).mul sig_jet).add (hasDerivAt_id (0:ℝ))).mul (hasDerivAt_id (0:ℝ))))).mul (((hasDerivAt_const (0:ℝ) (2:ℝ)).mul sig_jet).add (hasDerivAt_id (0:ℝ)))).div (((hasDerivAt_const (0:ℝ) (1:ℝ)).add (hasDerivAt_id (0:ℝ))).mul ((hasDerivAt_const (0:ℝ) (2:ℝ)).add (hasDerivAt_id (0:ℝ)))) (by norm_num [alpha_pos.ne']))
  change HasDerivAt (fun e => nB (sigma e) e) _ 0 at d
  convert d using 1
  norm_num [alpha_pos.ne']
  field_simp [alpha_pos.ne']
  ring_nf
  norm_num [alpha_sq]
  nlinarith [alpha_sq,congrArg (fun x:ℝ => x*alpha) alpha_sq,congrArg (fun x:ℝ => x^2) alpha_sq]
theorem C_jet : HasDerivAt (fun e => nC (sigma e) e) (9*alpha/2) 0 := by
  have d := ((((sig_jet.add (hasDerivAt_id (0:ℝ))).mul ((((hasDerivAt_const (0:ℝ) (1:ℝ)).add (hasDerivAt_id (0:ℝ))).pow 2).add ((((hasDerivAt_const (0:ℝ) (2:ℝ)).mul sig_jet).add (hasDerivAt_id (0:ℝ))).mul (hasDerivAt_id (0:ℝ))))).mul ((hasDerivAt_const (0:ℝ) (1:ℝ)).add ((((hasDerivAt_const (0:ℝ) (2:ℝ)).mul sig_jet).add (hasDerivAt_id (0:ℝ))).mul (hasDerivAt_id (0:ℝ))))).div (sig_jet.mul (((hasDerivAt_const (0:ℝ) (1:ℝ)).add (hasDerivAt_id (0:ℝ))).pow 2)) (by norm_num [alpha_pos.ne']))
  change HasDerivAt (fun e => nC (sigma e) e) _ 0 at d
  convert d using 1
  norm_num [alpha_pos.ne']
  field_simp [alpha_pos.ne']
  ring_nf
  nlinarith [alpha_sq,congrArg (fun x:ℝ => x*alpha) alpha_sq,congrArg (fun x:ℝ => x^2) alpha_sq]
theorem h_jet : HasDerivAt (fun e => nh e) (1) 0 := by
  have d := ((((hasDerivAt_const (0:ℝ) (2:ℝ)).add (hasDerivAt_id (0:ℝ))).mul (hasDerivAt_id (0:ℝ))).div ((hasDerivAt_const (0:ℝ) (1:ℝ)).add (((hasDerivAt_const (0:ℝ) (1:ℝ)).add (hasDerivAt_id (0:ℝ))).pow 2)) (by norm_num [alpha_pos.ne']))
  change HasDerivAt (fun e => nh e) _ 0 at d
  convert d using 1
  norm_num [alpha_pos.ne']
end C186AI
