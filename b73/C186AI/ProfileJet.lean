/- SPDX-License-Identifier: Apache-2.0 -/
module
public import C186AI.CoefficientJets

@[expose] public section
noncomputable section
namespace C186AI
open C186AH Real
theorem profile_zero (t : ℝ) : Y 0 t = 0 := by
  simp only [Y,hyper,A_zero,B_zero,C_zero,h_zero,add_zero,one_mul,zero_mul]
  ring
theorem profile_jet (t : ℝ) : HasDerivAt (fun e => Y e t) (L t) 0 := by
  let c := fun z : ℝ => hasDerivAt_const (0:ℝ) z
  have j := hasDerivAt_id (0:ℝ)
  have kt := ((j.const_add 1).mul_const t)
  have st := sig_jet.mul_const t
  have rt := (sig_jet.add j).mul_const t
  have ev := (kt.cosh.sub (c (cosh t))).sub (h_jet.mul (st.cosh.sub_const 1))
  have odd := ((rt.sinh.sub (C_jet.mul st.sinh)).add (B_jet.mul kt.sinh)).sub (A_jet.mul (c (sinh t)))
  have d := ev.add (odd.div B_jet (by rw [B_zero]; norm_num))
  change HasDerivAt (fun e => Y e t) _ 0 at d
  convert d using 1
  simp only [Pi.add_apply,Pi.sub_apply,Pi.mul_apply,L, id_eq, A_zero,B_zero,C_zero,h_zero,add_zero,one_mul,
    zero_mul,mul_zero,sub_zero]
  simp only [sigma_zero]; unfold alpha; ring
end C186AI
