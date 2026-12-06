/- SPDX-License-Identifier: Apache-2.0 -/
module
public import C186AI.TiltRate

@[expose] public section
noncomputable section
namespace C186AI
open C186AH C186AG Real Set
def shiftU (y : ℝ) := xof (exp (-y))
theorem shiftU_jet : HasDerivAt shiftU (1/2) 0 := by
  have x := (hasDerivAt_id (0:ℝ)).neg.exp
  have d := (x.const_sub 1).div (x.const_add 1) (by norm_num)
  change HasDerivAt shiftU _ 0 at d
  convert d using 1; norm_num
theorem apex_rate : ∃ A J₀ : ℝ, 0≤A ∧ ∀ (p : Width), J₀≤p.J →
    ∀ x : ℝ, 0<x → x<1 → p.Hpol.eval x=0 → |xof x-tau/(2*p.J)|≤A/p.J^2 := by
  obtain ⟨C,J,hC,H⟩ := tilt_rate
  have sm (z : ℝ×ℝ) : ContDiffAt ℝ 2 (fun v : ℝ×ℝ => shiftU v.1) z := by unfold shiftU xof; fun_prop (disch := positivity)
  obtain ⟨B,hB,HB⟩ := compact_secant (fun z _ => sm z) ({0}:Set ℝ) (isCompact_singleton)
  refine ⟨49*B+C/2,max J (max 7 C),by positivity,?_⟩
  intro p jp x hx h1 hr
  have j := p.jpos
  have s1 := (le_max_left ..).trans jp
  have s2 := (le_max_right ..).trans jp
  have j7 : 7≤p.J := (le_max_left ..).trans s2
  have cj : C≤p.J := (le_max_right ..).trans s2
  let t := -p.J*log x
  let y := t/p.J
  have h := H p s1 x hx h1 hr
  change |t-tau|≤C/p.J at h
  have tp : 0<t := mul_pos_of_neg_of_neg (neg_lt_zero.mpr j) (log_neg hx h1)
  have t7 : t≤7 := by
    have u : tau < 6 := tau_spec.1.2.trans (by norm_num [hi])
    have l := (abs_le.mp h).2
    linarith only [l,u,(div_le_one j).mpr cj]
  have yp : 0<y := div_pos tp j
  have y1 : y≤1 := (div_le_one j).mpr (t7.trans j7)
  have b := HB 0 (mem_singleton 0) y yp y1
  change |(shiftU y-shiftU 0)/y-deriv shiftU 0|≤_ at b
  rw [shiftU_jet.deriv,show shiftU 0=0 by norm_num [shiftU,xof],sub_zero] at b
  have ex : shiftU y=xof x := by
    unfold shiftU y t; rw [show -(-p.J*log x/p.J)=log x by field_simp [j.ne'],exp_log hx]
  have b2 := mul_le_mul_of_nonneg_right b yp.le
  rw [←abs_of_pos yp,←abs_mul] at b2; simp only [abs_of_pos yp] at b2
  rw [show (shiftU y/y-1/2)*y=shiftU y-y/2 by field_simp [yp.ne'],ex] at b2
  have e : y≤7/p.J := (div_le_div_iff_of_pos_right j).mpr t7
  have b3 : |xof x-y/2| ≤ B*(7/p.J)^2 := b2.trans (by rw [mul_assoc,←sq]; gcongr)
  have h2 := div_le_div_of_nonneg_right h (by positivity : 0≤2*p.J)
  have eq : |y/2-tau/(2*p.J)|≤(C/2)/p.J^2 := by
    rw [show y/2-tau/(2*p.J)=(t-tau)/(2*p.J) by dsimp [y]; ring,abs_div,abs_of_pos (by positivity : 0<2*p.J)]
    convert h2 using 1; ring
  calc |xof x-tau/(2*p.J)| ≤ |xof x-y/2|+|y/2-tau/(2*p.J)| := abs_sub_le .. 
       _ ≤ B*(7/p.J)^2+(C/2)/p.J^2 := add_le_add b3 eq
       _ = _ := by ring
end C186AI
