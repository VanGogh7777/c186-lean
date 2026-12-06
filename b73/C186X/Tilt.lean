/- SPDX-License-Identifier: Apache-2.0 -/
module
public import C186X.Face
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Positivity

@[expose] public section

namespace C186X
noncomputable def radialTerm (r : ℕ) (m d x : ℝ) := (m+d)/2*x^(6-r)+(m-d)/2*x^(6+r)
noncomputable def pgf (t s x : ℝ) :=
  (rho t-1)*x^6 + radialTerm 3 (11/15-t) (-(55/14)*s) x +
  radialTerm 4 t (99/14*s) x + radialTerm 5 (-rho t) (-(9/2)*s) x + radialTerm 6 (4/15) s x
noncomputable def J (x : ℝ) := -x*(1-x)^6*(7*x^4+17*x^3+22*x^2+17*x+7)/50
noncomputable def B (x : ℝ) := (1-x)^7*(x+1)*(14*x^4+21*x^3+29*x^2+21*x+14)/28
noncomputable def P (x : ℝ) := 175*x^6+609*x^5+1029*x^4+1089*x^3+654*x^2+84*x-175
theorem pgf_affine (t s x : ℝ) : pgf t s x=pgf 0 0 x+t*J x+s*B x := by
  norm_num [pgf,radialTerm,rho,J,B]; ring
theorem edge_factor (x : ℝ) : J x+(14/99)*B x = -((1-x)^6/2475)*P x := by
  unfold J B P; ring
theorem component_signs {x : ℝ} (hx : 0<x) (h1 : x<1) : J x<0 ∧ 0<B x := by
  have h : 0<1-x := by linarith
  constructor
  · unfold J; rw [neg_mul,neg_mul,neg_div]; apply neg_neg_of_pos; positivity
  · unfold B; positivity
theorem switch_mono {x y : ℝ} (hx : 0≤x) (h : x<y) : P x<P y := by
  unfold P; linarith [pow_le_pow_left₀ hx h.le 2,pow_le_pow_left₀ hx h.le 3,
    pow_le_pow_left₀ hx h.le 4,pow_le_pow_left₀ hx h.le 5,pow_le_pow_left₀ hx h.le 6]
theorem switch_isolated : ∃ z : ℝ, 34985/100000<z ∧ z<34986/100000 ∧ P z=0 ∧
    (∀ x, 0≤x → P x=0 → x=z) := by
  have hc : Continuous P := by unfold P; fun_prop
  obtain ⟨z,⟨hz1,hz2⟩,hz⟩ := intermediate_value_Ioo (by norm_num : (34985/100000:ℝ)≤34986/100000)
    hc.continuousOn (show (0:ℝ) ∈ Set.Ioo (P (34985/100000)) (P (34986/100000)) by norm_num [P])
  refine ⟨z,hz1,hz2,hz,?_⟩
  intro x hx he; rcases lt_trichotomy x z with h|h|h
  · have := switch_mono hx h; linarith
  · exact h
  · have := switch_mono (by linarith : 0≤z) h; linarith
end C186X
