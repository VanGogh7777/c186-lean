/- SPDX-License-Identifier: Apache-2.0 -/
module
public import C186AH.Smooth
public import Mathlib.Analysis.Calculus.Deriv.Pow

@[expose] public section
noncomputable section
namespace C186AH
open C186F Finset Filter
open scoped Topology
def common (n : ℕ) (m : ℝ) := (1+m)/2*m^n
def profile {n : ℕ} (Q : Cube n → ℝ) (u : ℝ) := transform Q (1+u) (1-u)
theorem separated {n : ℕ} (Q : Cube n → ℝ) (r a b z : ℝ) :
    psi Q r a b z=common n (M a b z)*profile Q (r*nu a b z) := by
  rw [physical_transform_all]
  change (2+low a z+high b z)/4 * transform Q (b0 r (low a z) (high b z)) (b1 r (low a z) (high b z))=_
  rw [(factor_b r a b z).1,(factor_b r a b z).2]
  have eq : (2+low a z+high b z)/4=(1+M a b z)/2 := by unfold M; ring
  rw [eq]; unfold common profile transform
  rw [mul_assoc]; congr 1; rw [mul_sum]; apply sum_congr rfl; intro v _
  have e := Nat.sub_add_cancel (card_le v)
  simp only [mul_pow]; conv_rhs => lhs; rw [←e,pow_add]
  ring
theorem common_deriv (n : ℕ) {m : ℝ} (hm : 0<m) : 0<deriv (common n) m := by
  have dh := ((((hasDerivAt_id m).const_add 1).div_const 2).mul (hasDerivAt_pow n m))
  have e : HasDerivAt (common n) (1/2*m^n+(1+m)/2*((n:ℝ)*m^(n-1))) m := by
    change HasDerivAt (common n) _ m at dh; simpa using dh
  rw [e.deriv]; positivity
theorem perp_speed {W : C186AG.Width} {Q : Cube W.n → ℝ} {δ a b r : ℝ}
    (hd : 0<δ) (hQ : W.Primary δ Q) (ha : 0<a) (hb : a<b) (h0 : 0<r) (h1 : r<1)
    (hm : deriv (M a b) (root Q r a b) ≠ 0) :
    deriv (fun s => s*nu a b (root Q s a b)) r ≠ 0 := by
  let Z := fun s => root Q s a b
  let U := fun s => s*nu a b (Z s)
  have dZ : DifferentiableAt ℝ Z r := root_diff hd hQ ha hb h0 h1
  have dM : DifferentiableAt ℝ (M a b) (Z r) := by unfold M low high; fun_prop
  have dn : DifferentiableAt ℝ (nu a b) (Z r) := by unfold nu low high; fun_prop (disch := positivity)
  have dm : 0<M a b (Z r) := half_pos (add_pos (Real.exp_pos _) (Real.exp_pos _))
  have dc : DifferentiableAt ℝ (common W.n) (M a b (Z r)) := by unfold common; fun_prop
  have dg : DifferentiableAt ℝ (profile Q) (U r) := by unfold profile transform; fun_prop
  have dU := (hasDerivAt_id r).mul (dn.hasDerivAt.comp r dZ.hasDerivAt)
  change HasDerivAt U _ r at dU
  have dU' : HasDerivAt U (nu a b (Z r)+r*(deriv (nu a b) (Z r)*deriv Z r)) r := by simpa using dU
  have hz := root_is hd hQ ha hb h0.le h1.le
  have ev : (fun s => common W.n (M a b (Z s))*profile Q (U s)) =ᶠ[𝓝 r] (fun _ => (1:ℝ)) := by
    filter_upwards [lt_mem_nhds h0,gt_mem_nhds h1] with s hs hs'
    exact (separated Q s a b (Z s)).symm.trans (root_is hd hQ ha hb hs.le hs'.le).2.1
  have non : profile Q (U r) ≠0 := by intro e; have eq := ev.self_of_nhds; simp [e] at eq
  have D := ((dc.hasDerivAt.comp r (dM.hasDerivAt.comp r dZ.hasDerivAt)).mul (dg.hasDerivAt.comp r dU'.differentiableAt.hasDerivAt)).deriv
  change deriv (fun s => common W.n (M a b (Z s))*profile Q (U s)) r = _ at D
  have E := ev.deriv_eq
  intro zero
  change deriv U r=0 at zero
  rw [deriv_const,D] at E
  change _*profile Q (U r)+_*(_*deriv U r)=0 at E
  rw [zero,mul_zero,mul_zero,add_zero] at E
  have z0 : deriv Z r=0 := (mul_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp E).resolve_right non)).resolve_left
    (common_deriv W.n dm).ne')).resolve_left hm
  have dr := dU'.deriv
  rw [zero,z0,mul_zero,mul_zero,add_zero] at dr
  exact (nu_range ha hb hz.1).1.ne' dr.symm
end C186AH
