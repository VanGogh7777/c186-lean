/- SPDX-License-Identifier: Apache-2.0 -/
module
import Mathlib.Analysis.Convex.Slope
public import C186X.Cycle
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.Slope

@[expose] public section

namespace C186F
open Finset Filter Set
open scoped Topology
variable {ι : Type*} [Fintype ι]
noncomputable def mgf (p u : ι → ℝ) (s : ℝ) := ∑ i, p i * Real.exp (u i*s)
theorem mgf_hasDeriv (p u : ι → ℝ) (s : ℝ) :
    HasDerivAt (mgf p u) (mgf (fun i => p i*u i) u s) s := by
  unfold mgf; apply HasDerivAt.fun_sum; intro i _
  have H := ((((hasDerivAt_id s).const_mul (u i)).exp).const_mul (p i))
  convert H using 1 <;> simp; ring
theorem mgf_convex {p u : ι → ℝ} (hp : ∀ i, 0 ≤ p i) {j : ι} (hj : 0 < p j) (hu : 0 < u j) :
    StrictConvexOn ℝ univ (mgf p u) := by
  apply strictConvexOn_of_deriv2_pos' convex_univ ((continuous_iff_continuousAt.mpr fun s => (mgf_hasDeriv p u s).continuousAt).continuousOn)
  intro s _
  have der (q : ι → ℝ) : deriv (mgf q u) = mgf (fun i => q i*u i) u := funext fun x => (mgf_hasDeriv q u x).deriv
  change 0 < deriv (deriv (mgf p u)) s
  rw [der,der]; unfold mgf
  apply sum_pos' _ ⟨j,mem_univ j,mul_pos (mul_pos (mul_pos hj hu) hu) (Real.exp_pos _)⟩
  intro i _; exact mul_nonneg (by simpa [mul_assoc] using mul_nonneg (hp i) (mul_self_nonneg (u i))) (Real.exp_pos _).le
theorem mgf_crossing {p u : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (hn : ∑ i,p i=1) (hm : (∑ i,p i*u i)<0)
    {j : ι} (hj : 0 < p j) (hu : 0 < u j) :
    ∃! z, C186X.Crossing (mgf p u) z := by
  have hz : mgf p u 0=1 := by simpa [mgf] using hn
  have hd : HasDerivAt (mgf p u) (∑ i, p i*u i) 0 := by simpa [mgf] using mgf_hasDeriv p u 0
  have ev := hd.tendsto_slope_zero_right.eventually (gt_mem_nhds hm)
  obtain ⟨v,hv,he⟩ := (ev.and (self_mem_nhdsWithin : Ioi (0:ℝ) ∈ 𝓝[>] 0)).exists
  change 0 < v at he
  have low : mgf p u v < 1 := by
    simp only [zero_add,smul_eq_mul,hz] at hv
    exact sub_neg.mp (neg_of_mul_neg_right hv (inv_pos.mpr he).le)
  obtain ⟨b,hb⟩ := exists_gt (max v ((1/p j)/u j))
  have hvb := (le_max_left _ _).trans_lt hb
  have hs := (div_lt_iff₀ hu).mp ((le_max_right _ _).trans_lt hb)
  have hi := (div_lt_iff₀ hj).mp hs
  have high : 1 < mgf p u b := by
    have H := Real.add_one_le_exp (u j*b)
    have lower := single_le_sum (f:=fun i => p i*Real.exp (u i*b)) (fun i _ => mul_nonneg (hp i) (Real.exp_pos _).le) (mem_univ j)
    unfold mgf; nlinarith only [hi,hj,lower,mul_le_mul_of_nonneg_left H hj.le]
  have hc : Continuous (mgf p u) := continuous_iff_continuousAt.mpr fun s => (mgf_hasDeriv p u s).continuousAt
  obtain ⟨z,hzv,hez⟩ := intermediate_value_Icc hvb.le hc.continuousOn ⟨low.le,high.le⟩
  have hpz : 0 < z := he.trans_le hzv.1
  have cv := mgf_convex hp hj hu
  have cross : C186X.Crossing (mgf p u) z := by
    refine ⟨hpz,hez,?_⟩; intro q hq hqz
    have h := cv.secant_strict_mono_aux1 (mem_univ (0:ℝ)) (mem_univ z) hq hqz
    rw [hz,hez] at h; nlinarith [mul_nonneg hpz.le (show 0 ≤ (0:ℝ) by norm_num)]
  refine ⟨z,cross,?_⟩; intro y hy
  rcases lt_trichotomy y z with h|h|h
  · have hh := cross.2.2 y hy.1 h; linarith [hy.2.1]
  · exact h
  · have hh := hy.2.2 z hpz h; linarith [cross.2.1]
end C186F
