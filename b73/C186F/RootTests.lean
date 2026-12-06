/- SPDX-License-Identifier: Apache-2.0 -/
module
import Mathlib.Analysis.Convex.Slope
public import C186F.CycleOptimum
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

namespace C186F
open Finset C186X
theorem root_test {q : Cube 12 → ℝ} {δ a b r : ℝ} (hd : 0<δ) (hq : primaryLaw δ q)
    (ha : 0<a) (hb : a<b) (h0 : 0≤r) (h1 : r≤1) {z : ℝ} (hz : 0<z) :
    (cycleF q r a b z < 1 ↔ z < cycleRoot q r a b) ∧ (1 < cycleF q r a b z ↔ cycleRoot q r a b < z) := by
  have H := cycleRoot_is hd hq ha hb h0 h1
  have pos : 0 < cycleP q r (∅,0) := mul_pos (refreshed_empty hq.1.1 (primary_empty hd hq) h0 h1) (by norm_num [padP])
  have hi : 0 < cycleU a b (∅,0) := by norm_num [cycleU,wordU,padU]; linarith
  have Law := cycle_law hq.1.1 h0 h1
  have cv := mgf_convex Law.1 pos hi
  have f0 : cycleF q r a b 0=1 := by unfold cycleF mgf; simpa using Law.2
  have above (h : cycleRoot q r a b < z) : 1 < cycleF q r a b z := by
    have G := cv.secant_strict_mono_aux1 (Set.mem_univ (0:ℝ)) (Set.mem_univ z) H.1 h
    change (z-0)*cycleF q r a b (cycleRoot q r a b) < (z-cycleRoot q r a b)*cycleF q r a b 0 +
      (cycleRoot q r a b-0)*cycleF q r a b z at G
    rw [H.2.1,f0] at G
    by_contra! hl; nlinarith [mul_le_mul_of_nonneg_left hl H.1.le]
  rcases lt_trichotomy z (cycleRoot q r a b) with h|h|h
  · have hh := H.2.2 z hz h; exact ⟨iff_of_true hh h,iff_of_false (not_lt_of_ge hh.le) (not_lt_of_ge h.le)⟩
  · rw [h,H.2.1]; simp
  · have hh := above h; exact ⟨iff_of_false (not_lt_of_ge hh.le) (not_lt_of_ge h.le),iff_of_true hh h⟩
noncomputable def calibrated (skew : Bool) : Cube 12 → ℝ := lift (row (1/512)
    (if skew then 33/70 else 0) (if skew then 1/15 else 0))
theorem calibrated_primary (skew : Bool) : primaryLaw (1/512) (calibrated skew) := by
  let t : ℝ := if skew then 33/70 else 0
  let s : ℝ := if skew then 1/15 else 0
  have hh : Face ((24/4096)/(1/512)) t s := by cases skew <;> norm_num [t,s,Face,rho]
  have hd : (0:ℝ)<1/512 := by norm_num
  have H := lift_feasible (row_feasible hd (by norm_num) hh)
  exact ⟨H,(word_face hd H).mpr ⟨t,s,hh,fun _ hk => push_lift _ hk⟩⟩
noncomputable def score (skew : Bool) (r y : ℝ) :=
  ((2+y+y⁻¹^2)/4) * ∑ k ∈ range 13, (row (1/512) (if skew then 33/70 else 0) (if skew then 1/15 else 0) k)*
    ((b0 r y (y⁻¹^2))^(12-k)*(b1 r y (y⁻¹^2))^k)
theorem exact_score (skew : Bool) (r : ℝ) {y : ℝ} (hy : 0<y) :
    cycleF (calibrated skew) r 1 2 (Real.log y) = score skew r y := by
  have E : Real.exp (-(2:ℝ)*Real.log y)=y⁻¹^2 := by
    rw [show -(2:ℝ)*Real.log y = -(Real.log y + Real.log y) by ring,Real.exp_neg,Real.exp_add,Real.exp_log hy]
    ring
  rw [physical_transform,one_mul,Real.exp_log hy,E]
  unfold calibrated transform; rw [lift_payoff _ (fun k => (b0 r y (y⁻¹^2))^(12-k)*(b1 r y (y⁻¹^2))^k)]; rfl
theorem sign_probe {r y : ℝ} (h0 : 0≤r) (h1 : r≤1) (hy : 1<y) {small big : Bool}
    (hs : 1 < score small r y) (hb : score big r y < 1) :
    cycleRoot (calibrated small) r 1 2 < cycleRoot (calibrated big) r 1 2 := by
  rw [←exact_score _ _ (by linarith : 0<y)] at hs hb
  have H (j : Bool) := root_test (by norm_num : (0:ℝ)<1/512) (calibrated_primary j) (by norm_num : (0:ℝ)<1)
    (by norm_num : (1:ℝ)<2) h0 h1 (Real.log_pos hy)
  exact ((H small).2.mp hs).trans ((H big).1.mp hb)
end C186F
