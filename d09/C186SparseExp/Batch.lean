module
public import C186BD.Calibration
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
/-! The logarithmic cost of the checked native sparse-pool factor, including
the critical exposure where the argument need not converge or stay small. -/
namespace C186SparseExp
open Filter Asymptotics
open scoped Topology
noncomputable section

private theorem logarithmic_rank {r : ℕ→ℕ} {ell : ℕ→ℝ} {d : ℝ}
    (e : Tendsto ell atTop atTop) (dp : 0<d)
    (h : Tendsto (fun k=>(r k:ℝ)*Real.log (ell k)/ell k) atTop (𝓝 d)) :
    Tendsto (fun k=>Real.log (r k:ℝ)/Real.log (ell k)) atTop (𝓝 1) := by
  let q := fun k=>(r k:ℝ)*Real.log (ell k)/ell k
  let L := fun k=>Real.log (ell k)
  have Linf : Tendsto L atTop atTop := Real.tendsto_log_atTop.comp e
  have a : Tendsto (fun k=>Real.log (q k)/L k) atTop (𝓝 0) := (h.log dp.ne').div_atTop Linf
  have b : Tendsto (fun k=>Real.log (L k)/L k) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp Linf
  have E := (a.sub b).add tendsto_const_nhds (b:=(1:ℝ))
  rw [sub_zero,zero_add] at E
  refine E.congr' ?_
  filter_upwards [Linf.eventually_gt_atTop 0,e.eventually_gt_atTop 0,h.eventually (lt_mem_nhds dp)] with k l ep qp
  have rp : (0:ℝ)<r k := by
    have a : 0<(r k:ℝ)*L k := (div_pos_iff_of_pos_right ep).mp qp
    exact pos_of_mul_pos_left a l.le
  change Real.log (q k)/L k-Real.log (L k)/L k+1=_
  unfold q
  rw [Real.log_div (mul_pos rp l).ne' ep.ne',Real.log_mul rp.ne' l.ne']
  change (Real.log (r k:ℝ)+Real.log (L k)-L k)/L k-Real.log (L k)/L k+1=_
  change _ = Real.log (r k:ℝ)/L k
  field_simp
  ring

private theorem batch_bracket {x : ℝ} (xp : 0<x) :
    min 1 x/2≤1-Real.exp (-x) ∧ 1-Real.exp (-x)≤min 1 x := by
  refine ⟨?_,le_min (by linarith only [(Real.exp_pos (-x)).le]) (by
    linarith only [Real.add_one_le_exp (-x)])⟩
  have a : min 1 x/2≤x/(1+x) := by
    apply (div_le_div_iff₀ (by norm_num : (0:ℝ)<2) (by positivity : 0<1+x)).mpr
    by_cases h : x≤1
    · rw [min_eq_right h]
      nlinarith only [mul_le_mul_of_nonneg_left h xp.le]
    · rw [min_eq_left (le_of_lt (lt_of_not_ge h))]
      linarith only [lt_of_not_ge h]
  have hyp : 1+x≤Real.exp x := by simpa only [add_comm] using Real.add_one_le_exp x
  have s := inv_anti₀ (show 0<1+x by positivity) hyp
  rw [←Real.exp_neg] at s
  exact a.trans (calc x/(1+x)=1-(1+x)⁻¹ := by field_simp; ring
                   _≤_ := sub_le_sub_left s _)

private theorem log_clamp {x : ℝ} (xp : 0<x) :
    Real.log (min 1 x)=min 0 (Real.log x) := by
  by_cases h : x≤1
  · have H := Real.log_le_log xp h
    rw [Real.log_one] at H
    rw [min_eq_right h,min_eq_right H]
  · have H := Real.log_nonneg (le_of_lt (lt_of_not_ge h))
    rw [min_eq_left (le_of_lt (lt_of_not_ge h)),Real.log_one,min_eq_left H]

/-- True native pool factor. At h=2 the log cost is zero with no premise on
the limiting value, boundedness, or one-sided fluctuations of x itself. -/
theorem calibrated_batch_all_exposure {S U ell : ℕ→ℝ} {r : ℕ→ℕ} {a d h : ℝ}
    (ap : 0<a) (dp : 0<d) (h2 : h≤2) (e : Tendsto ell atTop atTop)
    (Sp : ∀ᶠ k in atTop,0<S k) (Up : ∀ᶠ k in atTop,0<U k)
    (s : Tendsto (fun k=>Real.log (S k)/Real.log (ell k)) atTop (𝓝 1))
    (u : Tendsto (fun k=>Real.log (U k)/Real.log (ell k)) atTop (𝓝 h))
    (rk : Tendsto (fun k=>(r k:ℝ)*Real.log (ell k)/ell k) atTop (𝓝 d)) :
    let x := fun k=>a*U k/(S k*(r k:ℝ))
    (∀ᶠ k in atTop,0<x k) ∧
    Tendsto (fun k=>Real.log ((1-Real.exp (-x k))^r k)/ell k) atTop (𝓝 (-(d*(2-h)))) := by
  let x := fun k=>a*U k/(S k*(r k:ℝ))
  let L := fun k=>Real.log (ell k)
  have Linf : Tendsto L atTop atTop := Real.tendsto_log_atTop.comp e
  have rp : ∀ᶠ k in atTop,(0:ℝ)<r k := by
    filter_upwards [Linf.eventually_gt_atTop 0,e.eventually_gt_atTop 0,rk.eventually (lt_mem_nhds dp)] with k l ep qp
    exact pos_of_mul_pos_left ((div_pos_iff_of_pos_right ep).mp qp) l.le
  have xp : ∀ᶠ k in atTop,0<x k := by
    filter_upwards [Sp,Up,rp] with k sk uk rr
    exact div_pos (mul_pos ap uk) (mul_pos sk rr)
  have aL : Tendsto (fun k=>Real.log a/L k) atTop (𝓝 0) := tendsto_const_nhds.div_atTop Linf
  have A := ((aL.add u).sub s).sub (logarithmic_rank e dp rk)
  have Q : Tendsto (fun k=>Real.log (x k)/L k) atTop (𝓝 (h-2)) := by
    rw [show (0+h-1-1:ℝ)=h-2 by ring] at A
    refine A.congr' ?_
    filter_upwards [Sp,Up,rp] with k sk uk rr
    change _=Real.log (a*U k/(S k*(r k:ℝ)))/L k
    rw [Real.log_div (mul_pos ap uk).ne' (mul_pos sk rr).ne',Real.log_mul ap.ne' uk.ne',
      Real.log_mul sk.ne' rr.ne']
    change Real.log a/L k+Real.log (U k)/L k-Real.log (S k)/L k-Real.log (r k:ℝ)/L k=_
    ring
  have clamp : Tendsto (fun k=>min 0 (Real.log (x k)/L k)) atTop (𝓝 (h-2)) := by
    have t := (tendsto_const_nhds (x:=(0:ℝ))).min Q
    rwa [min_eq_right (sub_nonpos.mpr h2)] at t
  have z : Tendsto (fun k=>min 0 (Real.log (x k)/L k)-Real.log 2/L k) atTop (𝓝 (h-2)) := by
    simpa only [sub_zero] using clamp.sub ((tendsto_const_nhds (x:=Real.log 2)).div_atTop Linf)
  have y : Tendsto (fun k=>Real.log (1-Real.exp (-x k))/L k) atTop (𝓝 (h-2)) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' z clamp
    · filter_upwards [xp,Linf.eventually_gt_atTop 0] with k hx l
      have g := (batch_bracket hx).1
      have m : 0<min 1 (x k) := lt_min one_pos hx
      have h := Real.log_le_log (div_pos m (show (0:ℝ)<2 by norm_num)) g
      rw [Real.log_div m.ne' (by norm_num : (2:ℝ)≠0),log_clamp hx] at h
      have cor : min 0 (Real.log (x k)/L k)=min 0 (Real.log (x k))/L k := by
        rw [←min_div_div_right l.le,zero_div]
      rw [cor,←sub_div]
      exact div_le_div_of_nonneg_right h l.le
    · filter_upwards [xp,Linf.eventually_gt_atTop 0] with k hx l
      have m : 0<min 1 (x k) := lt_min one_pos hx
      have t := Real.log_le_log ((div_pos m (by norm_num : (0:ℝ)<2)).trans_le (batch_bracket hx).1)
        (batch_bracket hx).2
      rw [log_clamp hx] at t
      have cor : min 0 (Real.log (x k)/L k)=min 0 (Real.log (x k))/L k := by
        rw [←min_div_div_right l.le,zero_div]
      rw [cor]
      exact div_le_div_of_nonneg_right t l.le
  refine ⟨xp,?_⟩
  have T := rk.mul y
  rw [show d*(h-2)= -(d*(2-h)) by ring] at T
  refine T.congr' ?_
  filter_upwards [Linf.eventually_gt_atTop 0] with k lp
  change (r k:ℝ)*L k/ell k*(Real.log (1-Real.exp (-x k))/L k)=_
  change _=Real.log ((1-Real.exp (-x k))^r k)/ell k
  rw [Real.log_pow]
  field_simp

end
end C186SparseExp

