module
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Logarithmic bracket at the actual sparse exposure scale. -/
@[expose] public section
namespace C186BD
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

private theorem sparse_bracket_half {x : ℝ} (xp : 0<x) (x1 : x≤1) :
    x/2≤1-Real.exp (-x) ∧ 1-Real.exp (-x)≤x := by
  refine ⟨?_,by linarith only [Real.add_one_le_exp (-x)]⟩
  have a : x/2≤x/(1+x) := by
    apply (div_le_div_iff₀ (by norm_num) (by positivity)).mpr
    nlinarith only [mul_le_mul_of_nonneg_left x1 xp.le]
  have s := inv_anti₀ (show 0<1+x by positivity) (show 1+x≤Real.exp x by
    simpa only [add_comm] using Real.add_one_le_exp x)
  rw [←Real.exp_neg] at s
  apply a.trans
  calc
    _=1-(1+x)⁻¹ := by field_simp; ring
    _≤_ := sub_le_sub_left s _

/-- The logarithm of the original at-least-one-success batch bound,
factored through exactly U/(S r), has normalized log cost d/4.
This is the log of the verified lower factor, not the log of an
assumed independent spectral count. -/
theorem calibrated_sparse_bracket {S U ell : ℕ→ℝ} {r : ℕ→ℕ} {a d : ℝ}
    (ap : 0<a) (dp : 0<d) (e : Tendsto ell atTop atTop)
    (Sp : ∀ᶠ k in atTop,0<S k) (Up : ∀ᶠ k in atTop,0<U k)
    (s : Tendsto (fun k=>Real.log (S k)/Real.log (ell k)) atTop (𝓝 1))
    (u : Tendsto (fun k=>Real.log (U k)/Real.log (ell k)) atTop (𝓝 (7/4)))
    (rk : Tendsto (fun k=>(r k:ℝ)*Real.log (ell k)/ell k) atTop (𝓝 d)) :
    let x := fun k=>a*U k/(S k*(r k:ℝ))
    (∀ᶠ k in atTop,0<x k ∧ x k≤1) ∧
    Tendsto (fun k=>Real.log (x k)/Real.log (ell k)) atTop (𝓝 (-(1/4))) ∧
    Tendsto (fun k=>Real.log ((1-Real.exp (-x k))^r k)/ell k) atTop (𝓝 (-(d/4))) := by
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
  have Q : Tendsto (fun k=>Real.log (x k)/L k) atTop (𝓝 (-(1/4))) := by
    convert A.congr' ?_ using 1
    · norm_num
    · filter_upwards [Sp,Up,rp] with k sk uk rr
      change _=Real.log (a*U k/(S k*(r k:ℝ)))/L k
      rw [Real.log_div (mul_pos ap uk).ne' (mul_pos sk rr).ne',Real.log_mul ap.ne' uk.ne',
        Real.log_mul sk.ne' rr.ne']
      change Real.log a/L k+Real.log (U k)/L k-Real.log (S k)/L k-Real.log (r k:ℝ)/L k=_
      ring
  have x1 : ∀ᶠ k in atTop,0<x k ∧ x k≤1 := by
    filter_upwards [xp,Linf.eventually_gt_atTop 0,Q.eventually (gt_mem_nhds (show (-(1/4):ℝ)<0 by norm_num))] with k p l q
    refine ⟨p,?_⟩
    have h := (div_lt_iff₀ l).mp q
    exact (Real.log_nonpos_iff p.le).mp (by simpa only [zero_mul] using h.le)
  refine ⟨x1,Q,?_⟩
  have z : Tendsto (fun k=>Real.log (x k)/L k-Real.log 2/L k) atTop (𝓝 (-(1/4))) := by
    simpa only [sub_zero] using Q.sub ((tendsto_const_nhds (x:=Real.log 2)).div_atTop Linf)
  have y : Tendsto (fun k=>Real.log (1-Real.exp (-x k))/L k) atTop (𝓝 (-(1/4))) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' z Q
    · filter_upwards [x1,Linf.eventually_gt_atTop 0] with k hx l
      have h := Real.log_le_log (div_pos hx.1 (show (0:ℝ)<2 by norm_num)) (sparse_bracket_half hx.1 hx.2).1
      rw [Real.log_div hx.1.ne' (by norm_num : (2:ℝ)≠0)] at h
      rw [←sub_div]
      exact div_le_div_of_nonneg_right h l.le
    · filter_upwards [x1,Linf.eventually_gt_atTop 0] with k hx l
      have hh := sparse_bracket_half hx.1 hx.2
      exact div_le_div_of_nonneg_right (Real.log_le_log ((div_pos hx.1 (show (0:ℝ)<2 by norm_num)).trans_le hh.1) hh.2) l.le
  have T := rk.mul y
  have h : d*(-(1/4))= -(d/4) := by ring
  rw [h] at T
  refine T.congr' ?_
  filter_upwards [Linf.eventually_gt_atTop 0] with k r0
  change (r k:ℝ)*L k/ell k*(Real.log (1-Real.exp (-x k))/L k)=_
  change _=Real.log ((1-Real.exp (-x k))^r k)/ell k
  rw [Real.log_pow]
  field_simp

end
end C186BD
