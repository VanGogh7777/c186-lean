/- SPDX-License-Identifier: Apache-2.0 -/
module
public import C186AH.Smooth

@[expose] public section

noncomputable section
namespace C186AH
open C186F Finset Filter Set
open scoped Topology
theorem cycle_cont_ret {n : ℕ} (q : Cube n → ℝ) (a b z : ℝ) : Continuous (fun r => psi q r a b z) := by
  simp_rw [physical_transform_all]; unfold transform b0 b1; fun_prop
theorem root_cont_ret {δ a b : ℝ} {W : C186AG.Width} {q : Cube W.n → ℝ} (hd : 0<δ) (hq : W.Primary δ q) (ha : 0<a) (hb : a<b) :
    ContinuousOn (fun r => root q r a b) (Icc 0 1) := by
  intro r hr
  apply tendsto_order.mpr
  have Hz := root_is hd hq ha hb hr.1 hr.2
  constructor
  · intro v hv; by_cases hpos : 0<v
    · have low := Hz.2.2 v hpos hv
      have ev := ((cycle_cont_ret q a b v).continuousAt.continuousWithinAt (s:=Icc 0 1)).eventually (gt_mem_nhds low)
      filter_upwards [ev,self_mem_nhdsWithin] with y hy hy'
      exact (root_test hd hq ha hb hy'.1 hy'.2 hpos).1.mp hy
    · filter_upwards [self_mem_nhdsWithin] with y hy
      exact (le_of_not_gt hpos).trans_lt (root_is hd hq ha hb hy.1 hy.2).1
  · intro v hv
    have hpos := Hz.1.trans hv
    have high := (root_test hd hq ha hb hr.1 hr.2 hpos).2.mpr hv
    have ev := ((cycle_cont_ret q a b v).continuousAt.continuousWithinAt (s:=Icc 0 1)).eventually (lt_mem_nhds high)
    filter_upwards [ev,self_mem_nhdsWithin] with y hy hy'
    exact (root_test hd hq ha hb hy'.1 hy'.2 hpos).2.mp hy

end C186AH
