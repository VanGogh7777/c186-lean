/- SPDX-License-Identifier: Apache-2.0 -/
module
import Mathlib.Analysis.Convex.Slope
public import C186AH.Localization

@[expose] public section
noncomputable section
namespace C186AH
open Filter C186F Finset
open scoped Topology
theorem iid_root {a b : ℝ} (ha : 0<a) (hb : a<b) :
    ∃ β : ℝ, C186X.Crossing (M a b) β ∧ (∀ z, β<z → 1<M a b z) ∧ 0<deriv (M a b) β := by
  let P := fun _ : Fin 2 => (1/2:ℝ)
  let D : Fin 2 → ℝ := ![a,-b]
  have hp : ∀ i,0≤P i := by intro i; norm_num [P]
  have hs : ∑i,P i=1 := by norm_num [Fin.sum_univ_two,P]
  have eq : mgf P D=M a b := by funext z; simp [M,low,high,mgf,D,P,Fin.sum_univ_two]; ring
  have h0 : 0<P 0 := by norm_num [P]
  have hu : 0<D 0 := ha
  have hm : ∑i,P i*D i<0 := by simp [P,D,Fin.sum_univ_two]; linarith
  obtain ⟨β,h,_⟩ := mgf_crossing hp hs hm h0 hu
  have cv := mgf_convex hp h0 hu
  have f0 : mgf P D 0=1 := by simpa [mgf] using hs
  refine ⟨β,eq ▸ h,?_,?_⟩
  · intro z hz
    have e := cv.secant_strict_mono_aux1 (Set.mem_univ (0:ℝ)) (Set.mem_univ z) h.1 hz
    rw [f0,h.2.1] at e
    rw [←eq]; by_contra! hn; nlinarith only [e,mul_le_mul_of_nonneg_left hn h.1.le]
  · have d := mgf_hasDeriv P D β
    have e := cv.slope_lt_of_hasDerivAt (Set.mem_univ 0) (Set.mem_univ _) h.1 d
    rw [slope_def_field,f0,h.2.1,sub_self,zero_div] at e
    rwa [←eq,d.deriv]

theorem uniform_roots {a b β : ℝ} (ha : 0<a) (hb : a<b) (Hβ : C186X.Crossing (M a b) β)
    (high : ∀ z, β<z → 1<M a b z) (w : ℕ→C186AG.Width) (hn : Tendsto (fun i => (w i).n) atTop atTop)
    (δ r : ℕ→ℝ) (Q : (i:ℕ) → Cube (w i).n → ℝ) (hd : ∀ i,0<δ i) (H : ∀i,(w i).Primary (δ i) (Q i))
    (h0 : ∀ i,0≤r i) (h1 : ∀i,r i≤1) :
    Tendsto (fun i => root (Q i) (r i) a b) atTop (𝓝 β) := by
  have prof (z : ℝ) (hz : 0<z) :
      Tendsto (fun i => profile (Q i) (r i*nu a b z)) atTop (𝓝 1) := by
    obtain ⟨np,n1⟩ := nu_range ha hb hz
    let ρ := (1+nu a b z)/2
    have rp : 0<ρ := by dsimp [ρ]; linarith
    have r1 : ρ<1 := by dsimp [ρ]; linarith
    have rate := ((tendsto_self_mul_const_pow_of_abs_lt_one (by rwa [abs_of_pos rp] : |ρ|<1)).comp hn).const_mul 12
    apply Metric.tendsto_nhds.mpr; intro ε he
    filter_upwards [rate.eventually (gt_mem_nhds (show 12*(0:ℝ)<ε by linarith))] with i hi
    rw [Real.dist_eq]; apply lt_of_le_of_lt _ hi
    have e : r i*nu a b z≤nu a b z := (mul_le_mul_of_nonneg_right (h1 i) np.le).trans_eq (one_mul _)
    simpa only [Function.comp_apply,mul_assoc] using exponential_edit (hd i) (H i) (mul_nonneg (h0 i) np.le) (e.trans n1.le) (by change (1+r i*nu a b z)/2≤(1+nu a b z)/2; linarith)
  apply tendsto_order.mpr
  constructor
  · intro z zlt; by_cases hz : 0<z
    · have below := Hβ.2.2 z hz zlt
      have po : 0<M a b z := half_pos (add_pos (Real.exp_pos _) (Real.exp_pos _))
      have lim := (((tendsto_pow_atTop_nhds_zero_of_lt_one po.le below).comp hn).const_mul ((1+M a b z)/2)).mul (prof z hz)
      filter_upwards [lim.eventually (gt_mem_nhds (show ((1+M a b z)/2*0)*1<1 by ring_nf; norm_num))] with i hi
      apply (root_test (hd i) (H i) ha hb (h0 i) (h1 i) hz).1.mp
      rw [separated]; exact hi
    · exact Eventually.of_forall fun i => (le_of_not_gt hz).trans_lt (root_is (hd i) (H i) ha hb (h0 i) (h1 i)).1
  · intro z hlt; have hz := Hβ.1.trans hlt; have po := high z hlt
    have big := (tendsto_pow_atTop_atTop_of_one_lt po).comp hn
    filter_upwards [big.eventually_gt_atTop 4,(prof z hz).eventually (lt_mem_nhds (by norm_num : (1/2:ℝ)<1))] with i hi hp
    apply (root_test (hd i) (H i) ha hb (h0 i) (h1 i) hz).2.mp
    rw [separated]; unfold common
    have hA : 1<(1+M a b z)/2 := by linarith
    have b1 := mul_lt_mul_of_pos_right hA (show 0<(M a b z)^(w i).n by positivity)
    change 4<(M a b z)^(w i).n at hi
    change 1/2<profile (Q i) (r i*nu a b z) at hp
    nlinarith only [mul_lt_mul_of_pos_right (show 2<(1+M a b z)/2*(M a b z)^(w i).n by linarith) (by linarith : 0<profile (Q i) (r i*nu a b z)),hp]
end C186AH
