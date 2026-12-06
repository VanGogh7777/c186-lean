/- SPDX-License-Identifier: Apache-2.0 -/
module
public import C186AI.SmallShift

@[expose] public section
noncomputable section
namespace C186AI
open C186AG C186AH C186F Filter Real Set
open scoped Topology
theorem convex_secant_limit {F : ℕ→ℝ→ℝ} {f : ℝ→ℝ} {k : ℝ} {D : ℕ→ℝ}
    (lim : ∀x,Tendsto (fun i=>F i x) atTop (𝓝 (f x))) (df : HasDerivAt f k 0)
    (lower : ∀h<0,∀i,slope (F i) 0 h≤D i)
    (upper : ∀h>0,∀i,D i≤slope (F i) 0 h) : Tendsto D atTop (𝓝 k) := by
  have sc (x : ℝ) : Tendsto (fun i=>slope (F i) 0 x) atTop (𝓝 (slope f 0 x)) := by
    simpa only [slope_def_field,sub_zero] using ((lim x).sub (lim 0)).div_const x
  obtain ⟨dl,dr⟩ := hasDerivAt_iff_tendsto_slope_left_right.mp df
  apply tendsto_order.mpr; constructor
  · intro c hc
    obtain ⟨h,e,hn⟩ := ((dl.eventually (lt_mem_nhds hc)).and (self_mem_nhdsWithin : Iio (0:ℝ)∈𝓝[<] 0)).exists
    filter_upwards [(sc h).eventually (lt_mem_nhds e)] with i hi
    exact hi.trans_le (lower h hn i)
  · intro c hc
    obtain ⟨h,e,hn⟩ := ((dr.eventually (gt_mem_nhds hc)).and (self_mem_nhdsWithin : Ioi (0:ℝ)∈𝓝[>] 0)).exists
    filter_upwards [(sc h).eventually (gt_mem_nhds e)] with i hi
    exact (upper h hn i).trans_lt hi
theorem Phase.mesoscopic {w : ℕ→Width} (P : Phase w) (d : Material) (g : Tendsto (fun i=>(w i).j) atTop atTop)
    {z : ℕ→ℝ} (h : tiny w z d.β) (s : ℝ) :
    Tendsto (fun i=>psi (P.Q i) (P.r i) d.a d.b (z i+s/((w i).n:ℝ))) atTop (𝓝 (exp (s*deriv d.m d.β))) := by
  let N := fun i=>((w i).n:ℝ)
  have np (i : ℕ) : 0<N i := by dsimp [N,Width.n,Width.R]; positivity
  let y := fun i=>z i+s/N i
  have big : Tendsto N atTop atTop := tendsto_natCast_atTop_atTop.comp (width_grows w g)
  have dy := (tendsto_const_nhds (x:=s)).div_atTop big
  have Y : Tendsto y atTop (𝓝 d.β) := by simpa [y] using h.1.add dy
  have S : Tendsto (fun i=>N i*(y i-d.β)) atTop (𝓝 s) := by
    have h' : Tendsto (fun i=>N i*(z i-d.β)+s) atTop (𝓝 s) := by simpa [N] using h.2.add_const s
    apply h'.congr; intro i; dsimp [y]; field_simp [(np i).ne']; ring
  have e := mult_delta Y S d.log_jet
  simp only [show d.m d.β=1 from d.cross.2.1,log_one,sub_zero] at e
  have E := Real.continuous_exp.continuousAt.tendsto.comp e
  change Tendsto (fun i=>exp (((w i).n:ℝ)*log (d.m (y i)))) atTop _ at E
  simp only [exp_nat_mul,exp_log (d.mpos _)] at E
  have M := d.mcont.continuous.continuousAt.tendsto.comp Y
  rw [show d.m d.β=1 from d.cross.2.1] at M
  have H := (((M.const_add 1).div_const 2).mul E).mul (P.pay_lim d g Y)
  simpa [separated,common,y,N,Function.comp_def,Phase.pay,Phase.u] using H
theorem Phase.derivative_limit {w : ℕ→Width} (P : Phase w) (d : Material) (g : Tendsto (fun i=>(w i).j) atTop atTop)
    {z : ℕ→ℝ} (hz : tiny w z d.β) :
    Tendsto (fun i=>deriv (psi (P.Q i) (P.r i) d.a d.b) (z i)/((w i).n:ℝ)) atTop (𝓝 (deriv d.m d.β)) := by
  let k := deriv d.m d.β
  let N := fun i=>((w i).n:ℝ)
  let ψ := fun i=>psi (P.Q i) (P.r i) d.a d.b
  let F := fun i s => ψ i (z i+s/N i)
  have np (i : ℕ) : 0<N i := by dsimp [N,Width.n,Width.R]; positivity
  have cv (i : ℕ) : ConvexOn ℝ univ (ψ i) := by
    obtain ⟨p,u⟩ := atom (P.budget i) (P.primary i) d.ha (P.retention i).1 (P.retention i).2 (b:=d.b)
    exact (mgf_convex (weight_law (P.primary i).1.1 (P.retention i).1 (P.retention i).2).1 p u).convexOn
  have diff (i : ℕ) (x : ℝ) : DifferentiableAt ℝ (ψ i) x := (mgf_hasDeriv _ _ _).differentiableAt
  have dh := ((hasDerivAt_id (0:ℝ)).mul_const k).exp
  have dh' : HasDerivAt (fun s:ℝ=>exp (s*k)) k 0 := by simpa using dh
  apply convex_secant_limit (F:=F) (P.mesoscopic d g hz) dh'
  · intro s hs i
    have ord : z i+s/N i < z i := by linarith only [div_neg_of_neg_of_pos hs (np i)]
    have ss := (cv i).slope_le_deriv (mem_univ _) (mem_univ _) ord (diff i _)
    have e := div_le_div_of_nonneg_right ss (np i).le
    rw [slope_comm] at e
    convert e using 1
    simp only [F,slope_def_field,zero_div,add_zero,sub_zero,add_sub_cancel_left]
    field_simp [(np i).ne',hs.ne]
  · intro s hs i
    have ord : z i < z i+s/N i := by linarith only [div_pos hs (np i)]
    have ss := (cv i).deriv_le_slope (mem_univ _) (mem_univ _) ord (diff i _)
    have e := div_le_div_of_nonneg_right ss (np i).le
    convert e using 1
    simp only [F,slope_def_field,zero_div,add_zero,sub_zero,add_sub_cancel_left]
    field_simp [(np i).ne',hs.ne']
end C186AI
