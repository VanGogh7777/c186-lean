/- SPDX-License-Identifier: Apache-2.0 -/
module
public import C186AI.SmallShift

@[expose] public section
noncomputable section
namespace C186AI
open C186AG C186AH C186F Filter Real Set
open scoped Topology
theorem amp_factor (p : Width) (r a b q : ℝ) :
    amp p.n r a b q * (tiltX r a b q)^p.R = common p.n (M a b q)*(1-(r*nu a b q)^2)^p.R := by
  let u := r*nu a b q
  have e : (1+u)^2*xof u=1-u^2 := by
    by_cases h : 1+u=0
    · have : u= -1 := by linarith
      rw [this]; norm_num [xof]
    · unfold xof; field_simp [h]; ring
  rw [amp,(factor_b r a b q).1,common,tiltX,mul_pow]
  change _*((M a b q)^p.n*(1+u)^p.n)*(xof u)^p.R= _*(1-u^2)^p.R
  rw [←e,mul_pow,←pow_mul,show 2*p.R=p.n from rfl]
  unfold M; ring
theorem R_ratio (w : ℕ→Width) (g : Tendsto (fun i=>(w i).j) atTop atTop) :
    Tendsto (fun i=>((w i).R:ℝ)/(w i).J) atTop (𝓝 alpha) := by
  have e := eps_limit w g
  have c : Continuous sigma := by unfold sigma; fun_prop
  have h := (c.continuousAt.tendsto.comp e).add e
  rw [sigma_zero,add_zero] at h
  apply h.congr; intro i
  change sigma (eps (w i))+eps (w i)=_
  rw [show sigma (eps (w i))=sig (w i) from (sig_formula _).symm]
  simp [sig,eps,Width.R,Width.r']; ring
def timeMap (u : ℝ) := -log (xof u)
theorem time_jet : HasDerivAt timeMap 2 0 := by
  have x := hasDerivAt_id (0:ℝ)
  have D := (((x.const_sub 1).div (x.const_add 1) (by norm_num)).log (by norm_num)).neg
  change HasDerivAt timeMap _ 0 at D
  convert D using 1; norm_num
theorem small_amp_limit {w : ℕ→Width} (g : Tendsto (fun i=>(w i).j) atTop atTop)
    {u : ℕ→ℝ} {s : ℝ} (ju : Tendsto (fun i=>(w i).J*u i) atTop (𝓝 s)) :
    Tendsto (fun i=>u i) atTop (𝓝 0) ∧ Tendsto (fun i=>(w i).J*timeMap (u i)) atTop (𝓝 (2*s)) ∧
    Tendsto (fun i=>(1-(u i)^2)^(w i).R) atTop (𝓝 1) := by
  have e := eps_limit w g
  have U : Tendsto u atTop (𝓝 0) := by
    have h := ju.mul e; rw [mul_zero] at h
    apply h.congr; intro i; dsimp [eps]; field_simp [(w i).jpos.ne']
  have dt := mult_delta (a:=0) (K:=fun i=>(w i).J) U (by simpa using ju) time_jet
  have f0 : timeMap 0=0 := by norm_num [timeMap,xof]
  refine ⟨U,by simpa [f0,mul_comm] using dt,?_⟩
  have rr := (R_ratio w g).mul ju
  have r : Tendsto (fun i=>((w i).R:ℝ)*u i) atTop (𝓝 (alpha*s)) := by
    apply rr.congr; intro i; field_simp [(w i).jpos.ne']
  have small : Tendsto (fun i=> ((w i).R:ℝ)*((1-u i^2)-1)) atTop (𝓝 0) := by
    have h := (r.mul U).neg; rw [mul_zero,neg_zero] at h
    apply h.congr; intro i; ring
  have y : Tendsto (fun i=>1-u i^2) atTop (𝓝 1) := by simpa using (U.pow 2).const_sub 1
  have logd := Real.hasDerivAt_log (by norm_num : (1:ℝ)≠0)
  have h := mult_delta y small logd
  simp only [log_one,sub_zero,zero_mul] at h
  have H := Real.continuous_exp.continuousAt.tendsto.comp h
  rw [exp_zero] at H
  apply H.congr'; filter_upwards [y.eventually (lt_mem_nhds zero_lt_one)] with i hi
  change exp (((w i).R:ℝ)*log (1-u i^2))=_
  rw [exp_nat_mul,exp_log hi]
end C186AI
