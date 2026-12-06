/- SPDX-License-Identifier: Apache-2.0 -/
module
public import C186AH.LargeWidth

@[expose] public section
noncomputable section
namespace C186AH
open C186AG Filter
open scoped Topology
def eps (p : Width) := 1/p.J
def sig (p : Width) := p.r'/p.J
theorem sig_formula (p : Width) : sig p=Real.sqrt (1+(1+eps p)^2) := by
  have e : (sig p)^2=1+(1+eps p)^2 := by
    unfold sig eps; field_simp [p.jpos.ne']; have := p.real_pell; dsimp [Width.w,Width.u,Width.v,Width.K] at this; linarith only [this]
  rw [←e,Real.sqrt_sq (show 0≤sig p from div_nonneg (Nat.cast_nonneg _) p.jpos.le)]
def nA (s e : ℝ) := (s+e)*(1+(2*s+e)*e)*(2*s+e) / ((2+e)*(1+e)^2)
def nB (s e : ℝ) := (s+e)*((1+e)^2+(2*s+e)*e)*(2*s+e) / ((1+e)*(2+e))
def nC (s e : ℝ) := (s+e)*((1+e)^2+(2*s+e)*e)*(1+(2*s+e)*e)/(s*(1+e)^2)
def nh (e : ℝ) := (2+e)*e/(1+(1+e)^2)
theorem norm_coeffs (p : Width) :
    p.A=nA (sig p) (eps p) ∧ p.B=nB (sig p) (eps p) ∧ p.C=nC (sig p) (eps p) ∧ p.h=nh (eps p) := by
  have zw : p.z-p.w=2*p.r'+1 := by rw [←p.real_pell]; unfold Width.z Width.R'; ring
  have zu : p.z-p.u=p.v+2*p.r'+1 := by dsimp [Width.w] at zw; linarith
  have zv : p.z-p.v=p.u+2*p.r'+1 := by dsimp [Width.w] at zw; linarith
  have vu : p.v-p.u=2*p.J+1 := by unfold Width.v Width.u Width.K; ring
  have j := p.jpos
  have rr : 0<p.r' := by exact_mod_cast (by have := p.radii; omega : 0<p.r)
  unfold Width.A Width.B Width.C Width.h
  rw [zw,zu,zv,vu]
  dsimp only [nA,nB,nC,nh,sig,eps,Width.u,Width.v,Width.K,Width.R',Width.w]
  have j1 : p.J+1≠0 := by positivity
  have j2 : 2*p.J+1≠0 := by positivity
  have E1 : 1+1/p.J≠0 := by positivity
  have E2 : 2+1/p.J≠0 := by positivity
  refine ⟨?_,?_,?_,?_⟩ <;> field_simp <;> ring
theorem geom_limits (p : ℕ→Width) (grow : Tendsto (fun i=>(p i).j) atTop atTop) :
    Tendsto (fun i=>(p i).A) atTop (𝓝 2) ∧ Tendsto (fun i=>(p i).B) atTop (𝓝 2) ∧
    Tendsto (fun i=>(p i).C) atTop (𝓝 1) ∧ Tendsto (fun i=>(p i).h) atTop (𝓝 0) := by
  have g : Tendsto (fun i=>(p i).J) atTop atTop := tendsto_natCast_atTop_atTop.comp grow
  have e : Tendsto (fun i=>eps (p i)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop g
  have s : Tendsto (fun i=>sig (p i)) atTop (𝓝 (Real.sqrt 2)) := by
    simp_rw [sig_formula]
    have d := Real.continuous_sqrt.continuousAt.tendsto.comp
      (tendsto_const_nhds (x:=(1:ℝ)) |>.add ((tendsto_const_nhds (x:=(1:ℝ)) |>.add e).pow 2))
    norm_num at d; exact d
  let u := Real.sqrt 2
  have sq : u^2=2 := Real.sq_sqrt (by norm_num)
  have pp : 0<u := Real.sqrt_pos.mpr (by norm_num)
  have cg : Tendsto (fun i=>(sig (p i),eps (p i))) atTop (𝓝 (u,0)) := s.prodMk_nhds e
  have ca : ContinuousAt (fun v : ℝ×ℝ => nA v.1 v.2) (u,0) := by unfold nA; fun_prop (disch := norm_num)
  have cb : ContinuousAt (fun v : ℝ×ℝ => nB v.1 v.2) (u,0) := by unfold nB; fun_prop (disch := norm_num)
  have cc : ContinuousAt (fun v : ℝ×ℝ => nC v.1 v.2) (u,0) := by unfold nC; fun_prop (disch := norm_num [pp.ne'])
  have ch : ContinuousAt nh 0 := by unfold nh; fun_prop (disch := norm_num)
  have ax : nA u 0=2 := by simp [nA]; nlinarith
  have bx : nB u 0=2 := by simp [nB]; nlinarith
  have cx : nC u 0=1 := by simp [nC,pp.ne']
  have hc0 : nh 0=0 := by norm_num [nh]
  have aa := ca.tendsto.comp cg; have bb := cb.tendsto.comp cg; have cc' := cc.tendsto.comp cg
  change Tendsto (fun i=>nA (sig (p i)) (eps (p i))) atTop (𝓝 (nA u 0)) at aa
  change Tendsto (fun i=>nB (sig (p i)) (eps (p i))) atTop (𝓝 (nB u 0)) at bb
  change Tendsto (fun i=>nC (sig (p i)) (eps (p i))) atTop (𝓝 (nC u 0)) at cc'
  have hh := ch.tendsto.comp e
  rw [ax] at aa; rw [bx] at bb; rw [cx] at cc'; rw [hc0] at hh
  exact ⟨aa.congr fun i=>(norm_coeffs (p i)).1.symm,bb.congr fun i=>(norm_coeffs (p i)).2.1.symm,
    cc'.congr fun i=>(norm_coeffs (p i)).2.2.1.symm,hh.congr fun i=>(norm_coeffs (p i)).2.2.2.symm⟩
end C186AH
