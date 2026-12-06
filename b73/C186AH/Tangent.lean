/- SPDX-License-Identifier: Apache-2.0 -/
module
public import C186AH.Response
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Analysis.Calculus.Deriv.Prod

@[expose] public section
noncomputable section
namespace C186AH
open C186F Filter Polynomial
open scoped Topology
theorem tilt_moves {W : C186AG.Width} {Q : Cube W.n → ℝ} {δ a b r : ℝ}
    (hd : 0<δ) (hQ : W.Primary δ Q) (ha : 0<a) (hb : a<b) (h0 : 0<r) (h1 : r<1)
    (hm : deriv (M a b) (root Q r a b) ≠ 0) :
    let X := fun s => tiltX s a b (root Q s a b)
    DifferentiableAt ℝ X r ∧ deriv X r ≠ 0 := by
  let Z := fun s => root Q s a b; let U := fun s => s*nu a b (Z s)
  have dz : DifferentiableAt ℝ Z r := root_diff hd hQ ha hb h0 h1
  have dn : DifferentiableAt ℝ (nu a b) (Z r) := by unfold nu low high; fun_prop (disch := positivity)
  have du : DifferentiableAt ℝ U r := differentiableAt_id.mul (dn.comp r dz)
  have u : 0<U r := mul_pos h0 (nu_range ha hb (root_is hd hQ ha hb h0.le h1.le).1).1
  have m : 1+U r ≠0 := by linarith
  have dx := (((hasDerivAt_id (U r)).const_sub 1).div ((hasDerivAt_id (U r)).const_add 1) m)
  have dh := dx.comp r du.hasDerivAt
  change HasDerivAt (fun s => tiltX s a b (Z s)) _ r at dh
  refine ⟨dh.differentiableAt,?_⟩; rw [dh.deriv]
  apply mul_ne_zero _ (perp_speed hd hQ ha hb h0 h1 hm)
  apply div_ne_zero _ (pow_ne_zero 2 m)
  change -(1:ℝ)*(1+U r)-(1-U r)*1≠0; ring_nf; norm_num

theorem same_tangent {F : ℝ×ℝ→ℝ} {V S : ℝ→ℝ} {r : ℝ}
    (hc : DifferentiableAt ℝ F (r,V r)) (v : DifferentiableAt ℝ V r) (s : DifferentiableAt ℝ S r)
    (h : S r=V r) (e : deriv S r=deriv V r) :
    deriv (fun x=>F (x,S x)) r=deriv (fun x=>F (x,V x)) r := by
  have c := hc.hasFDerivAt
  have d := c.comp_hasDerivAt r ((hasDerivAt_id r).prodMk v.hasDerivAt)
  rw [←h] at c
  have f := c.comp_hasDerivAt r ((hasDerivAt_id r).prodMk s.hasDerivAt)
  change HasDerivAt (fun x => F (x,S x)) _ r at f
  change HasDerivAt (fun x => F (x,V x)) _ r at d
  rw [f.deriv,d.deriv,h,e]

theorem simple_at_meeting {W : C186AG.Width} {x : ℝ} (hx : 0<x) (h1 : x<1) (he : W.Hpol.eval x=0) :
    W.Hpol.derivative.eval x≠0 := by
  obtain ⟨z,hz,hu,_,hm,lo,hi⟩ := W.unique_tilt
  have eq : x=z := by
    rcases lt_trichotomy x z with l|l|l
    · linarith only [lo x hx l,he]
    · exact l
    · linarith only [hi x l h1,he]
  subst x
  have np : W.Hpol≠0 := by intro e; simp [e] at hm
  intro ed; have h := (one_lt_rootMultiplicity_iff_isRoot np).mpr ⟨he,ed⟩; omega

theorem transverse {W : C186AG.Width} {δ r a b t : ℝ} {S V : Cube W.n → ℝ}
    (hd : 0<δ) (ht : 0<t) (hS : W.Primary δ S) (hV : W.Primary δ V)
    (hs : ∀ i≤W.n, push S i=W.row δ 0 0 i) (hv : ∀ i≤W.n, push V i=W.row δ t (t/W.B) i)
    (ha : 0<a) (hb : a<b) (h0 : 0<r) (h1 : r<1)
    (meet : root S r a b=root V r a b) (hm : deriv (M a b) (root S r a b) ≠ 0) :
    deriv (fun s=>root S s a b) r≠deriv (fun s=>root V s a b) r := by
  let Z := fun s=>root S s a b; let Y := fun s=>root V s a b
  let X := fun s=>tiltX s a b (Z s)
  let C := fun s=>amp W.n s a b (Z s)*δ*t
  have dz : DifferentiableAt ℝ Z r := root_diff hd hS ha hb h0 h1
  have dy : DifferentiableAt ℝ Y r := root_diff hd hV ha hb h0 h1
  have HR := root_is hd hS ha hb h0.le h1.le
  have evS : (fun s=>psi S s a b (Z s)) =ᶠ[𝓝 r] (fun _=> (1:ℝ)) := by
    filter_upwards [lt_mem_nhds h0,gt_mem_nhds h1] with s hl hu; exact (root_is hd hS ha hb hl.le hu.le).2.1
  have evV : (fun s=>psi V s a b (Y s)) =ᶠ[𝓝 r] (fun _=> (1:ℝ)) := by
    filter_upwards [lt_mem_nhds h0,gt_mem_nhds h1] with s hl hu; exact (root_is hd hV ha hb hl.le hu.le).2.1
  have gap : (fun s=>psi V s a b (Z s)-psi S s a b (Z s)) =ᶠ[𝓝 r] (fun s=>C s*W.Hpol.eval (X s)) := by
    filter_upwards [lt_mem_nhds h0,gt_mem_nhds h1] with s hl hu; exact cycle_gap (W:=W) (a:=a) (b:=b) (z:=Z s) hs hv hl.le hu.le
  have cpos : 0<C r := mul_pos (mul_pos (amp_pos _ a b _ h0.le h1.le) hd) ht
  have xzero : W.Hpol.eval (X r)=0 := by
    have e := gap.self_of_nhds
    change psi V r a b (root S r a b)-psi S r a b (root S r a b)=_ at e
    rw [HR.2.1,meet,(root_is hd hV ha hb h0.le h1.le).2.1,sub_self] at e
    exact (mul_eq_zero.mp e.symm).resolve_left cpos.ne'
  have xr := tilt_range h0 h1.le ha hb HR.1
  have hy := simple_at_meeting (W:=W) xr.1 xr.2 xzero
  obtain ⟨dx,speed⟩ := tilt_moves hd hS ha hb h0 h1 hm
  have dc : DifferentiableAt ℝ C r := by unfold C amp low high b0; fun_prop
  have d := (dc.hasDerivAt.mul ((W.Hpol.hasDerivAt (X r)).comp r dx.hasDerivAt)).deriv
  change deriv (fun s=>C s*W.Hpol.eval (X s)) r=_ at d
  change _=deriv C r*W.Hpol.eval (X r)+C r*(W.Hpol.derivative.eval (X r)*deriv X r) at d
  rw [xzero,mul_zero,zero_add] at d
  intro same
  have smooth := ((smooth_score V a b).differentiable (by decide)).differentiableAt (x:=(r,Y r))
  have dr := same_tangent (F:=fun u => psi V u.1 a b u.2) smooth dy dz meet same
  have dv : DifferentiableAt ℝ (fun s=>psi V s a b (Z s)) r :=
    by
      have c : DifferentiableAt ℝ (fun u : ℝ×ℝ => psi V u.1 a b u.2) (r,Z r) := (smooth_score V a b).differentiable (by decide) _
      have d0 : DifferentiableAt ℝ (fun s:ℝ => (s,Z s)) r := differentiableAt_id.prodMk dz
      have e := c.comp r d0
      exact e
  have ds := (hasDerivAt_const r (1:ℝ)).congr_of_eventuallyEq evS
  have zero := (dv.hasDerivAt.sub ds).deriv
  change deriv (fun s=>psi V s a b (Z s)-psi S s a b (Z s)) r=_ at zero
  rw [gap.deriv_eq,d] at zero
  change deriv (fun s=>psi V s a b (Z s)) r=deriv (fun s=>psi V s a b (Y s)) r at dr
  rw [dr,evV.deriv_eq,deriv_const,sub_zero] at zero
  exact (mul_ne_zero cpos.ne' (mul_ne_zero hy speed)) zero
end C186AH
