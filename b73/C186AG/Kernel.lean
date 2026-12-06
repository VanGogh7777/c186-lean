/- SPDX-License-Identifier: Apache-2.0 -/
module
public import C186AG.Width
public import Mathlib.Tactic.LinearCombination

@[expose] public section
namespace C186AG
namespace Width
variable (p : Width)
noncomputable def A := p.R'*(p.z-p.v)*(p.z-p.w)/(p.J*(p.v-p.u)*p.v)
noncomputable def B := p.R'*(p.z-p.u)*(p.z-p.w)/(p.K*(p.v-p.u)*p.u)
noncomputable def C := p.R'*(p.z-p.u)*(p.z-p.v)/(p.r'*p.u*p.v)
noncomputable def massR (t : ℝ) := p.rho+p.h*t
theorem ratios_pos : 0 < p.A ∧ 0 < p.B ∧ 0 < p.C := by
  obtain ⟨hu,huv,hvw,hwz⟩ := p.four_order
  have hv := hu.trans huv; have h1 := sub_pos.mpr huv; have h2 := sub_pos.mpr hwz
  have h3 := sub_pos.mpr (hvw.trans hwz); have h4 := sub_pos.mpr ((huv.trans hvw).trans hwz)
  have hj := p.jpos; have hk : 0 < p.K := by dsimp [K]; linarith
  have hr : 0 < p.r' := by exact_mod_cast (show 0 < p.r by have := p.radii; omega)
  have hs : 0 < p.R' := by dsimp [R']; linarith
  exact ⟨div_pos (mul_pos (mul_pos hs h3) h2) (mul_pos (mul_pos hj h1) hv),
    div_pos (mul_pos (mul_pos hs h4) h2) (mul_pos (mul_pos hk h1) hu),
    div_pos (mul_pos (mul_pos hs h4) h3) (mul_pos (mul_pos hr hu) hv)⟩
theorem even_kernel (mj mk mr : ℝ) :
    (mj+mk+p.c=1 ∧ mj*p.u+mk*p.v+mr*p.w+p.c*p.z=0) ↔
    mj=1-p.c-mk ∧ mr= -p.massR mk := by
  have hb := p.even_balance.1
  have hw := (p.four_order.1.trans p.four_order.2.1).trans p.four_order.2.2.1
  have hh : p.h*p.w=p.v-p.u := by unfold h; field_simp
  constructor
  · rintro ⟨e1,e2⟩
    refine ⟨by linarith,?_⟩
    apply mul_right_cancel₀ hw.ne'
    unfold massR
    linear_combination e2 - p.u*e1 + hb + mk*hh
  · rintro ⟨rfl,rfl⟩; unfold massR
    exact ⟨by ring,by linear_combination -hb - mk*hh⟩
theorem even_fourth (t : ℝ) :
    (1-p.c-t)*p.u^2+t*p.v^2-p.massR t*p.w^2+p.c*p.z^2=0 := by
  have hw := (p.four_order.1.trans p.four_order.2.1).trans p.four_order.2.2.1
  have hh : p.h*p.w=p.v-p.u := by unfold h; field_simp
  unfold massR
  linear_combination -p.even_balance.2 - t*p.w*hh

/-- The actual odd moments after extracting one power of radius. -/
def Odd (a b c d : ℝ) := a+b+c+d=0 ∧ p.u*a+p.v*b+p.w*c+p.z*d=0 ∧
  p.u^2*a+p.v^2*b+p.w^2*c+p.z^2*d=0
theorem odd_kernel (aj bk cr s : ℝ) :
    p.Odd (p.J*aj) (p.K*bk) (p.r'*cr) (p.R'*s) ↔
    aj= -p.A*s ∧ bk=p.B*s ∧ cr= -p.C*s := by
  obtain ⟨hu,huv,hvw,hwz⟩ := p.four_order
  have hv := hu.trans huv
  have hd := (sub_pos.mpr huv).ne'
  have hj := p.jpos.ne'
  have hk : p.K≠0 := by have := p.jpos; dsimp [K]; linarith
  have hr : p.r'≠0 := by exact_mod_cast (show p.r≠0 by have := p.radii; omega)
  let u := p.u; let v := p.v; let z := p.z
  change (p.J*aj+p.K*bk+p.r'*cr+p.R'*s=0 ∧
       u*(p.J*aj)+v*(p.K*bk)+(u+v)*(p.r'*cr)+z*(p.R'*s)=0 ∧
       u^2*(p.J*aj)+v^2*(p.K*bk)+(u+v)^2*(p.r'*cr)+z^2*(p.R'*s)=0) ↔
    aj= -(p.R'*(z-v)*(z-(u+v))/(p.J*(v-u)*v))*s ∧
    bk= (p.R'*(z-u)*(z-(u+v))/(p.K*(v-u)*u))*s ∧
    cr= -(p.R'*(z-u)*(z-v)/(p.r'*u*v))*s
  have h1 : u≠0 := hu.ne'; have h2 : v≠0 := hv.ne'; have h3 : v-u≠0 := hd
  constructor
  · rintro ⟨e,f,g⟩; refine ⟨?_,?_,?_⟩
    · field_simp; linear_combination g-(v+(u+v))*f+v*(u+v)*e
    · field_simp; linear_combination -g+(u+(u+v))*f-u*(u+v)*e
    · field_simp; linear_combination g-(u+v)*f+u*v*e
  · rintro ⟨rfl,rfl,rfl⟩; refine ⟨?_,?_,?_⟩ <;> field_simp <;> ring
end Width
end C186AG
