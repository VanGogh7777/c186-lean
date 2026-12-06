/- SPDX-License-Identifier: Apache-2.0 -/
module
public import C186AG.Kernel
public import C186F.Symmetrize
public import Mathlib.Data.Nat.Choose.Cast

@[expose] public section
namespace C186AG.Width
variable (p : Width)
noncomputable def stock := ((2:ℕ):ℝ)*C186F.flat p.n 1
noncomputable def cap := p.stock/p.rho
theorem stock_pos : 0 < p.stock := by
  have hn : 0 < p.n := by dsimp [n,R]; omega
  unfold stock C186F.flat; rw [Nat.choose_one_right]; positivity
theorem cap_pos : 0 < p.cap := div_pos p.stock_pos p.weights.2.1
theorem rho_lower : 1/3 < p.rho := by
  have h := p.even_balance.1; have hj := p.jge
  have h0 : p.w < 3*p.u := by dsimp [w,v,u,K]; nlinarith [mul_nonneg (sub_nonneg.mpr hj) (show 0 ≤ p.J by exact p.jpos.le)]
  have hh : p.u < p.z := by obtain ⟨_,a,b,c⟩ := p.four_order; exact a.trans (b.trans c)
  have wpos : 0 < p.w := by obtain ⟨a,b,c,_⟩ := p.four_order; exact (a.trans b).trans c
  apply (mul_lt_mul_iff_left₀ wpos).mp
  nlinarith only [h,h0,mul_pos p.weights.1.1 (sub_pos.mpr hh)]
theorem center_room : p.cap < C186F.flat p.n p.R := by
  have hn : 12 ≤ p.n := by have := p.radii; dsimp [n,R]; omega
  have big : 6*(p.n:ℝ) ≤ (p.n.choose p.R : ℝ) := by
    by_cases he : p.n=12
    · have hR : p.R=6 := by change 2*p.R=12 at he; omega
      rw [he,hR]; norm_num [Nat.choose]
    · have hh := Nat.choose_le_middle 2 p.n
      have hR : p.n/2=p.R := by simp [n]
      rw [hR] at hh
      have hc : (p.n.choose 2:ℝ) ≤ p.n.choose p.R := by exact_mod_cast hh
      rw [Nat.cast_choose_two ℝ] at hc
      have hx : 13 ≤ (p.n:ℝ) := by exact_mod_cast (show 13 ≤ p.n by omega)
      nlinarith [mul_nonneg (sub_nonneg.mpr hx) (Nat.cast_nonneg (α:=ℝ) p.n)]
  have hdet : 0 < C186F.flat p.n p.R := by
    unfold C186F.flat
    have hpos := Nat.choose_pos (show p.R ≤ p.n by dsimp [n]; omega)
    positivity
  have hsmall : 3*p.stock ≤ C186F.flat p.n p.R := by
    change 3*(2*C186F.flat p.n 1) ≤ C186F.flat p.n p.R
    unfold C186F.flat; rw [Nat.choose_one_right]
    field_simp; linarith
  apply (div_lt_iff₀ p.weights.2.1).mpr
  nlinarith only [hsmall,mul_lt_mul_of_pos_left p.rho_lower hdet]

noncomputable def baseS := p.c*p.R'/(p.z-p.J*p.K)
theorem geom_bounds : p.R' < p.z-p.J*p.K ∧ p.J*p.K < p.v := by
  have hj := p.jpos
  have hjr : p.J+1 < p.r' := by exact_mod_cast p.radii.1
  have hk : 0 < p.J+1 := by linarith
  have h1 := mul_lt_mul_of_pos_right hjr hk
  have h2 := mul_lt_mul_of_pos_left (show p.J < p.r'+1 by linarith) (show 0<p.r' by linarith)
  dsimp [z,K,v,R'] at *; constructor <;> nlinarith
theorem cap_identities :
    (p.A+p.B)*p.baseS=1-p.c ∧ p.C*p.c*p.r'=p.R' := by
  have a := p.four_order; have hj := p.jpos.ne'; have hk : p.K≠0 := by dsimp [K]; linarith [p.jpos]
  have hr : p.r'≠0 := by exact_mod_cast (show p.r≠0 by have := p.radii; omega)
  have h1 := (sub_pos.mpr a.2.1).ne'; have h2 := (sub_pos.mpr (a.2.2.1.trans a.2.2.2)).ne'
  have h3 := (sub_pos.mpr (a.2.1.trans (a.2.2.1.trans a.2.2.2))).ne'
  have h4 : p.z-p.J*p.K≠0 := by linarith [p.geom_bounds.1,(show 0≤p.r' by exact Nat.cast_nonneg _)]
  have hu := a.1.ne'; have hv := (a.1.trans a.2.1).ne'
  unfold baseS A B C c U8X.tau U8X.cert
  constructor
  · field_simp
    dsimp [u,v,w,J,K,z,R',r']; ring
  · field_simp <;> ring
theorem hidden_caps : 0<p.baseS ∧ p.baseS<p.c ∧ p.C*p.baseS<p.rho := by
  have hr : 0 < p.r' := by exact_mod_cast (show 0 < p.r by have := p.radii; omega)
  have hR : 0 < p.R' := by dsimp [R']; linarith
  have hden := hR.trans p.geom_bounds.1
  have hw := p.real_pell
  have hv := sub_pos.mpr (p.four_order.2.2.1.trans p.four_order.2.2.2)
  have hu := p.four_order.1
  have hru : p.r' ≤ p.u := by dsimp [u,J,r']; exact_mod_cast p.radii.2.2
  have strict : p.r'*(p.z-p.v) < p.u*(p.z-p.J*p.K) :=
    (mul_le_mul_of_nonneg_right hru hv.le).trans_lt
      (mul_lt_mul_of_pos_left (by linarith [p.geom_bounds.2]) hu)
  have con : (p.C*p.baseS)*(p.r'*(p.z-p.J*p.K))=p.z := by
    calc _ = (p.C*p.c*p.r')*p.R' := by unfold baseS; field_simp <;> ring
         _ = _ := by rw [p.cap_identities.2]; dsimp [z]; ring
  have rr : p.rho*(p.r'^2*(p.z-p.v))=p.u*p.z := by
    rw [hw]; change p.u*p.z/(p.w*(p.z-p.v))*(p.w*(p.z-p.v))=_
    have hw0 : 0 < p.w := by rw [←hw]; positivity
    field_simp
  refine ⟨div_pos (mul_pos p.weights.1.1 hR) hden,?_,?_⟩
  · exact (div_lt_iff₀ hden).mpr (mul_lt_mul_of_pos_left p.geom_bounds.1 p.weights.1.1)
  · have zpos : 0<p.z := sq_pos_of_pos hR
    have hprod := mul_lt_mul_of_pos_right strict zpos
    have ww := mul_pos (mul_pos hr hden) (mul_pos hr hv)
    apply (mul_lt_mul_iff_left₀ ww).mp
    calc (p.C*p.baseS)*((p.r'*(p.z-p.J*p.K))*(p.r'*(p.z-p.v))) =
         p.z*(p.r'*(p.z-p.v)) := by rw [←mul_assoc,con]
      _ < (p.u*p.z)*(p.z-p.J*p.K) := by linarith only [hprod]
      _ = _ := by rw [←rr]; ring
end C186AG.Width
