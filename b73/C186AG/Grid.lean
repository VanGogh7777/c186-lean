/- SPDX-License-Identifier: Apache-2.0 -/
module
public import C186AG.Width
public import C186AG.Moments

@[expose] public section
namespace C186AG.Width
open U8X
variable (p : Width)
def rad (i : ℕ) := (p.R-i)+(i-p.R)
def endpoint (i : ℕ) : ℝ := if p.rad i=p.R then 1 else 0
noncomputable def y (i : ℕ) := (p.rad i:ℝ)^2
noncomputable def den := cert p.u p.v p.z
noncomputable def resid (i : ℕ) := p.den*p.endpoint i-cert p.u p.v (p.y i)
theorem rad_sq (i : ℕ) : p.y i=((i:ℝ)-p.R')^2 := by
  have hh : (p.R:ℝ)=p.R' := by push_cast [R,R']; rfl
  rw [←hh]; unfold y rad
  rcases le_total i p.R with h|h
  · rw [Nat.sub_eq_zero_of_le h,Nat.add_zero,Nat.cast_sub h]; ring
  · rw [Nat.sub_eq_zero_of_le h,Nat.zero_add,Nat.cast_sub h]
theorem rad_ends {i : ℕ} (hi : i≤p.n) : p.rad i=p.R ↔ i=0 ∨ i=p.n := by
  dsimp [rad,n,R] at *; omega
theorem den_pos : 0<p.den := by
  obtain ⟨_,a,b,c⟩ := p.four_order
  exact mul_pos (sub_pos.mpr (a.trans (b.trans c))) (sub_pos.mpr (b.trans c))
theorem den_c : p.den*p.c=p.u*p.v := by
  rw [mul_comm]; apply tau_mass_balance
  · exact p.four_order.2.1.trans (p.four_order.2.2.1.trans p.four_order.2.2.2)
  · exact p.four_order.2.2.1.trans p.four_order.2.2.2
theorem residual_grid {i : ℕ} (hi : i≤p.n) :
    (-p.u*p.v ≤ p.resid i ∧ p.resid i ≤ 0) ∧
    (p.resid i=0 ↔ p.rad i=p.j ∨ p.rad i=p.j+1 ∨ p.rad i=p.R) ∧
    (p.resid i= -p.u*p.v ↔ p.rad i=0 ∨ p.rad i=p.r) := by
  have hr := p.radii; have hj := p.hj
  have posuv := mul_pos p.four_order.1 (p.four_order.1.trans p.four_order.2.1)
  have hcast : (p.R:ℝ)=p.R' := by dsimp [R,R']; push_cast; rfl
  by_cases he : p.rad i=p.R
  · simp only [resid,endpoint,if_pos he,y,he,hcast,den,z,mul_one,sub_self]
    dsimp [R]; constructor
    · constructor <;> linarith
    · constructor; simp
      constructor
      · intro h; exfalso; linarith
      · rintro (h|h) <;> omega
  · have hrad : p.rad i≤p.r := by dsimp [rad,n,R] at *; omega
    have hw : p.y i ≤ p.w := by rw [←p.real_pell]; unfold y; exact_mod_cast Nat.pow_le_pow_left hrad 2
    have y0 : 0≤p.y i := sq_nonneg _
    have low := adjacent_nonneg p.j (p.rad i)
    change 0 ≤ cert p.u p.v (p.y i) at low
    have diff := cert_debit_slack p.u p.v (p.y i)
    have high := mul_nonneg y0 (sub_nonneg.mpr hw)
    simp only [resid,endpoint,if_neg he,mul_zero,zero_sub]
    refine ⟨⟨by linarith,by linarith⟩,?_,?_⟩
    · simp only [neg_eq_zero,cert,mul_eq_zero,sub_eq_zero,he,or_false]
      have eqsq (x k : ℕ) : (x:ℝ)^2=(k:ℝ)^2 ↔ x=k := by
        constructor
        · intro e; have : x^2=k^2 := by exact_mod_cast e
          exact Nat.pow_left_injective (by decide : 2≠0) this
        · rintro rfl; rfl
      rw [show p.v=((p.j+1:ℕ):ℝ)^2 by dsimp [v,K]; push_cast; rfl]
      exact or_congr (eqsq _ _) (eqsq _ _)
    · have h0 : p.y i=0 ↔ p.rad i=0 := by simp [y]
      have hr' : p.y i=p.w ↔ p.rad i=p.r := by
        rw [←p.real_pell]; constructor
        · intro e; unfold y at e; have : (p.rad i)^2=p.r^2 := by exact_mod_cast e
          exact Nat.pow_left_injective (by decide : 2≠0) this
        · intro e; simp [y,e]
      rw [←h0,←hr']; constructor
      · intro e; have prod : p.y i*(p.w-p.y i)=0 := by linarith
        rcases mul_eq_zero.mp prod with a|a
        · exact Or.inl a
        · exact Or.inr (by linarith)
      · rintro (e|e) <;> rw [e] <;> simp only [cert,w] <;> ring
end C186AG.Width
