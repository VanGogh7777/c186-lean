/- SPDX-License-Identifier: Apache-2.0 -/
module
public import U8X.C22UnboundedWidths
public import U8X.B12StochasticRange
public import U8X.B13PrimalConservation

@[expose] public section
namespace C186AG
structure Width where
  j : ℕ
  r : ℕ
  hj : 3 ≤ j
  pell : U8X.admissible j r

namespace Width
variable (p : Width)
def family (a : ℕ) : Width where
  j := (U8X.family a).1
  r := (U8X.family a).2
  hj := by induction a with
           | zero => decide
           | succ a ih => simp [U8X.family,U8X.step]; omega
  pell := U8X.family_valid a
abbrev R := p.r+1
abbrev n := 2*p.R
noncomputable abbrev J : ℝ := p.j
noncomputable abbrev K : ℝ := p.J+1
noncomputable abbrev r' : ℝ := p.r
noncomputable abbrev R' : ℝ := p.r'+1
noncomputable abbrev u : ℝ := p.J^2
noncomputable abbrev v : ℝ := p.K^2
noncomputable abbrev w : ℝ := p.u+p.v
noncomputable abbrev z : ℝ := p.R'^2
noncomputable def c := U8X.tau p.u p.v p.z
noncomputable def rho := U8X.rho p.u p.v p.z
noncomputable def h := (p.v-p.u)/p.w
theorem real_pell : p.r'^2 = p.w := by
  have hh := p.pell; unfold U8X.admissible at hh; dsimp [w,u,v,K,J,r']; exact_mod_cast hh
theorem jge : 3 ≤ p.J := by exact_mod_cast p.hj
theorem jpos : 0 < p.J := by linarith [p.jge]
theorem four_order : 0 < p.u ∧ p.u < p.v ∧ p.v < p.w ∧ p.w < p.z := by
  have hj := p.jpos
  have hu : 0 < p.u := sq_pos_of_pos hj
  have hr : 0 ≤ p.r' := Nat.cast_nonneg _
  refine ⟨hu,?_,?_,?_⟩
  · dsimp [u,v,K]; nlinarith
  · exact lt_add_of_pos_left _ hu
  · rw [←p.real_pell]; dsimp [z,R']; nlinarith
theorem radii : p.j+1 < p.r ∧ 5 ≤ p.r ∧ p.r ≤ p.j^2 := by
  have hh := p.pell; unfold U8X.admissible at hh
  have hj := p.hj
  have h1 : p.j+1 < p.r := by by_contra! hn; nlinarith [Nat.pow_le_pow_left hn 2]
  have h2 : p.r ≤ 2*p.j := by
    by_contra! hn
    nlinarith only [hh,Nat.pow_le_pow_left hn.le 2,Nat.mul_le_mul hj (show 1 ≤ p.j by omega)]
  exact ⟨h1,by omega,by nlinarith [Nat.mul_le_mul_right p.j hj]⟩
theorem weights : (0<p.c ∧ p.c<1) ∧ (0<p.rho ∧ p.rho<1) :=
  U8X.weights_interior p.four_order.1 (p.four_order.1.trans p.four_order.2.1) p.four_order.2.2.2
theorem hpos : 0 < p.h := div_pos (sub_pos.mpr p.four_order.2.1)
  ((p.four_order.1.trans p.four_order.2.1).trans p.four_order.2.2.1)
theorem even_balance :
    p.rho*p.w=(1-p.c)*p.u+p.c*p.z ∧ p.rho*p.w^2=(1-p.c)*p.u^2+p.c*p.z^2 := by
  have a := p.four_order
  exact ⟨U8X.primal_second a.1 (a.1.trans a.2.1) a.2.2.2,
         U8X.primal_fourth a.1 (a.1.trans a.2.1) a.2.2.2⟩
end Width
end C186AG
