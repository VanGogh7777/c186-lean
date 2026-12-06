/- SPDX-License-Identifier: Apache-2.0 -/
module
public import C186AG.Representation
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Topology.Algebra.Polynomial

@[expose] public section
namespace C186AG.Width
open Finset Polynomial C186F
variable (p : Width)
noncomputable def inc (t s : ℝ) (a : Fin 9) := p.coords t s a-p.coords 0 0 a
noncomputable def poly (F : V) : ℝ[X] := ∑ a, monomial (p.site a) (F a)
noncomputable abbrev Jpol := p.poly (p.inc 1 0)
noncomputable abbrev Dpol := p.poly (p.inc 0 1)
noncomputable abbrev Hpol := p.poly (p.inc 1 (1/p.B))
theorem inc_affine (t s : ℝ) (a : Fin 9) : p.inc t s a=t*p.inc 1 0 a+s*p.inc 0 1 a := by
  fin_cases a <;> simp [inc,coords,massR] <;> ring
theorem pol_eval (F : V) (x : ℝ) : (p.poly F).eval x=∑ a, F a*x^(p.site a) := by
  simp [poly,eval_finsetSum]
theorem tilt_affine (t s x : ℝ) : (p.poly (p.coords t s)).eval x =
    (p.poly (p.coords 0 0)).eval x+t*p.Jpol.eval x+s*p.Dpol.eval x := by
  simp_rw [p.pol_eval]; rw [mul_sum,mul_sum,←sum_add_distrib,←sum_add_distrib]; apply sum_congr rfl
  intro a _; have e := p.inc_affine t s a; unfold inc at *; linear_combination x^p.site a*e
theorem edge_eval (x : ℝ) : p.Hpol.eval x=p.Jpol.eval x+p.Dpol.eval x/p.B := by
  simp_rw [p.pol_eval]; simp only [div_eq_mul_inv]; rw [sum_mul,←sum_add_distrib]; apply sum_congr rfl; intro a _
  linear_combination x^p.site a*p.inc_affine 1 (1*p.B⁻¹) a
theorem pgf_word {δ t s : ℝ} {q : Cube p.n → ℝ} (h : ∀ i ≤ p.n, push q i=p.row δ t s i) (x : ℝ) :
    (∑ v, q v*x^v.card)=(∑ i ∈ range (p.n+1), flat p.n i*x^i)+δ*(p.poly (p.coords t s)).eval x := by
  rw [push_payoff q (fun i => x^i),p.pol_eval,←p.spread_int]
  unfold avg; rw [mul_sum,←sum_add_distrib]; apply sum_congr rfl; intro i hi
  rw [h i (by have := mem_range.mp hi; omega)]; unfold row; ring
theorem inc_matched (t s : ℝ) : p.Matched (p.inc t s) := by
  intro l hl; simp_rw [inc,sub_mul,sum_sub_distrib]; rw [p.coords_match t s l hl,p.coords_match 0 0 l hl]; ring
theorem inc_sixth (t s : ℝ) : (∑ a, p.inc t s a*(p.shift a)^6)= -t*(p.v-p.u)*p.u*p.v := by
  have hw := (p.four_order.1.trans p.four_order.2.1).trans p.four_order.2.2.1
  have hh : p.h*p.w=p.v-p.u := by unfold h; field_simp
  have er : p.r'^6=p.w^3 := by rw [←p.real_pell]; ring
  calc _ = t*(p.v^3-p.u^3-p.h*p.r'^6) := by simp [Fin.sum_univ_succ,inc,coords,shift,massR,u,v]; ring
       _ = _ := by rw [er]; linear_combination -t*p.w^2*hh
theorem poly_zero (F : V) : (p.poly F).eval 0=F 0 := by
  rw [p.pol_eval]; have H (a : Fin 9) : ((0:ℝ)^(p.site a))=if a=0 then 1 else 0 := by
    have hz : p.site a=0 ↔ a=0 := by change p.site a=p.site 0 ↔ a=0; exact p.site_inj.eq_iff
    by_cases ha : a=0
    · subst a; rfl
    · simp [ha,mt hz.mp ha]
  simp_rw [H,mul_ite,mul_one,mul_zero]; simp
theorem inc_constant (t s : ℝ) : (p.poly (p.inc t s)).eval 0=s/2 := by
  rw [p.poly_zero]; simp [inc,coords]; ring
theorem taylor_row (F : V) (l : ℕ) :
    (taylor 1 (p.poly F)).coeff l = factorialMoment p.n (p.spread F) l := by
  rw [taylor_coeff]; unfold poly; rw [map_sum,eval_finsetSum]
  change _=avg p.n (p.spread F) (fun i => (i.choose l:ℝ))
  rw [p.spread_int]; simp [hasseDeriv_monomial,eval_monomial,mul_comm]
theorem taylor_low (t s : ℝ) {k : ℕ} (hk : k<6) : (taylor 1 (p.poly (p.inc t s))).coeff k=0 := by
  rw [p.taylor_row]; apply (factorial_iff_centered p.n _ p.R' 5).mpr _ k (by omega)
  intro l hl; rw [p.spread_moment]; exact p.inc_matched t s l hl
end C186AG.Width
