/- SPDX-License-Identifier: Apache-2.0 -/
module
public import C186AG.TiltPoly

@[expose] public section
namespace C186AG
open Polynomial C186F Finset
theorem sixth_factorial (n : ℕ) (d : ℕ → ℝ) (a : ℝ)
    (h : ∀ l ≤ 5, avg n d (fun i => ((i:ℝ)-a)^l)=0) :
    avg n d (fun i => ((i:ℝ)-a)^6)=720*factorialMoment n d 6 := by
  have aux (b l : ℕ) (hb : l+b≤5) : mix n d a l b=0 := by
    induction b generalizing l with
    | zero => simpa [mix] using h l (by omega)
    | succ b ih =>
      have e := mix_rec n d a l b
      rw [ih (l+1) (by omega),ih l (by omega),mul_zero,add_zero] at e
      exact (mul_eq_zero.mp e.symm).resolve_left (by positivity)
  have e (b l : ℕ) (hb : l+b=5) : mix n d a (l+1) b=((b:ℝ)+1)*mix n d a l (b+1) := by
    rw [mix_rec,aux b l (by omega),mul_zero,add_zero]
  have e0 := e 0 5 (by decide); have e1 := e 1 4 (by decide); have e2 := e 2 3 (by decide)
  have e3 := e 3 2 (by decide); have e4 := e 4 1 (by decide); have e5 := e 5 0 (by decide)
  norm_num at e0 e1 e2 e3 e4 e5
  have hh : mix n d a 6 0=720*mix n d a 0 6 := by linarith
  simpa [mix,avg,factorialMoment] using hh
namespace Width
variable (p : Width)
theorem sixth_coeff (t s : ℝ) :
    720*(taylor 1 (p.poly (p.inc t s))).coeff 6 = -t*(p.v-p.u)*p.u*p.v := by
  rw [p.taylor_row,←sixth_factorial p.n _ p.R' (by intro l hl; rw [p.spread_moment]; exact p.inc_matched t s l hl),
    p.spread_moment,p.inc_sixth]
theorem taylor_factor {P : ℝ[X]} {k : ℕ} (h : ∀ l<k, (taylor 1 P).coeff l=0) :
    ∃ Q : ℝ[X], P=(X-Polynomial.C 1)^k*Q ∧ Q.eval 1=(taylor 1 P).coeff k := by
  obtain ⟨U,hU⟩ := X_pow_dvd_iff.mpr h
  refine ⟨taylor (-1) U,?_,?_⟩
  · have e := congrArg (taylor (-1)) hU
    simpa [taylor_taylor,taylor_mul,taylor_pow,taylor_X,sub_eq_add_neg] using e
  · rw [taylor_eval,hU,coeff_X_pow_mul']; simp [coeff_zero_eq_eval_zero]
theorem factored_edge (s : ℝ) : ∃ Q : ℝ[X], p.poly (p.inc 1 s)=(X-Polynomial.C 1)^6*Q ∧ Q.eval 1<0 := by
  obtain ⟨Q,h,e⟩ := taylor_factor (k:=6) (P:=p.poly (p.inc 1 s)) (fun _ h => p.taylor_low 1 s h)
  have vpos := p.four_order.1.trans p.four_order.2.1
  have neg := mul_pos (mul_pos (sub_pos.mpr p.four_order.2.1) p.four_order.1) vpos
  exact ⟨Q,h,by linarith only [e,p.sixth_coeff 1 s,neg]⟩
theorem factored_odd : ∃ Q : ℝ[X], p.Dpol=(X-Polynomial.C 1)^7*Q := by
  obtain ⟨Q,h,_⟩ := taylor_factor (P:=p.Dpol) (k:=7) (by
    intro l hl; by_cases ha : l<6
    · exact p.taylor_low _ _ ha
    · have : l=6 := by omega
      rw [this]; linarith only [p.sixth_coeff 0 1])
  exact ⟨Q,h⟩
end Width
end C186AG
