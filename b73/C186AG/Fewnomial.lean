/- SPDX-License-Identifier: Apache-2.0 -/
module
public import C186AG.TiltPoly
public import Mathlib.Algebra.Polynomial.RuleOfSigns

@[expose] public section
namespace C186AG
open Finset Polynomial
theorem signs_lt_terms (P : ℝ[X]) (h : P≠0) : P.signVariations<P.support.card := by
  by_cases hz : P.eraseLead=0
  · have hc := card_support_eq_one_of_eraseLead_eq_zero h hz
    rw [signVariations_eq_eraseLead_add_ite h,hz,hc]
    simp [h]
  · have e := signs_lt_terms P.eraseLead hz
    have f := signVariations_le_eraseLead_succ P
    have g := card_support_eraseLead_add_one h
    omega
termination_by P.support.card
decreasing_by exact eraseLead_support_card_lt h
theorem spare_roots {P Q : ℝ[X]} {k m : ℕ} (he : P=(X-Polynomial.C 1)^k*Q) (hne : P≠0)
    (hc : P.support.card≤k+m+1) : Q.roots.countP (0<·)≤m := by
  have e := P.roots_countP_pos_le_signVariations
  have f := signs_lt_terms P hne
  have hp : ((X-Polynomial.C 1)^k*Q).roots = k • ({1}:Multiset ℝ)+Q.roots := by
    rw [roots_mul (he ▸ hne),roots_pow,roots_X_sub_C]
  rw [he,hp,Multiset.countP_add] at e
  have cnt (l : ℕ) : (l • ({1}:Multiset ℝ)).countP (0<·)=l := by
    induction l with
    | zero => simp
    | succ l ih => rw [succ_nsmul,Multiset.countP_add,ih]; simp [Multiset.countP_eq_card_filter,Multiset.filter_singleton]
  rw [cnt,←he] at e; omega
namespace Width
variable (p : Width)
theorem support_cover (F : V) (S : Finset (Fin 9)) (h : ∀ a ∉ S, F a=0) :
    (p.poly F).support.card≤S.card := by
  apply le_trans (b:=(S.image p.site).card) _ Finset.card_image_le
  apply card_le_card (s:= (p.poly F).support) (t:=S.image p.site)
  intro i hi; by_contra nn; rw [mem_support_iff] at hi; apply hi
  unfold poly; rw [finsetSum_coeff]; apply sum_eq_zero; intro a _
  by_cases ha : a∈S
  · have hh : p.site a≠i := fun e => nn (mem_image.mpr ⟨a,ha,e⟩)
    simp [coeff_monomial,hh]
  · simp [h a ha]
theorem support_bounds :
    p.Jpol.support.card≤7 ∧ p.Dpol.support.card≤8 ∧ p.Hpol.support.card≤8 := by
  have hj := p.support_cover (p.inc 1 0) ({1,2,3,4,5,6,7}:Finset (Fin 9)) (by
    intro a ha; fin_cases a <;> simp [inc,coords] at *)
  have hd := p.support_cover (p.inc 0 1) ((Finset.univ : Finset (Fin 9)).erase 4) (by
    intro a ha; have : a=4 := by simpa using ha
    subst a; simp [inc,coords])
  have hh := p.support_cover (p.inc 1 (1/p.B)) ((Finset.univ : Finset (Fin 9)).erase 6) (by
    intro a ha; have : a=6 := by simpa using ha
    subst a; simp [inc,coords,p.ratios_pos.2.1.ne'])
  exact ⟨hj.trans (by decide),hd.trans (by decide),hh.trans (by decide)⟩
end Width
end C186AG
