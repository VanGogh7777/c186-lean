/- SPDX-License-Identifier: Apache-2.0 -/
module
public import C186F.RootTests
public import C186AG.GlobalTilt

@[expose] public section

noncomputable section
namespace C186AH
open Finset C186F
abbrev Mark (n : ℕ) := Cube n × Fin 3
def weight {n : ℕ} (Q : Cube n → ℝ) (r : ℝ) (c : Mark n) := refreshed r Q c.1 * padP c.2
def wordGain {n : ℕ} (a b : ℝ) (w : Cube n) := a*(n-w.card:ℕ)-b*w.card
def gain {n : ℕ} (a b : ℝ) (c : Mark n) := wordGain a b c.1 + padU a b c.2
def psi {n : ℕ} (q : Cube n → ℝ) (r a b : ℝ) := mgf (weight q r) (gain a b)

theorem weight_law {n : ℕ} {Q : Cube n → ℝ} (hq : law Q) {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) : law (weight Q r) := by
  have h := refreshed_law hq r h0 h1
  refine ⟨fun c => mul_nonneg (h.1 _) (by unfold padP; split <;> norm_num),?_⟩
  have padNorm : (∑ j : Fin 3, padP j)=1 := by
    rw [Fin.sum_univ_three]
    norm_num [padP]
  change (∑ c : Cube n × Fin 3, refreshed r Q c.1 * padP c.2)=1
  calc
    _ = ∑ v : Cube n, ∑ j : Fin 3, refreshed r Q v * padP j := by
      rw [Fintype.sum_prod_type]
    _ = ∑ v : Cube n, refreshed r Q v := Finset.sum_congr rfl (fun v _ =>
      ((Finset.mul_sum (s := Finset.univ) (f := padP) (a := refreshed r Q v)).symm.trans
        ((congrArg (fun x => refreshed r Q v * x) padNorm).trans (mul_one (refreshed r Q v)))))
    _ = 1 := h.2

theorem fairK {n : ℕ} {Q : Cube n → ℝ} (hn : 0<n) (h : completeMatch 5 Q (uniform n)) :
    ∑ w,Q w*(w.card:ℝ)=(n:ℝ)/2 := by
  have H := (factorial_of_all (complete_to_all h) (r:=1) (by decide)).trans (flat_factorials 1)
  rw [push_payoff Q (fun k => (k:ℝ))]
  simp only [factorialMoment,Nat.choose_one_right] at H
  rw [H]
  have e : (∑ i ∈ range (n+1), (i:ℝ)*(n.choose i:ℝ))=n*(2:ℝ)^(n-1) := by exact_mod_cast Nat.sum_range_mul_choose n
  have powe : (2:ℝ)^n=2*2^(n-1) := by
    conv_lhs => rw [←Nat.sub_add_cancel hn,pow_succ]
    ring
  simp only [flat]
  calc _ = (∑ i ∈ range (n+1), (i:ℝ)*(n.choose i:ℝ))/(2:ℝ)^n := by
             rw [div_eq_mul_inv,sum_mul]; apply sum_congr rfl; intro i _; ring
       _ = _ := by rw [e,powe]; field_simp

theorem drift {n : ℕ} {Q : Cube n → ℝ} {a b r : ℝ} (hn : 0<n) (hq : law Q) (hf : completeMatch 5 Q (uniform n))
    (h0 : 0 ≤ r) (h1 : r ≤ 1) : ∑ c, weight Q r c * gain a b c = ((n:ℝ)/2+1/4)*(a-b) := by
  let v := refreshed r Q
  have hv : ∑ w,v w=1 := (refreshed_law hq r h0 h1).2
  have hk : ∑ w,v w*(w.card:ℝ)=(n:ℝ)/2 := fairK hn (refresh_fair r hf)
  unfold weight gain; rw [Fintype.sum_prod_type]
  calc (∑ w : Cube n, ∑ j : Fin 3, refreshed r Q w * padP j*(wordGain a b w+padU a b j)) =
      ∑ w : Cube n, ((n*a+(a-b)/4)*v w-(a+b)*(v w*(w.card:ℝ))) := by
        apply sum_congr rfl; intro w _; norm_num [v,padP,padU,Fin.sum_univ_three,wordGain,Nat.cast_sub (card_le w)]; ring
    _ = _ := by rw [sum_sub_distrib,←mul_sum,←mul_sum,hv,hk]; ring

theorem edge_mass {p : C186AG.Width} {Q : Cube p.n → ℝ} {δ : ℝ} (hd : 0<δ) (hq : p.Primary δ Q) : 0<Q ∅ := by
  obtain ⟨t,s,hf,hr⟩ := (p.global_face hd hq.1).mp hq.2
  have H := hr (p.site 0) (p.site_bound 0)
  simp only [C186AG.Width.row,p.spread_site] at H
  change push Q 0=flat p.n 0+δ*p.coords t s 0 at H
  rw [push_zero] at H
  rw [H]; exact add_pos_of_pos_of_nonneg (by unfold flat; simp) (mul_nonneg hd.le (p.coord_signs hf).1)

theorem atom {p : C186AG.Width} {Q : Cube p.n → ℝ} {δ r a b : ℝ} (hd : 0<δ) (hq : p.Primary δ Q)
    (ha : 0<a) (h0 : 0≤r) (h1 : r≤1) : 0<weight Q r (∅,0) ∧ 0<gain a b ((∅,0) : Mark p.n) := by
  have hh : 0<channel r (∅ : Cube p.n) ∅ := by
    norm_num [channel,productWeight,prOne]; exact pow_pos (by linarith) _
  have ee := (mul_pos (edge_mass hd hq) hh).trans_le (single_le_sum (f:=fun w => Q w*channel r w ∅)
    (fun i _ => mul_nonneg (hq.1.1.1 i) (channel_nonnegative r h0 h1 _ _)) (mem_univ ∅))
  refine ⟨mul_pos ee (by norm_num [padP]),?_⟩
  simp only [gain,wordGain,card_empty,Nat.sub_zero,Nat.cast_zero,mul_zero,sub_zero,padU,ite_true,add_zero]
  exact mul_pos ha (by dsimp [C186AG.Width.n,C186AG.Width.R]; positivity)
end C186AH
