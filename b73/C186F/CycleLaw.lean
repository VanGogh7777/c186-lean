/- SPDX-License-Identifier: Apache-2.0 -/
module
public import C186F.Cramer
public import C186F.NoiseModes
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

namespace C186F
open Finset
/-- Pad states 0=no pad, 1=zero pad, 2=one pad. -/
noncomputable def padP (j : Fin 3) : ℝ := if j=0 then 1/((2:ℕ):ℝ) else 1/((4:ℕ):ℝ)
def padU (a b : ℝ) (j : Fin 3) : ℝ := if j=0 then 0 else if j=1 then a else -b
noncomputable def cycleP (q : Cube 12 → ℝ) (r : ℝ) (c : Cube 12 × Fin 3) := refreshed r q c.1 * padP c.2
noncomputable def wordU (a b : ℝ) (w : Cube 12) := a*(12-w.card:ℕ)-b*w.card
noncomputable def cycleU (a b : ℝ) (c : Cube 12 × Fin 3) := wordU a b c.1 + padU a b c.2
noncomputable def cycleF (q : Cube 12 → ℝ) (r a b : ℝ) := mgf (cycleP q r) (cycleU a b)
theorem cycle_law {q : Cube 12 → ℝ} (hq : law q) {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) : law (cycleP q r) := by
  have h := refreshed_law hq r h0 h1
  refine ⟨fun c => mul_nonneg (h.1 _) (by unfold padP; split <;> norm_num),?_⟩
  unfold cycleP; rw [Fintype.sum_prod_type]; simp_rw [←mul_sum]; norm_num [Fin.sum_univ_three,padP,h.2]
theorem fair_count {q : Cube 12 → ℝ} (h : completeMatch 5 q (uniform 12)) : ∑ w,q w*(w.card:ℝ)=6 := by
  have H := (factorial_of_all (complete_to_all h) (r:=1) (by decide)).trans (flat_factorials 1)
  rw [push_payoff q (fun k => (k:ℝ))]
  norm_num [factorialMoment,flat,Nat.choose,sum_range_succ] at H
  simpa only [sum_range_succ,sum_range_zero,zero_add,mul_zero,mul_one,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using H
theorem cycle_mean {q : Cube 12 → ℝ} {a b r : ℝ} (hq : law q) (hf : completeMatch 5 q (uniform 12)) (h0 : 0 ≤ r) (h1 : r ≤ 1) :
    ∑ c, cycleP q r c * cycleU a b c = (25/4)*(a-b) := by
  let v := refreshed r q
  have hv : ∑ w,v w=1 := (refreshed_law hq r h0 h1).2
  have hk : ∑ w, v w*(w.card:ℝ)=6 := fair_count (refresh_fair r hf)
  unfold cycleP cycleU; rw [Fintype.sum_prod_type]
  calc (∑ w : Cube 12, ∑ j : Fin 3, refreshed r q w * padP j*(wordU a b w+padU a b j)) =
      ∑ w : Cube 12, ((12*a+(a-b)/4)*v w-(a+b)*(v w*(w.card:ℝ))) := by
        apply sum_congr rfl; intro w _; norm_num [v,padP,padU,Fin.sum_univ_three,wordU,Nat.cast_sub (card_le w)]; ring
    _ = _ := by rw [sum_sub_distrib,←mul_sum,←mul_sum,hv,hk]; ring
theorem push_zero {n : ℕ} (q : Cube n → ℝ) : push q 0 = q ∅ := by simp [push,layer,powersetCard_zero]
theorem primary_empty {q : Cube 12 → ℝ} {δ : ℝ} (hd : 0 < δ) (hq : primaryLaw δ q) : 0 < q ∅ := by
  obtain ⟨t,s,hf,hr⟩ := (word_face hd hq.1).mp hq.2
  have H := hr 0 (by decide); rw [push_zero,row] at H
  have hn := mul_nonneg hd.le (dir_signs hf).1; norm_num [flat] at H; linarith
theorem refreshed_empty {q : Cube 12 → ℝ} {r : ℝ} (hq : law q) (hp : 0 < q ∅) (h0 : 0 ≤ r) (h1 : r ≤ 1) : 0 < refreshed r q ∅ := by
  have h : 0 < channel r (∅ : Cube 12) ∅ := by
    norm_num [channel,productWeight,prOne]; exact pow_pos (by linarith) _
  unfold refreshed
  exact (mul_pos hp h).trans_le (single_le_sum (f:=fun w => q w*channel r w ∅) (fun i _ => mul_nonneg (hq.1 i) (channel_nonnegative r h0 h1 _ _)) (mem_univ ∅))
theorem positive_cycle_root {q : Cube 12 → ℝ} {δ a b r : ℝ} (hd : 0 < δ) (hq : primaryLaw δ q)
    (ha : 0 < a) (hb : a < b) (h0 : 0 ≤ r) (h1 : r ≤ 1) : ∃! z, C186X.Crossing (cycleF q r a b) z := by
  have h := cycle_law hq.1.1 h0 h1
  apply mgf_crossing h.1 h.2 (j:=(∅,0))
  · rw [cycle_mean hq.1.1 hq.1.2.1 h0 h1]; linarith
  · exact mul_pos (refreshed_empty hq.1.1 (primary_empty hd hq) h0 h1) (by norm_num [padP])
  · unfold cycleU wordU padU; norm_num; linarith
end C186F
