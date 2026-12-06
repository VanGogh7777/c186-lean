/- SPDX-License-Identifier: Apache-2.0 -/
module
public import C186AG.Representation

@[expose] public section
namespace C186AG.Width
open Finset C186F
variable (p : Width)
theorem zero_attains : admissible p.n 5 0 (uniform p.n) ∧ p.pure (uniform p.n)=2/(2:ℝ)^p.n := by
  have base : reduced p.n 5 0 (flat p.n) := by
    refine ⟨⟨fun i _ => by unfold flat; positivity,?_⟩,fun _ _ => rfl,?_⟩
    · unfold flat; simp only [div_eq_mul_inv,←sum_mul,←Nat.cast_sum,Nat.sum_range_choose,Nat.cast_pow,Nat.cast_ofNat]; field_simp
    · simp [countTV]
  refine ⟨flat_is_uniform p.n ▸ lift_feasible base,?_⟩
  rw [p.pure_push,uniform_push _ _ (Nat.zero_le _),uniform_push _ _ le_rfl]
  simp [flat]; ring
theorem saturated_cap_row {q : Cube p.n → ℝ} (H : admissible p.n 5 p.cap q)
    (he : p.pure q=2/(2:ℝ)^p.n+p.c*p.cap) : ∀ i ≤ p.n, push q i=p.row p.cap 0 0 i := by
  obtain ⟨t,s,hs,hh⟩ := (p.global_face p.cap_pos H).mp he
  have e : p.stock/p.cap=p.rho := by unfold cap; field_simp [p.stock_pos.ne',p.weights.2.1.ne']
  rw [e] at hs; obtain ⟨rfl,rfl⟩ := p.at_cap hs; exact hh
noncomputable def clip := p.stock/(p.rho+(p.h+p.C/p.B)*(p.B*p.baseS))
theorem clip_inside : 0<p.clip ∧ p.clip<p.cap := by
  have ep := mul_pos p.slope_pos (mul_pos p.ratios_pos.2.1 p.hidden_caps.1)
  have hden := add_pos p.weights.2.1 ep
  exact ⟨div_pos p.stock_pos hden,div_lt_div_of_pos_left p.stock_pos p.weights.2.1 (lt_add_of_pos_right _ ep)⟩
theorem clipped_iff {δ : ℝ} (hd : 0<δ) : p.T (p.stock/δ)=p.B*p.baseS ↔ δ≤p.clip := by
  unfold T clip; rw [min_eq_left_iff,le_div_iff₀ p.slope_pos]
  have ep := mul_pos p.slope_pos (mul_pos p.ratios_pos.2.1 p.hidden_caps.1)
  rw [le_div_iff₀ (add_pos p.weights.2.1 ep)]
  constructor
  · intro h; have f : p.rho+(p.h+p.C/p.B)*(p.B*p.baseS)≤p.stock/δ := by linarith only [h]
    linarith only [(le_div_iff₀ hd).mp f]
  · intro h
    have f : p.rho+(p.h+p.C/p.B)*(p.B*p.baseS)≤p.stock/δ := (le_div_iff₀ hd).mpr (by linarith only [h])
    linarith only [f]
end C186AG.Width
