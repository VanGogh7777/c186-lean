/- SPDX-License-Identifier: Apache-2.0 -/
module
import Mathlib.Tactic.Linarith
public import C186X.Face

@[expose] public section

namespace C186X
noncomputable def headT (b : ℝ) := min (33/70) ((b-81/125)*(275/252))
theorem head_bounds {b : ℝ} (hb : 81/125 ≤ b) :
    0≤headT b ∧ headT b≤33/70 ∧ headT b≤(b-81/125)*(275/252) :=
  ⟨le_min (by norm_num) (mul_nonneg (by linarith) (by norm_num)),min_le_left _ _,min_le_right _ _⟩
theorem head_positive {b : ℝ} (hb : 81/125 < b) : 0<headT b :=
  lt_min (by norm_num) (mul_pos (by linarith) (by norm_num))
theorem rising_feasible {b t : ℝ} (hb : 81/125≤b) (ht : 0≤t) (hT : t≤headT b) :
    Face b t (14/99*t) := by
  obtain ⟨_,h1,h2⟩ := head_bounds hb
  unfold Face rho; rw [abs_of_nonneg (mul_nonneg (by norm_num) ht)]
  refine ⟨ht,?_,?_,?_,?_,?_⟩ <;> linarith
theorem below_rise {b t s : ℝ} (h : Face b t s) : s≤14/99*t := by
  obtain ⟨_,_,hs,_,_,_⟩ := h; linarith [le_abs_self s]
theorem after_apex {b t s : ℝ} (h : Face b t s) (ht : headT b<t) : s<14/99*headT b := by
  obtain ⟨_,h3,_,_,_,h5⟩ := h; unfold rho at h5
  rcases le_total (33/70 : ℝ) ((b-81/125)*(275/252)) with h|h
  · rw [headT,min_eq_left h] at *; linarith [le_abs_self s]
  · rw [headT,min_eq_right h] at *; linarith [le_abs_self s]
theorem clipping_threshold {δ : ℝ} (hδ : 0<δ) :
    headT ((24/4096)/δ)=33/70 ↔ δ≤25/4608 := by
  unfold headT; rw [min_eq_left_iff]
  constructor
  · intro h; have h' : (81/125)+(33/70)*(252/275) ≤ (24/4096)/δ := by linarith
    have H := (le_div_iff₀ hδ).mp h'; linarith
  · intro h; have H : (81/125+(33/70)*(252/275))*δ ≤ 24/4096 := by linarith
    have H' := (le_div_iff₀ hδ).mpr H; linarith
theorem calibrated_head :
    headT ((24/4096)/(1/512))=33/70 ∧
    (14/99 : ℝ)*(33/70)=1/15 ∧ (1/2048:ℝ)+(4/15)*(1/512)=31/30720 := by
  norm_num [headT,min_def]
end C186X
