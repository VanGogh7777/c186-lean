/- SPDX-License-Identifier: Apache-2.0 -/
module
public import C186X.Optimizer

@[expose] public section

namespace C186X
theorem tilt_envelope {b t s x : ℝ} (h : Face b t s) (hx : 0<x) (h1 : x<1) :
    pgf t s x ≤ max (pgf 0 0 x) (pgf (headT b) (14/99*headT b) x) := by
  obtain ⟨hj,hB⟩ := component_signs hx h1
  rcases lt_trichotomy (edge x) 0 with hn|hz|hp
  · exact (symmetric_wins h hB hn).1.trans (le_max_left _ _)
  · exact (tie_edge h hj hB hz).1.trans (le_max_left _ _)
  · exact (skew_wins h hj hB hp).1.trans (le_max_right _ _)
noncomputable def factor (bg scale tilt : ℝ → ℝ) (t s q : ℝ) := bg q+scale q*pgf t s (tilt q)
/-- A reported first positive crossing. Convexity or stochastic realization is not an axiom here. -/
def Crossing (F : ℝ → ℝ) (z : ℝ) : Prop := 0<z ∧ F z=1 ∧ ∀ q, 0<q → q<z → F q<1
theorem root_floor {bg scale tilt : ℝ → ℝ} {b t s z zS zV : ℝ}
    (hf : Face b t s) (hx : 0<tilt z) (hx' : tilt z<1) (hm : 0≤scale z)
    (hz : Crossing (factor bg scale tilt t s) z)
    (hs : Crossing (factor bg scale tilt 0 0) zS)
    (hv : Crossing (factor bg scale tilt (headT b) (14/99*headT b)) zV) :
    min zS zV ≤ z := by
  by_contra! hl
  have a := hs.2.2 z hz.1 (lt_of_lt_of_le hl (min_le_left _ _))
  have c := hv.2.2 z hz.1 (lt_of_lt_of_le hl (min_le_right _ _))
  have E := tilt_envelope hf hx hx'
  have H := hz.2.1
  unfold factor at a c H
  rcases le_total (pgf 0 0 (tilt z)) (pgf (headT b) (14/99*headT b) (tilt z)) with h|h
  · rw [max_eq_right h] at E; linarith [mul_le_mul_of_nonneg_left E hm]
  · rw [max_eq_left h] at E; linarith [mul_le_mul_of_nonneg_left E hm]
/-- Under named positive-crossing hypotheses for every admissible law the minimum is attained
by one of the two fixed vertices, even though the maximizing tilt may vary with q. -/
theorem root_min_attained {bg scale tilt : ℝ → ℝ} {b : ℝ} (hb : 81/125≤b)
    (root : ℝ → ℝ → ℝ) (hc : ∀ t s, Face b t s → Crossing (factor bg scale tilt t s) (root t s))
    (hx : ∀ q, 0<q → 0<tilt q ∧ tilt q<1) (hm : ∀ q,0<q → 0≤scale q) :
    ∃ t s, Face b t s ∧ root t s=min (root 0 0) (root (headT b) (14/99*headT b)) ∧
      ∀ a c, Face b a c → root t s≤root a c := by
  have z0 : Face b 0 0 := by simpa using rising_feasible hb (le_refl (0:ℝ)) (head_bounds hb).1
  have zV := rising_feasible hb (head_bounds hb).1 (le_refl (headT b))
  have H a c (hf : Face b a c) := root_floor hf (hx _ (hc a c hf).1).1 (hx _ (hc a c hf).1).2
    (hm _ (hc a c hf).1) (hc a c hf) (hc 0 0 z0) (hc _ _ zV)
  rcases le_total (root 0 0) (root (headT b) (14/99*headT b)) with h|h
  · rw [min_eq_left h] at *; exact ⟨0,0,z0,rfl,H⟩
  · rw [min_eq_right h] at *; exact ⟨_,_,zV,rfl,H⟩
end C186X
