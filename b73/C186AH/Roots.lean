/- SPDX-License-Identifier: Apache-2.0 -/
module
import Mathlib.Analysis.Convex.Slope
public import C186AH.Transform

@[expose] public section

noncomputable section
namespace C186AH
open Finset C186X C186F
theorem has_root {p : C186AG.Width} {q : Cube p.n → ℝ} {δ a b r : ℝ} (hd : 0<δ) (hq : p.Primary δ q)
    (ha : 0<a) (hb : a<b) (h0 : 0≤r) (h1 : r≤1) : ∃! z, C186X.Crossing (psi q r a b) z := by
  obtain ⟨hp,hu⟩ := atom hd hq ha h0 h1 (b:=b)
  have hl := weight_law hq.1.1 h0 h1
  apply mgf_crossing hl.1 hl.2 _ hp hu
  rw [drift (by dsimp [C186AG.Width.n,C186AG.Width.R]; omega) hq.1.1 hq.1.2.1 h0 h1]
  exact mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr hb)
theorem root_is {p : C186AG.Width} {q : Cube p.n → ℝ} {δ a b r : ℝ} (hd : 0<δ) (hq : p.Primary δ q)
    (ha : 0<a) (hb : a<b) (h0 : 0≤r) (h1 : r≤1) : Crossing (psi q r a b) (root q r a b) := by
  have hh := (has_root hd hq ha hb h0 h1).exists; rw [root,dite_eq_left hh]; exact hh.choose_spec
theorem root_test {p : C186AG.Width} {q : Cube p.n → ℝ} {δ a b r : ℝ} (hd : 0<δ) (hq : p.Primary δ q)
    (ha : 0<a) (hb : a<b) (h0 : 0≤r) (h1 : r≤1) {z : ℝ} (hz : 0<z) :
    (psi q r a b z < 1 ↔ z < root q r a b) ∧ (1 < psi q r a b z ↔ root q r a b < z) := by
  have H := root_is hd hq ha hb h0 h1
  obtain ⟨pos,hi⟩ := atom hd hq ha h0 h1 (b:=b)
  have Law := weight_law hq.1.1 h0 h1
  have cv := mgf_convex Law.1 pos hi
  have f0 : psi q r a b 0=1 := by unfold psi mgf; simpa using Law.2
  have above (h : root q r a b < z) : 1 < psi q r a b z := by
    have G := cv.secant_strict_mono_aux1 (Set.mem_univ (0:ℝ)) (Set.mem_univ z) H.1 h
    change (z-0)*psi q r a b (root q r a b) < (z-root q r a b)*psi q r a b 0 +
      (root q r a b-0)*psi q r a b z at G
    rw [H.2.1,f0] at G
    by_contra! hl; nlinarith [mul_le_mul_of_nonneg_left hl H.1.le]
  rcases lt_trichotomy z (root q r a b) with h|h|h
  · have hh := H.2.2 z hz h; exact ⟨iff_of_true hh h,iff_of_false (not_lt_of_ge hh.le) (not_lt_of_ge h.le)⟩
  · rw [h,H.2.1]; simp
  · have hh := above h; exact ⟨iff_of_false (not_lt_of_ge hh.le) (not_lt_of_ge h.le),iff_of_true hh h⟩
theorem upward {p : C186AG.Width} {q : Cube p.n → ℝ} {δ a b r : ℝ} (hd : 0<δ) (hq : p.Primary δ q)
    (ha : 0<a) (hb : a<b) (h0 : 0≤r) (h1 : r≤1) : 0<deriv (psi q r a b) (root q r a b) := by
  obtain ⟨hp,hu⟩ := atom hd hq ha h0 h1 (b:=b)
  have hl := weight_law hq.1.1 h0 h1
  have hc := root_is hd hq ha hb h0 h1
  have dh := mgf_hasDeriv (weight q r) (gain a b) (root q r a b)
  have sl := (mgf_convex hl.1 hp hu).slope_lt_of_hasDerivAt (Set.mem_univ 0) (Set.mem_univ _) hc.1 dh
  have f0 : mgf (weight q r) (gain a b) 0=1 := by simpa [mgf] using hl.2
  have fe : mgf (weight q r) (gain a b) (root q r a b)=1 := hc.2.1
  rw [slope_def_field,f0,fe] at sl
  simpa [psi,dh.deriv] using sl

end C186AH
