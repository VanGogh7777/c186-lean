/- SPDX-License-Identifier: Apache-2.0 -/
module
public import C186AH.Roots
public import C186L.Tilt

@[expose] public section

noncomputable section
namespace C186AH
open Finset C186F C186L
variable {W : C186AG.Width}
theorem drifts {Q : Cube W.n → ℝ} {δ a b r : ℝ} (hd : 0<δ) (hQ : W.Primary δ Q)
    (ha : 0<a) (hab : a<b) (h0 : 0≤r) (h1 : r≤1) :
    let P := weight Q r
    let u := gain (n:=W.n) a b
    let z := root Q r a b
    law (tilt P u z) ∧ 0<mean (tilt P u z) u ∧ mean P u<0 := by
  let P := weight Q r; let u := gain (n:=W.n) a b; let z := root Q r a b
  have hh := root_is hd hQ ha hab h0 h1
  have lawP := weight_law hQ.1.1 h0 h1
  have e : mgf P u z=1 := hh.2.1
  refine ⟨⟨fun x => mul_nonneg (lawP.1 x) (Real.exp_pos _).le,e⟩,?_,?_⟩
  · have d := upward hd hQ ha hab h0 h1
    change 0<deriv (mgf P u) z at d; rw [(mgf_hasDeriv P u z).deriv] at d
    convert d using 1; unfold mean tilt mgf; apply sum_congr rfl; intro k _; ring
  · change (∑c,weight Q r c*gain a b c)<0
    rw [drift (by dsimp [C186AG.Width.n,C186AG.Width.R]; omega) hQ.1.1 hQ.1.2.1 h0 h1]
    exact mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr hab)

end C186AH
