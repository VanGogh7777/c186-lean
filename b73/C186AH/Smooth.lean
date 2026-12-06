/- SPDX-License-Identifier: Apache-2.0 -/
module
public import C186AH.Competition
public import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
public import Mathlib.Analysis.Calculus.ContDiff.RCLike

@[expose] public section
noncomputable section
namespace C186AH
open C186F Filter
open scoped Topology
theorem smooth_score {n : ℕ} (Q : Cube n → ℝ) (a b : ℝ) :
    ContDiff ℝ 1 (fun u : ℝ×ℝ => psi Q u.1 a b u.2) := by
  simp_rw [physical_transform_all]; unfold transform b0 b1; fun_prop
theorem single_level {W : C186AG.Width} {Q : Cube W.n → ℝ} {δ a b r z : ℝ}
    (hd : 0<δ) (H : W.Primary δ Q) (ha : 0<a) (hb : a<b) (h0 : 0≤r) (h1 : r≤1)
    (hz : 0<z) (e : psi Q r a b z=1) : z=root Q r a b := by
  have t := root_test hd H ha hb h0 h1 hz
  rcases lt_trichotomy z (root Q r a b) with h|h|h
  · linarith only [t.1.mpr h,e]
  · exact h
  · linarith only [t.2.mpr h,e]

theorem inv_scalar (L : ℝ →L[ℝ] ℝ) (h : L 1≠0) : L.IsInvertible := by
  let M := (L 1)⁻¹ • ContinuousLinearMap.id ℝ ℝ
  have a : ∀ x:ℝ,L x=x*L 1 := fun x => by simpa using L.map_smul x 1
  apply ContinuousLinearMap.IsInvertible.of_inverse (g:=M) <;> apply ContinuousLinearMap.ext_ring
  · change L ((L 1)⁻¹*1)=1; rw [mul_one,a]; field_simp
  · change (L 1)⁻¹*(L 1)=1; field_simp

theorem root_diff {W : C186AG.Width} {Q : Cube W.n → ℝ} {δ a b r : ℝ}
    (hd : 0<δ) (H : W.Primary δ Q) (ha : 0<a) (hb : a<b) (h0 : 0<r) (h1 : r<1) :
    DifferentiableAt ℝ (fun s => root Q s a b) r := by
  let z := root Q r a b
  let F := fun u : ℝ×ℝ => psi Q u.1 a b u.2
  let L := fderiv ℝ F (r,z)
  have h : HasStrictFDerivAt F L (r,z) := (smooth_score Q a b).hasStrictFDerivAt (by decide)
  let A := L ∘L ContinuousLinearMap.inr ℝ ℝ ℝ
  have d : HasFDerivAt (psi Q r a b) A z := h.hasFDerivAt.comp z (hasFDerivAt_prodMk_right r z)
  have up := upward hd H ha hb h0.le h1.le
  have inv : A.IsInvertible := inv_scalar A (by rw [←d.hasDerivAt.deriv]; exact up.ne')
  let g := h.implicitFunctionOfProdDomain inv
  have eql := h.eventually_apply_implicitFunctionOfProdDomain inv
  have tend := h.tendsto_implicitFunctionOfProdDomain inv
  have Z := root_is hd H ha hb h0.le h1.le
  have eqg : (fun s => root Q s a b) =ᶠ[𝓝 r] g := by
    filter_upwards [eql,tend.eventually (lt_mem_nhds Z.1),lt_mem_nhds h0,gt_mem_nhds h1] with s hs hpos hs0 hs1
    exact (single_level hd H ha hb hs0.le hs1.le hpos (hs.trans Z.2.1)).symm
  exact (h.hasStrictFDerivAt_implicitFunctionOfProdDomain inv).differentiableAt.congr_of_eventuallyEq eqg
end C186AH
