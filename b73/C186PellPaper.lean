/- SPDX-License-Identifier: Apache-2.0 -/
module
public import C186AI.PhysicalScaling

@[expose] public section

noncomputable section

namespace C186PellPaper
open C186AG C186AH C186F C186AI Filter Set
open scoped Topology

/-- Full fixed-contrast physical Pell conclusion at the selected profile root. -/
def PellOutcome {a b : ℝ} (w : ℕ → Width) (δ : ℕ → ℝ) (τ : ℝ) : Prop :=
    ∃ (β : ℝ) (S V : (i:ℕ)→Cube (w i).n→ℝ) (r : ℕ→ℝ) (C : ℝ),
      C186X.Crossing (M a b) β ∧ 0≤C ∧ (∀ i,(w i).Primary (δ i) (S i) ∧ (w i).Primary (δ i) (V i)) ∧
      (∀ i, (∀ k≤(w i).n, push (S i) k=(w i).row (δ i) 0 0 k) ∧
          (let T := (w i).T ((w i).stock/δ i); ∀ k≤(w i).n, push (V i) k=(w i).row (δ i) T (T/(w i).B) k)) ∧
      (∀ᶠ i in atTop, transverse (p:=w i) a b (r i) (S i) (V i) ∧
        |r i-τ/(((2:ℕ):ℝ)*nu a b β*(w i).J)|≤C/(w i).J^2 ∧
        ∀ (s : ℝ) (ss : s∈Ioc 0 1) (Q) (H : (w i).Primary (δ i) Q),
            Observed H s a b (root Q s a b) ss.1.le ss.2 ∧
            Tendsto (fun T : ℝ => -Real.log (expectedIDS Q s a b (Real.exp (-T)))/T) atTop (𝓝 (root Q s a b)) ∧
            min (root (S i) s a b) (root (V i) s a b)≤root Q s a b) ∧
      ∀ ℓ : ℝ, 0≤ℓ →
        Tendsto (fun i=> ((w i).J*(((w i).n:ℝ)+1/((2:ℕ):ℝ))*deriv (M a b) β/(δ i*(w i).T ((w i).stock/δ i)))*
           (root (S i) (ℓ/(w i).J) a b-root (V i) (ℓ/(w i).J) a b)) atTop (𝓝 (L (((2:ℕ):ℝ)*(ℓ*nu a b β))))
end C186PellPaper

namespace C186PellPaperProof
open C186AG C186AI C186PellPaper Filter Set
open scoped Topology

/-- Fixed-contrast Pell switch and signed scaled gap, with the profile root characterized intrinsically. -/
theorem fixed_contrast_scaling {a b : ℝ} (ha : 0 < a) (hb : a < b)
    (w : ℕ → Width) (g : Tendsto (fun i => (w i).j) atTop atTop) (δ : ℕ → ℝ)
    (hd : ∀ i, 0 < δ i) (hc : ∀ i, δ i < (w i).cap) :
    ∃ τ : ℝ, (τ ∈ Ioo lo hi ∧ L τ = 0) ∧
      (∀ u : ℝ, u ∈ Ioo lo hi ∧ L u = 0 → u = τ) ∧
      PellOutcome (a := a) (b := b) w δ τ := by
  refine ⟨tau, tau_spec, ?_, ?_⟩
  · obtain ⟨v, hv, huv⟩ := simple_root
    intro u hu
    exact (huv u hu).trans (huv tau tau_spec).symm
  · exact C186AI.fixed_contrast_scaling ha hb w g δ hd hc

end C186PellPaperProof
