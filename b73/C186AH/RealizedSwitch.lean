/- SPDX-License-Identifier: Apache-2.0 -/
module
public import C186AH.Switch
public import C186AH.QuenchedExponent

@[expose] public section
noncomputable section
namespace C186AH
open C186F Set Filter MeasureTheory
open scoped Topology
/-- The energy exponent from the equilibrium material is defined by its nested-box limit first. -/
def Observed {W : C186AG.Width} {δ : ℝ} {Q : Cube W.n → ℝ} (H : W.Primary δ Q)
    (r a b z : ℝ) (h0 : 0≤r) (h1 : r≤1) : Prop :=
  ∀ᵐ ω ∂C186Q.seqLaw (weight_law H.1.1 h0 h1), ∀init:List ℝ, init.length≤W.n+1 →
    Tendsto (fun T : ℝ => -Real.log (sampleIDS (W:=W) a b init ω (Real.exp (-T)))/T) atTop (𝓝 z)
theorem realizes {W : C186AG.Width} {δ r a b : ℝ} {Q : Cube W.n → ℝ} (hd : 0<δ)
    (H : W.Primary δ Q) (ha : 0<a) (hb : a<b) (h0 : 0≤r) (h1 : r≤1) :
    Observed H r a b (root Q r a b) h0 h1 := quenched_exponent hd H ha hb h0 h1
end C186AH
