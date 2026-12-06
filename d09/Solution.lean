module
public import ModelPreview
public import ExactStatementTransport
import C186Converse.Sharp

/-! Transfer the original checked sharp fixed-Q* theorem through exact
equality of the physical law and its marked observed proposition. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Classical Topology ENNReal
namespace D09Standalone.C186Converse

theorem native_qstar_sharp_spectral_log_cost
    {b₀ ξ : ℝ} (b0 : 0<b₀) (b1 : b₀<1) (ξ1 : 1≤ξ)
    {bstar : ℝ} (bs : bstar∈Icc (0:ℝ) 1) (star : 0<bstar) (a : ℤ)
    {u v γmax d h : ℝ} (u0 : 0<u) (uv : u<v)
    (g0 : 0≤γmax) (g1 : γmax≤1) (drift : u<(1-γmax)*(u+v)/2) (dp : 0<d)
    (hh : h∈Icc (1:ℝ) 2)
    {N r : ℕ→ℕ} {t γ : ℕ→ℝ} (Ninf : Tendsto N atTop atTop)
    (noise : ∀ᶠ k in atTop,0≤γ k ∧ γ k≤γmax)
    (clock : ∀ᶠ k in atTop,t k=Real.log (N k:ℝ)/(D09Standalone.C186AJ.kappa 0 u v))
    (expo : Tendsto (fun k=>Real.log ((N k:ℝ)*Real.exp (-(D09Standalone.C186AJ.kappa (γ k) u v)*t k))/Real.log (t k))
      atTop (𝓝 h))
    (rank : Tendsto (fun k=>(r k:ℝ)*Real.log (Real.log (N k:ℝ))/Real.log (N k:ℝ)) atTop (𝓝 d)) :
    let P := D09Standalone.C186DenseCost.denseMixedMaterial b0 b1 ξ1 bs
    let p := fun k=>(D09Standalone.C186AV.actualObservedWindow (P.map (D09Standalone.C186AR.view a (N k))) (γ k)).real
      {x | r k≤D09Standalone.C186AO.countLow u v (Real.exp (-t k)) x}
    let cost := min d (min (ξ+d*(2-h)) (ξ+2))
    (∀ᶠ k in atTop,0<p k) ∧
    Tendsto (fun k=>-Real.log (p k)/Real.log (N k:ℝ)) atTop (𝓝 cost) := by
  have native : D09ExactStatementTransport.ArchivedMarkedStatement :=
    @_root_.C186Converse.native_qstar_sharp_spectral_log_cost
  have projected : D09ExactStatementTransport.ProjectedMarkedStatement :=
    D09ExactStatementTransport.projected_iff_archived.mpr native
  exact @projected b₀ ξ b0 b1 ξ1 bstar bs star a u v γmax d h u0 uv g0 g1 drift dp hh
    N r t γ Ninf noise clock expo rank

end D09Standalone.C186Converse
end
end
