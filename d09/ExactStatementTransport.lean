module
public import NativeMaterialFidelity

/-! Formal equivalence of the marked sharp theorem propositions. This file does
not import Sharp, assume its conclusion, or prove the archived proposition. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Classical Topology ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option linter.unusedVariables false
namespace D09ExactStatementTransport

abbrev ActualLine := ℤ → Bool

theorem nativeClock_eq (γ u v : ℝ) :
    D09Standalone.C186AJ.kappa γ u v = C186AJ.kappa γ u v := rfl

theorem nativeWindow_eq (a : ℤ) (n : ℕ) :
    (D09Standalone.C186AR.view a n : ActualLine → Fin n → Bool) =
      C186AR.view a n := rfl

theorem nativeReadout_eq {n : ℕ} (P : Measure (Fin n → Bool)) (γ : ℝ) :
    D09Standalone.C186AV.actualObservedWindow P γ =
      C186AV.actualObservedWindow P γ := rfl

theorem nativeCount_eq {n : ℕ} (u v E : ℝ) (x : Fin n → Bool) :
    D09Standalone.C186AO.countLow u v E x = C186AO.countLow u v E x := rfl

def ArchivedMarkedStatement : Prop := ∀
    {b₀ ξ : ℝ} (b0 : 0<b₀) (b1 : b₀<1) (ξ1 : 1≤ξ)
    {bstar : ℝ} (bs : bstar∈Icc (0:ℝ) 1) (star : 0<bstar) (a : ℤ)
    {u v γmax d h : ℝ} (u0 : 0<u) (uv : u<v)
    (g0 : 0≤γmax) (g1 : γmax≤1) (drift : u<(1-γmax)*(u+v)/2) (dp : 0<d)
    (hh : h∈Icc (1:ℝ) 2)
    {N r : ℕ→ℕ} {t γ : ℕ→ℝ} (Ninf : Tendsto N atTop atTop)
    (noise : ∀ᶠ k in atTop,0≤γ k ∧ γ k≤γmax)
    (clock : ∀ᶠ k in atTop,t k=Real.log (N k:ℝ)/(C186AJ.kappa 0 u v))
    (expo : Tendsto (fun k=>Real.log ((N k:ℝ)*Real.exp (-(C186AJ.kappa (γ k) u v)*t k))/Real.log (t k))
      atTop (𝓝 h))
    (rank : Tendsto (fun k=>(r k:ℝ)*Real.log (Real.log (N k:ℝ))/Real.log (N k:ℝ)) atTop (𝓝 d)),
    let P := C186DenseCost.denseMixedMaterial b0 b1 ξ1 bs
    let p := fun k=>(C186AV.actualObservedWindow (P.map (C186AR.view a (N k))) (γ k)).real
      {x | r k≤C186AO.countLow u v (Real.exp (-t k)) x}
    let cost := min d (min (ξ+d*(2-h)) (ξ+2))
    (∀ᶠ k in atTop,0<p k) ∧
    Tendsto (fun k=>-Real.log (p k)/Real.log (N k:ℝ)) atTop (𝓝 cost)

def ProjectedMarkedStatement : Prop := ∀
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
    (rank : Tendsto (fun k=>(r k:ℝ)*Real.log (Real.log (N k:ℝ))/Real.log (N k:ℝ)) atTop (𝓝 d)),
    let P := D09Standalone.C186DenseCost.denseMixedMaterial b0 b1 ξ1 bs
    let p := fun k=>(D09Standalone.C186AV.actualObservedWindow (P.map (D09Standalone.C186AR.view a (N k))) (γ k)).real
      {x | r k≤D09Standalone.C186AO.countLow u v (Real.exp (-t k)) x}
    let cost := min d (min (ξ+d*(2-h)) (ξ+2))
    (∀ᶠ k in atTop,0<p k) ∧
    Tendsto (fun k=>-Real.log (p k)/Real.log (N k:ℝ)) atTop (𝓝 cost)

theorem projected_iff_archived : ProjectedMarkedStatement ↔ ArchivedMarkedStatement := by
  unfold ProjectedMarkedStatement ArchivedMarkedStatement
  simp only [nativeClock_eq, nativeWindow_eq, nativeReadout_eq, nativeCount_eq,
    D09NativeBinding.denseMixedMaterial_eq_original]

#print axioms projected_iff_archived
end D09ExactStatementTransport
end
end
