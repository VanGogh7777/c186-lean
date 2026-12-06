module
public import C186AJ.Stationary

@[expose] public section

noncomputable section
namespace C186AJ
open MeasureTheory Filter
open scoped Topology
/-- Uniform in the entire two-sided stationary law (no assumption of independence,
ergodicity, or mixing on the latent coordinates). The hidden drift is the least
conditional drift of the independently refreshed increments, not the bulk drift. -/
theorem stationary_upper {γ a b p : ℝ} (h0 : 0≤γ) (h1 : γ≤1) (ha : 0<a) (hb : a<b)
    (drift : a<(1-γ)*(a+b)/2) (hp : 0<p) (hk : p<kappa γ a b) :
    ∃ C : ℝ, 0<C ∧ ∀ (μ : Measure Field) [IsProbabilityMeasure μ], Stationary μ →
      ∀ E : ℝ, 0<E → 0≤ idos μ γ a b E ∧ idos μ γ a b E≤C*E^p := by
  obtain ⟨C,hC,H⟩ := frozen_upper h0 h1 ha hb drift hp hk
  refine ⟨C,hC,?_⟩; intro μ inst st E hE
  have lim := idos_limit μ st h0 h1 a b hE.le
  refine ⟨ge_of_tendsto lim (Eventually.of_forall fun n=>
      div_nonneg (annealed_nonneg μ h0 h1 a b n E) (Nat.cast_nonneg n)),?_⟩
  apply le_of_tendsto lim
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  apply (div_le_iff₀ (by exact_mod_cast hn : 0<(n:ℝ))).mpr
  have hi := draw_integrable μ γ n (obs a b n E)
  have hh := integral_mono hi (integrable_const (C*E^p*n)) (fun y=>H (origin y) n E hE)
  simp only [integral_const,probReal_univ,one_smul] at hh; exact hh
end C186AJ
