module
public import C186Intensity.Endpoint

@[expose] public section

/-! Literal observable, all-subinterval latent discrepancy, and exact
statement of the original two-root conditional middle-label bound. -/
noncomputable section
namespace C186Intensity
open Classical Finset C186F C186AL C186AO C186Pivot

def spin (b : Bool) : ℝ := if b then -1 else 1

def siteSpin {N : ℕ} (y : Fin N→Bool) (i : ℕ) : ℝ :=
  if h : i<N then spin (y ⟨i,h⟩) else 0

def discrepancySamples {N : ℕ} (y : Fin N→Bool) : Finset ℝ :=
  (Finset.univ : Finset (Fin (N+1)×Fin (N+1))).image
    (fun q=>|(∑ i∈Ico q.1.val q.2.val,siteSpin y i)|)

theorem samples_nonempty {N : ℕ} (y : Fin N→Bool) :
    (discrepancySamples y).Nonempty := by unfold discrepancySamples; exact univ_nonempty.image _

/-- The maximum absolute latent spin sum over every contiguous subinterval
of the actual three-bin support, including the empty interval. -/
def discrepancy {N : ℕ} (y : Fin N→Bool) : ℝ :=
  (discrepancySamples y).max' (samples_nonempty y)

/-- The exact fair-root multiplier under the actual one-site refresh. -/
def contrast (u v β : ℝ) : ℝ := (Real.exp (u*β)-Real.exp (-v*β))/2

def nativeLabelProb {N : ℕ} (γ u v t : ℝ) (y : Fin N→Bool) (w : ℕ→ℝ) (b k : ℕ) : ℝ :=
  ex (C186AK.kernel γ y)
    (fun x=>indicator (labelFires (diagonal u v x) (Real.exp (-t)) w (b,k)))

def NativeLabelSpec (u v Γ w₀ : ℝ) : Prop :=
    ∃ C>0,∀ {N : ℕ} (y : Fin N→Bool) {γ : ℝ},0≤γ → γ≤Γ →
      ∀ (t : ℝ) (w : ℕ→ℝ) (b k : ℕ) (fit : b*2^k+3*2^k≤N),w₀≤w k →
      nativeLabelProb γ u v t y w b k ≤ C*((2:ℕ)^k:ℝ)*
        min (Real.exp (-C186AJ.kappa γ u v*t))
          (Real.exp (-C186AJ.kappa 0 u v*t+contrast u v (C186AJ.kappa 0 u v)*γ*discrepancy (view fit y)))

end C186Intensity
