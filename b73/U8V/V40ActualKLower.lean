/- SPDX-License-Identifier: Apache-2.0 -/
module
public import U8V.V38StrictCoordinateGap
public import U8V.V39SingularEnergy
public import Mathlib.LinearAlgebra.Dimension.Constructions

@[expose] public section

/-! Frozen evidence: Original / Critic2: every injective trial space satisfying the residual Rayleigh bound forces at least its dimension many actual singular values ≤ t. -/
noncomputable section
open scoped BigOperators
namespace U8V
open Module
variable {E F V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [AddCommGroup V] [Module ℝ V]
theorem actual_K_lower (T : E→ₗ[ℝ]F) (t : ℝ) (ht : 0≤t) (J : V→ₗ[ℝ]E)
    (hJ : Function.Injective J) (trial : ∀v,‖T (J v)‖^2≤t^2*‖J v‖^2) :
    finrank ℝ V≤svCount T t := by
  classical
  let I:={i : Fin (finrank ℝ E) // T.singularValues i ≤ t}
  let B:=svFrame T
  let P : V→ₗ[ℝ](I→ℝ) := LinearMap.pi fun i=>
    (PiLp.projₗ 2 (fun _ : Fin (finrank ℝ E)=>ℝ) i.1).comp (B.repr.toLinearEquiv.toLinearMap.comp J)
  have inj : Function.Injective P := by
    apply LinearMap.ker_eq_bot.mp; apply LinearMap.ker_eq_bot'.mpr
    intro v hz
    have h := trial v
    rw [singular_energy,←frame_norm T (J v)] at h
    have allz := no_low_coordinates (fun i : Fin (finrank ℝ E)=>T.singularValues i)
        (fun i=>B.repr (J v) i) t ht h
        (fun i hi=>congrFun hz (⟨i,hi⟩ : I))
    apply hJ; rw [map_zero]; apply B.repr.injective; rw [map_zero]
    ext i; exact allz i
  simpa only [finrank_pi,svCount,I] using LinearMap.finrank_le_finrank_of_injective (f:=P) inj
end U8V
