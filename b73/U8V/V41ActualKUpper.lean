/- SPDX-License-Identifier: Apache-2.0 -/
module
public import U8V.V40ActualKLower

@[expose] public section

/-! Frozen evidence: DRE3/4 one-codimension pivot method: every strictly coercive zero-pivot sector bounds the number of actual singular values ≤ t by the dimension of the retained measurements. -/
noncomputable section
open scoped BigOperators
namespace U8V
open Module
variable {E F W : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [AddCommGroup W] [Module ℝ W] [Module.Finite ℝ W]
def zeroExtend {I : Type*} (p : I→Prop) [DecidablePred p] :
    ((Subtype p)→ℝ)→ₗ[ℝ](I→ℝ) where
  toFun z i:=if h:p i then z ⟨i,h⟩ else 0
  map_add' x y:=by funext i; by_cases h:p i <;> simp [h]
  map_smul' c x:=by funext i; by_cases h:p i <;> simp [h]
theorem actual_K_upper (T : E→ₗ[ℝ]F) (t : ℝ) (P : E→ₗ[ℝ]W)
    (coercive : ∀x,x≠0 → P x=0 → t^2*‖x‖^2<‖T x‖^2) :
    svCount T t≤finrank ℝ W := by
  classical
  let p:=fun i:Fin (finrank ℝ E)=>T.singularValues i≤t
  let B:=svFrame T
  let U:=WithLp.linearEquiv 2 ℝ (Fin (finrank ℝ E)→ℝ)
  let J:= B.repr.symm.toLinearEquiv.toLinearMap.comp (U.symm.toLinearMap.comp (zeroExtend p))
  have fj (z : Subtype p→ℝ) (i : Fin (finrank ℝ E)) :
      B.repr (J z) i=if h:p i then z ⟨i,h⟩ else 0 := by
    change B.repr (B.repr.symm (U.symm (zeroExtend p z))) i=_
    rw [LinearIsometryEquiv.apply_symm_apply];rfl
  have sh (z : Subtype p→ℝ) : ‖T (J z)‖^2≤t^2*‖J z‖^2 := by
    rw [singular_energy,←frame_norm T (J z)]
    apply pure_low_energy (I:=Fin (finrank ℝ E)) _ _ _ (fun i=>T.singularValues_nonneg i)
    intro i hi; rw [show (svFrame T).repr (J z) i=_ from fj z i, dite_eq_right (not_le_of_gt hi)]
  have inj : Function.Injective (P.comp J) := by
    apply LinearMap.ker_eq_bot.mp; apply LinearMap.ker_eq_bot'.mpr
    intro z hz
    have j0 : J z=0 := by
      by_contra hn
      exact (not_lt_of_ge (sh z)) (coercive (J z) hn hz)
    funext i
    have e:=fj z i.1
    rw [j0,map_zero,dite_eq_left i.2] at e
    exact e.symm
  simpa only [finrank_pi,svCount,p] using LinearMap.finrank_le_finrank_of_injective (f:=P.comp J) inj
end U8V
