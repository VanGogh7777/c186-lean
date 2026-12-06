module
public import U8V.V00Base
public import Mathlib.Analysis.InnerProductSpace.SingularValues

@[expose] public section

/-! Frozen evidence: Original / DRE4 true-K transport: actual mathlib singularValues diagonalize the finite linear map norm, with no spectral-coordinate assumptions. -/
noncomputable section
open scoped BigOperators
namespace U8V
open scoped InnerProductSpace
open Module
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
def svFrame (T : E→ₗ[ℝ]F) := T.isSymmetric_adjoint_comp_self.eigenvectorBasis rfl
def svCount (T : E→ₗ[ℝ]F) (t : ℝ) :=
  Fintype.card {i : Fin (finrank ℝ E) // T.singularValues i ≤ t}
theorem frame_norm (T : E→ₗ[ℝ]F) (x : E) :
    energy (fun i=>(svFrame T).repr x i)=‖x‖^2 := by
  unfold energy; have H:=(svFrame T).sum_sq_norm_inner_right x
  simp only [Real.norm_eq_abs,sq_abs] at H
  simpa only [OrthonormalBasis.repr_apply_apply] using H
theorem singular_energy (T : E→ₗ[ℝ]F) (x : E) :
    ‖T x‖^2=(∑i:Fin (finrank ℝ E),T.singularValues i^2*((svFrame T).repr x i)^2) := by
  let B:=svFrame T
  let A:= (T.adjoint ∘ₗ T)
  have h0 : inner ℝ x (A x)=‖T x‖^2 := by
    change inner ℝ x (T.adjoint (T x))=_
    rw [T.adjoint_inner_right,real_inner_self_eq_norm_sq]
  calc
    _ = ∑i,inner ℝ x (B i)*inner ℝ (B i) (A x) := h0.symm.trans (B.sum_inner_mul_inner x (A x)).symm
    _ = _ := by
      apply Finset.sum_congr rfl; intro i _
      rw [real_inner_comm (B i) x,←B.repr_apply_apply x i,←B.repr_apply_apply (A x) i]
      have diag : B.repr (A x) i=T.singularValues i^2*B.repr x i := by
        rw [T.sq_singularValues_fin rfl i]
        exact T.isSymmetric_adjoint_comp_self.eigenvectorBasis_apply_self_apply rfl x i
      rw [diag]; change _=T.singularValues i^2*(B.repr x i)^2;ring
#print axioms frame_norm
#print axioms singular_energy
end U8V
