module
public import U8V.V00Base

@[expose] public section

/-! Frozen evidence: Original and CRITIC2 mode certificates: disjoint-support superpositions retain per-vector energy bounds by an exact finite Gram identity. -/
noncomputable section
open scoped BigOperators
namespace U8V
theorem gram_energy {I X : Type*} [Fintype I] [DecidableEq I] [Fintype X]
    (v : I → X → ℝ) (c : I → ℝ) (h : ∀i j,i≠j → (∑x,v i x*v j x)=0) :
    energy (fun x => ∑i,c i*v i x) = ∑i,c i^2*energy (v i) := by
  unfold energy
  calc
    _ = ∑i,∑j,(c i*c j)*∑x,v i x*v j x := by
      simp only [sq,Finset.sum_mul,Finset.mul_sum]
      rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro i _
      rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro j _
      apply Finset.sum_congr rfl; intro x _; ring
    _ = _ := by
      apply Finset.sum_congr rfl; intro i _
      rw [Finset.sum_eq_single i]; · simp [sq]
      · intro j _ hji; simp [h i j (Ne.symm hji)]
      · simp
theorem disjoint_gram_zero {X : Type*} [Fintype X] (x y : X → ℝ)
    (h : ∀i,x i=0 ∨ y i=0) : (∑i,x i*y i)=0 := by
  apply Finset.sum_eq_zero; intro i _; rcases h i with u|u <;> simp [u]
#print axioms gram_energy
#print axioms disjoint_gram_zero
end U8V
