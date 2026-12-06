/- SPDX-License-Identifier: Apache-2.0 -/
module
public import C186T.Stationary
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.ProbabilityMassFunction.Basic

@[expose] public section


noncomputable section
namespace C186Q
open C186B C186F Finset MeasureTheory
open scoped ENNReal

/-- The actual infinite iid law on the finite alphabet, not a postulated
probability estimate on spectral statistics. -/
def pmass {A : Type*} [Fintype A] {P : A→ℝ} (hP : law P) : PMF A :=
  ⟨fun c=>ENNReal.ofReal (P c), by
    have h := hasSum_fintype (fun c=>ENNReal.ofReal (P c))
    rwa [←ENNReal.ofReal_sum_of_nonneg (fun c _=>hP.1 c),hP.2,ENNReal.ofReal_one] at h⟩

variable {A : Type*} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
def seqLaw {P : A→ℝ} (hP : law P) : Measure (ℕ→A) :=
  Measure.infinitePi (fun _:ℕ => (pmass hP).toMeasure)

def word {n : ℕ} (ω : ℕ→A) : Fin n→A := fun i=>ω i
def cyl {n : ℕ} (w : Fin n→A) : Set (ℕ→A) := {ω | word ω=w}

theorem cylinder_mass {P : A→ℝ} (hP : law P) {n : ℕ} (w : Fin n→A) :
    seqLaw hP (cyl w)=ENNReal.ofReal (∏i,P (w i)) := by
  classical
  let S := fun j:ℕ => if h:j<n then ({w ⟨j,h⟩}:Set A) else Set.univ
  have he : cyl w=Set.pi (range n : Set ℕ) S := by
    ext ω; constructor
    · intro h j hj
      have hj' : j<n := mem_range.mp hj
      change ω j ∈ S j
      simpa [S,word,hj'] using congrFun (show word ω=w from h) ⟨j,hj'⟩
    · intro h; funext i
      have H := h i (mem_range.mpr i.isLt)
      simpa [word,S,i.isLt] using H
  rw [he,seqLaw,Measure.infinitePi_pi]
  · rw [←Fin.prod_univ_eq_prod_range (fun j=>(pmass hP).toMeasure (S j)),ENNReal.ofReal_prod_of_nonneg (fun i _=>hP.1 _)]
    apply prod_congr rfl; intro i _
    rw [show S i={w i} by simp [S,i.isLt],PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    rfl
  · intro j _; dsimp [S]; split <;> simp

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem iid_vector (P : A→ℝ) (n : ℕ) (F : List A→ℝ) :
    iid P n F=∑w:Fin n→A,(∏i,P (w i))*F (List.ofFn w) := by
  classical
  induction n generalizing F with
  | zero => simp [iid]
  | succ n ih =>
    let E := Fin.consEquiv (fun _:Fin (n+1)=>A)
    rw [←Equiv.sum_comp E, Fintype.sum_prod_type]
    simp only [iid,ih,mul_sum]
    apply sum_congr rfl; intro i _
    apply sum_congr rfl; intro w _
    change P i*((∏j,P (w j))*F (i::List.ofFn w)) =
      (∏j,P (Fin.cons (α:=fun _:Fin (n+1)=>A) i w j))*F (List.ofFn (Fin.cons (α:=fun _:Fin (n+1)=>A) i w))
    rw [Fin.prod_univ_succ,List.ofFn_succ]; simp [mul_assoc]

/-- Finite sample probabilities of arbitrary cylinder events are dominated
by their explicit iid sums. Only the upper inequality is needed below. -/
theorem cylinder_event {P : A→ℝ} (hP : law P) (n : ℕ) (B : List A→Prop) [DecidablePred B] :
    seqLaw hP {ω | B (List.ofFn (word (n:=n) ω))} ≤
    ENNReal.ofReal (iid P n (fun cs=>if B cs then 1 else 0)) := by
  classical
  let S := fun w:Fin n→A => if B (List.ofFn w) then cyl w else ∅
  have h : {ω | B (List.ofFn (word (n:=n) ω))} ⊆ ⋃w,S w := by
    intro ω hω; apply Set.mem_iUnion.mpr; refine ⟨word ω,?_⟩
    change B (List.ofFn (word (n:=n) ω)) at hω
    simp only [S,ite_eq_left hω]; rfl
  apply (measure_mono h).trans
  apply (measure_iUnion_fintype_le _ _).trans
  rw [iid_vector,ENNReal.ofReal_sum_of_nonneg]
  · apply sum_le_sum; intro w _
    by_cases b : B (List.ofFn w)
    · simp only [S,ite_eq_left b,mul_one,cylinder_mass]
      exact le_rfl
    · simp [S,b]
  · intro w _; apply mul_nonneg (prod_nonneg (fun i _=>hP.1 _)); split <;> norm_num
end C186Q
