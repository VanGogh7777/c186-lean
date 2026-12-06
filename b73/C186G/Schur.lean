/- SPDX-License-Identifier: Apache-2.0 -/
module
public import C186T.Cut
public import C186B.Expected

@[expose] public section


noncomputable section
namespace C186G
open Finset Module C186B C186L U8V
/-- Reconstruct a physical vector by the literal inverse matrix applied to its
bidiagonal output, with no information about its spectral coordinates. -/
theorem inverse_rows (h : ℕ→ℝ) (hh : ∀i,h i≠0) {N : ℕ} (x : BoxE N) (i : Fin N) :
    x i=∑j : Fin N,ent h i j*(boxD h N x) j := by
  let y := boxD h N x
  let e := EuclideanSpace.basisFun (Fin N) ℝ
  have eq := e.toBasis.sum_repr y
  have H := congrArg (fun u => (boxB h N u) i) eq
  simp only [map_sum,map_smul] at H
  change ((PiLp.projₗ 2 (fun _ : Fin N => ℝ) i) : BoxE N→ₗ[ℝ]ℝ) (∑j : Fin N, (e.toBasis.repr y j) • (boxB h N (e j))) = _ at H
  simp only [map_sum,map_smul] at H
  change (∑j : Fin N, (e.toBasis.repr y j)*(boxB h N (e j)) i) = (boxB h N (boxD h N x)) i at H
  simp only [e,OrthonormalBasis.coe_toBasis_repr_apply,EuclideanSpace.basisFun_repr,boxB_col,
    physical_inverse h hh] at H
  simpa only [mul_comm] using H.symm

/-- Good columns are dominated by a nonnegative Schur kernel w with both row
and column sums at most 1/2, in units t. The remaining columns can each cost
at most one level, including endpoint equality. -/
theorem count_bad_columns (h : ℕ→ℝ) (hh : ∀i,h i≠0) {N : ℕ} {t : ℝ} (ht : 0<t)
    (w : Fin N→Fin N→ℝ) (w0 : ∀i j,0≤w i j)
    (row : ∀i,(∑j,w i j)≤1/2) (col : ∀j,(∑i,w i j)≤1/2) :
    svCount (boxD h N) t ≤ Fintype.card {j : Fin N // ∃i : Fin N,w i j<t*|ent h i j|} := by
  classical
  let Bad := fun j : Fin N => ∃i : Fin N,w i j<t*|ent h i j|
  let D := boxD h N
  let P : BoxE N→ₗ[ℝ]({j // Bad j}→ℝ) := LinearMap.pi fun j =>
    (PiLp.projₗ 2 (fun _ : Fin N => ℝ) j.1).comp D
  have H := actual_K_upper D t P (by
    intro x hx van
    let y := D x
    have bd (i j : Fin N) :
        2*t^2*x i*(ent h i j*y j)≤w i j*((t*x i)^2+(y j)^2) := by
      by_cases bad : Bad j
      · have zero : y j=0 := congrFun van (⟨j,bad⟩ : Subtype Bad)
        simp only [zero,mul_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,add_zero]
        exact mul_nonneg (w0 ..) (sq_nonneg _)
      · have good : t*|ent h i j|≤w i j := le_of_not_gt (fun fail => bad ⟨i,fail⟩)
        calc 2*t^2*x i*(ent h i j*y j) ≤ |2*t^2*x i*(ent h i j*y j)| := le_abs_self _
             _ = t*|ent h i j| *(2*|t*x i| *|y j|) := by
               simp only [abs_mul,abs_of_pos ht,abs_of_nonneg (sq_nonneg t)]
               norm_num; ring
             _ ≤ w i j*(2*|t*x i| *|y j|) := mul_le_mul_of_nonneg_right good (by positivity)
             _ ≤ _ := by
               apply mul_le_mul_of_nonneg_left _ (w0 ..)
               nlinarith only [sq_nonneg (|t*x i| - |y j|),sq_abs (t*x i),sq_abs (y j)]
    have id (i : Fin N) : (∑j : Fin N,2*t^2*x i*(ent h i j*y j)) = 2*(t*x i)^2 := by
      rw [←mul_sum,←inverse_rows h hh x]; ring
    have eqy : (∑j : Fin N,y j^2)=‖D x‖^2 := box_energy y
    have eqx : (∑i : Fin N,(t*x i)^2)=t^2*‖x‖^2 := by
      simp only [mul_pow,←mul_sum]; rw [←box_energy x]; rfl
    have all := sum_le_sum (s:=univ) (fun i _ => sum_le_sum (s:=univ) (fun j _ => bd i j))
    simp only [id,mul_add,sum_add_distrib] at all
    rw [←mul_sum] at all
    have rsum : (∑i,∑j,w i j*(t*x i)^2) ≤ (1/2)*∑i,(t*x i)^2 := by
      rw [mul_sum]; apply sum_le_sum; intro i _
      rw [←sum_mul]; exact mul_le_mul_of_nonneg_right (row i) (sq_nonneg _)
    have csum : (∑i,∑j,w i j*y j^2) ≤ (1/2)*∑j,y j^2 := by
      rw [sum_comm,mul_sum]; apply sum_le_sum; intro j _
      rw [←sum_mul]; exact mul_le_mul_of_nonneg_right (col j) (sq_nonneg _)
    have res := all.trans (add_le_add rsum csum)
    rw [eqx,eqy] at res
    have pos := mul_pos (sq_pos_of_pos ht) (sq_pos_of_pos (norm_pos_iff.mpr hx))
    nlinarith only [res,pos])
  simpa only [finrank_pi] using H
end C186G
