/- SPDX-License-Identifier: Apache-2.0 -/
module
public import U8V.V41ActualKUpper
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section


/-! Spectral counting for an actual inverse pair. A clipped diagonal estimate
uses only the real spectral frame of the input operator (no assumed reciprocal
eigenvalue enumeration). Restrict the exponent here to the promised 0<q≤1. -/
noncomputable section
namespace C186B
open Finset Module U8V
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

abbrev SI (E : Type*) [AddCommGroup E] [Module ℝ E] := Fin (finrank ℝ E)
abbrev high (B : E→ₗ[ℝ]E) (t : ℝ) := {i : SI E // 1 ≤ t*B.singularValues i}

/-- Inclusivity at the energy endpoint is essential: strict coercivity remains
on the complementary inverse singular coordinates. -/
theorem actual_count_le_inv_high (D B : E→ₗ[ℝ]E) (left : ∀x,B (D x)=x)
    {t : ℝ} (ht : 0<t) : svCount D t ≤ Fintype.card (high B t) := by
  classical
  let I := high B t
  let C := svFrame B
  let P : E→ₗ[ℝ](I→ℝ) := LinearMap.pi fun i =>
    (PiLp.projₗ 2 (fun _ : SI E => ℝ) i.1).comp (C.repr.toLinearEquiv.toLinearMap.comp D)
  have H := actual_K_upper D t P (by
    intro x hx hPx
    let y := D x
    let c := fun i : SI E => C.repr y i
    let s := fun i : SI E => B.singularValues i
    have hy : y≠0 := by intro h; apply hx; rw [←left x]; change B y=0; rw [h,map_zero]
    have existsNZ : ∃i,c i≠0 := by
      by_contra! hz
      apply hy; apply C.repr.injective; ext i
      simpa [c] using hz i
    have hzero (i : SI E) (hi : 1≤t*s i) : c i=0 :=
      congrFun hPx (⟨i,hi⟩ : I)
    have gap (i : SI E) (hi : c i≠0) : 0 < 1-(t*s i)^2 := by
      have hi' : t*s i<1 := lt_of_not_ge (fun h => hi (hzero i h))
      have hi0 := mul_nonneg ht.le (B.singularValues_nonneg i)
      have : 0 < (1-t*s i)*(1+t*s i) := mul_pos (by linarith) (by dsimp [s] at *; linarith)
      nlinarith
    obtain ⟨i,hi⟩ := existsNZ
    have pos := sum_pos' (s:=univ) (f:=fun i : SI E => (1-(t*s i)^2)*c i^2)
      (by intro k _; by_cases hk : c k=0
          · simp [hk]
          · exact mul_nonneg (gap k hk).le (sq_nonneg _))
      ⟨i,mem_univ i,mul_pos (gap i hi) (sq_pos_of_ne_zero hi)⟩
    have eq : (∑i,(1-(t*s i)^2)*c i^2)=(∑i,c i^2)-t^2*(∑i,s i^2*c i^2) := by
      rw [mul_sum,←sum_sub_distrib]; apply sum_congr rfl; intro k _; ring
    rw [eq] at pos
    have Hx := singular_energy B y
    have Hy := frame_norm B y
    change ‖B y‖^2 = (∑i,s i^2*c i^2) at Hx
    change (∑i,c i^2)=‖y‖^2 at Hy
    rw [show B y=x from left x] at Hx
    change t^2*‖x‖^2<‖y‖^2
    linarith only [Hx,Hy,pos,show t^2*‖x‖^2=t^2*(∑i,s i^2*c i^2) by rw [Hx]])
  simpa only [finrank_pi,I] using H

/-- An elementary clipped column estimate. For a column with every t|a_i|≤1,
use t²|a_i|²≤(t|a_i|)^q termwise; otherwise one large entry pays for the
whole unit of spectral weight. -/
theorem clipped_column {J : Type*} [Fintype J] (a : J→ℝ) {t q m : ℝ}
    (ht : 0<t) (hq : 0<q) (hq1 : q≤1) (h1 : m≤1)
    (h2 : m≤t^2*∑i,a i^2) : m≤t^q*∑i,|a i|^q := by
  classical
  rw [mul_sum]
  by_cases small : ∀i,t*|a i|≤1
  · apply h2.trans; rw [mul_sum]
    apply sum_le_sum; intro i _
    have hz := mul_nonneg ht.le (abs_nonneg (a i))
    have H := Real.rpow_le_rpow_of_exponent_ge' hz (small i) hq.le (show q≤(2:ℝ) by linarith)
    simpa [Real.rpow_two,mul_pow,Real.mul_rpow ht.le (abs_nonneg _),sq_abs] using H
  · push Not at small
    obtain ⟨i,hi⟩ := small
    have H := Real.one_le_rpow hi.le hq.le
    rw [Real.mul_rpow ht.le (abs_nonneg _)] at H
    exact (h1.trans H).trans (single_le_sum (f:=fun k => t^q*|a k|^q)
      (fun k _ => mul_nonneg (Real.rpow_nonneg ht.le _) (Real.rpow_nonneg (abs_nonneg _) _)) (mem_univ i))

/-- Literal physical singular-value count is bounded by the inverse-entry
fractional moments measured in any fixed orthonormal coordinate basis. -/
theorem count_le_entries {J : Type*} [Fintype J] (e : OrthonormalBasis J ℝ E)
    (D B : E→ₗ[ℝ]E) (left : ∀x,B (D x)=x) {t q : ℝ} (ht : 0<t) (hq : 0<q) (hq1 : q≤1) :
    (svCount D t:ℝ) ≤ t^q * ∑j,∑i,|(e.repr (B (e j))) i|^q := by
  classical
  let C := svFrame B
  let w := fun (k : SI E) (j : J) => ((C.repr (e j)) k)^2
  let S := univ.filter (fun k : SI E => 1≤t*B.singularValues k)
  have wk (k : SI E) : (∑j,w k j)=1 := by
    have H := e.sum_sq_norm_inner_right (C k)
    simpa only [w,OrthonormalBasis.repr_apply_apply,Real.norm_eq_abs,sq_abs,
      real_inner_comm (C k),C.norm_eq_one,one_pow] using H
  have wj (j : J) : (∑k,w k j)=1 := by
    have H := frame_norm B (e j)
    simpa only [w,C,energy,e.norm_eq_one,one_pow] using H
  have hcnt : (svCount D t:ℝ)≤S.card := by
    have HH := actual_count_le_inv_high D B left ht
    simpa only [high,Fintype.card_subtype,S] using (show (svCount D t:ℝ)≤(Fintype.card (high B t):ℝ) by exact_mod_cast HH)
  have mass (j : J) : ∑k∈S,w k j ≤ t^q*∑i,|(e.repr (B (e j))) i|^q := by
    apply clipped_column _ ht hq hq1
    · rw [←wj j]; exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
    · have normEq : (∑i,(e.repr (B (e j)) i)^2)=‖B (e j)‖^2 := by
        simpa only [OrthonormalBasis.repr_apply_apply,Real.norm_eq_abs,sq_abs] using e.sum_sq_norm_inner_right (B (e j))
      rw [normEq,singular_energy,mul_sum]
      calc (∑k∈S,w k j) ≤ ∑k∈S,t^2*(B.singularValues k^2*w k j) := by
             apply sum_le_sum; intro k hk
             have hh := (mem_filter.mp hk).2
             have hs := sq_le_sq' (by linarith : -(t*B.singularValues k)≤1) hh
             have hh' := mul_le_mul_of_nonneg_right hs (sq_nonneg (C.repr (e j) k))
             dsimp [w]; nlinarith only [hh']
           _ ≤ ∑k : SI E,t^2*(B.singularValues k^2*w k j) :=
             sum_le_sum_of_subset_of_nonneg (subset_univ _) fun k _ _ => mul_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  calc _ ≤ (S.card:ℝ) := hcnt
       _ = ∑k∈S,∑j,w k j := by simp [wk]
       _ = ∑j,∑k∈S,w k j := sum_comm
       _ ≤ ∑j,t^q*∑i,|(e.repr (B (e j))) i|^q := sum_le_sum (fun j _ => mass j)
       _ = _ := (mul_sum ..).symm

end C186B
