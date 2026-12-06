module
public import C186AK.QuarticNoiseBound

@[expose] public section

/-! Variance-sensitive Bernoulli-readout concentration, with the
denominator v+d rather than a bounded-score Hoeffding loss. -/
noncomputable section
namespace C186AK
open Finset C186F
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
variable {J W : Type*} [Fintype J] [Fintype W] [DecidableEq J]

def productWeight (p : J→W→ℝ) (x : J→W) : ℝ := ∏ j,p j (x j)
def productMean (p : J→W→ℝ) (f : (J→W)→ℝ) : ℝ := ∑ x,productWeight p x*f x

theorem product_nonneg (p : J→W→ℝ) (hp : ∀ j,law (p j)) (x : J→W) :
    0≤productWeight p x := Finset.prod_nonneg (fun j _=>(hp j).1 (x j))

theorem product_norm (p : J→W→ℝ) (hp : ∀ j,law (p j)) :
    (∑ x,productWeight p x)=1 := by
  unfold productWeight
  rw [←Fintype.prod_sum p]
  simp [fun j => (hp j).2]

theorem product_factor (p : J→W→ℝ) (f : J→W→ℝ) :
    productMean p (fun x=>∏ j,f j (x j))=∏ j,∑ w,p j w*f j w := by
  let a (j : J) (w : W) := p j w*f j w
  unfold productMean productWeight
  simp_rw [←Finset.prod_mul_distrib]
  exact (Fintype.prod_sum a).symm

theorem exponential_quadratic {x : ℝ} (hx : |x|≤1) : Real.exp x≤1+x+x^2 := by
  have h := (abs_le.mp (Real.exp_bound hx (n:=2) (by decide))).2
  norm_num [Finset.sum_range_succ,sq_abs] at h
  nlinarith only [h,sq_nonneg x]

theorem centered_mgf (p : W→ℝ) (hp : law p) (z : W→ℝ) (zero : (∑ w,p w*z w)=0)
    {v τ : ℝ} (_v0 : 0≤v) (var : (∑ w,p w*z w^2)≤v) (ht : 0≤τ) (ht' : τ≤1/2)
    (bound : ∀ w, |z w|≤2) :
    (∑ w,p w*Real.exp (τ*z w))≤Real.exp (τ^2*v) := by
  have step (w : W) : Real.exp (τ*z w)≤1+τ*z w+(τ*z w)^2 := by
    apply exponential_quadratic
    rw [abs_mul,abs_of_nonneg ht]
    have t := mul_le_mul_of_nonneg_left (bound w) ht
    linarith
  calc
    _ ≤ ∑ w,p w*(1+τ*z w+(τ*z w)^2) := Finset.sum_le_sum fun w _ =>
      mul_le_mul_of_nonneg_left (step w) (hp.1 w)
    _ = 1+τ^2*(∑ w,p w*z w^2) := by
      have eq (w : W) : p w*(1+τ*z w+(τ*z w)^2) = p w+τ*(p w*z w)+τ^2*(p w*z w^2) := by ring
      simp only [eq,Finset.sum_add_distrib,←Finset.mul_sum,hp.2,zero,mul_zero,add_zero]
    _ ≤ 1+τ^2*v := add_le_add_right (mul_le_mul_of_nonneg_left var (sq_nonneg τ)) 1
    _ ≤ _ := by simpa [add_comm] using (Real.add_one_le_exp (τ^2*v))

open Classical in
theorem independent_upper_tail (p : J→W→ℝ) (hp : ∀ j,law (p j)) (z : J→W→ℝ)
    {v d : ℝ} (v0 : 0≤v) (d0 : 0<d)
    (zero : ∀ j, (∑ w,p j w*z j w)=0)
    (var : ∀ j, (∑ w,p j w*(z j w)^2)≤v) (bound : ∀ j w,|z j w|≤2) :
    productMean p (fun x => if (Fintype.card J:ℝ)*d≤∑ j,z j (x j) then 1 else 0)≤
      Real.exp (-(Fintype.card J:ℝ)*d^2/(4*(v+d))) := by
  let n : ℝ := Fintype.card J
  let τ := d/(2*(v+d))
  have vd : 0<v+d := by linarith
  have t0 : 0≤τ := div_nonneg d0.le (by positivity)
  have t1 : τ≤1/2 := (div_le_iff₀ (by positivity : 0<2*(v+d))).mpr (by linarith)
  have n0 : 0≤n := by positivity
  let mg (j : J) (w : W) := Real.exp (τ*z j w)
  unfold productMean
  calc
    _ ≤ ∑ x:J→W,productWeight p x*(Real.exp (-τ*(n*d))*(∏ j,mg j (x j))) := by
      apply Finset.sum_le_sum;intro x _
      apply mul_le_mul_of_nonneg_left _ (product_nonneg p hp x)
      have e : Real.exp (-τ*(n*d))*(∏ j,mg j (x j))=Real.exp (τ*((∑ j,z j (x j))-n*d)) := by
        unfold mg
        rw [←Real.exp_sum,←Real.exp_add,←Finset.mul_sum]
        congr 1;ring
      rw [e]
      change (if n*d≤∑ j,z j (x j) then 1 else 0)≤_
      split
      · rename_i H
        exact Real.one_le_exp_iff.mpr (mul_nonneg t0 (sub_nonneg.mpr H))
      · exact (Real.exp_pos _).le
    _ = Real.exp (-τ*(n*d))*(∏ j,∑ w,p j w*mg j w) := by
      have ex := product_factor p mg
      unfold productMean at ex
      rw [←ex,Finset.mul_sum]
      apply Finset.sum_congr rfl;intro x _;ring
    _ ≤ Real.exp (-τ*(n*d))*(∏ _ : J,Real.exp (τ^2*v)) := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      exact Finset.prod_le_prod₀ (fun j _ => Finset.sum_nonneg (fun w _ =>
        mul_nonneg ((hp j).1 w) (Real.exp_pos _).le))
        (fun j _ => centered_mgf (p j) (hp j) (z j) (zero j) v0 (var j) t0 t1 (bound j))
    _ = Real.exp (-τ*(n*d)+n*(τ^2*v)) := by
      rw [←Real.exp_sum,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,←Real.exp_add]
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      change -τ*(n*d)+n*(τ^2*v)≤ -n*d^2/(4*(v+d))
      have e : -τ*(n*d)+n*(τ^2*v) - (-n*d^2/(4*(v+d))) =
          -(n*d^3)/(4*(v+d)^2) := by dsimp only [τ];field_simp [vd.ne'];ring
      have h : -(n*d^3)/(4*(v+d)^2)≤0 := div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by positivity)
      linarith

open Classical in
theorem independent_lower_tail (p : J→W→ℝ) (hp : ∀ j,law (p j)) (z : J→W→ℝ)
    {v d : ℝ} (v0 : 0≤v) (d0 : 0<d)
    (zero : ∀ j,(∑ w,p j w*z j w)=0)
    (var : ∀ j,(∑ w,p j w*(z j w)^2)≤v) (bound : ∀ j w,|z j w|≤2) :
    productMean p (fun x => if (∑ j,z j (x j))≤-(Fintype.card J:ℝ)*d then 1 else 0)≤
      Real.exp (-(Fintype.card J:ℝ)*d^2/(4*(v+d))) := by
  have h := independent_upper_tail p hp (fun j w => -z j w) v0 d0
    (fun j => by simp only [mul_neg,Finset.sum_neg_distrib,zero j,neg_zero])
    (fun j => by simpa using var j) (fun j w => by simpa using bound j w)
  convert h using 2
  funext x
  rw [Finset.sum_neg_distrib]
  have e : (Fintype.card J:ℝ)*d≤-(∑ j,z j (x j)) ↔ (∑ j,z j (x j))≤-(Fintype.card J:ℝ)*d := by
    rw [neg_mul];constructor <;> intro h <;> linarith only [h]
  simp [e]

end C186AK
