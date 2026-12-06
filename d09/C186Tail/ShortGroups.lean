module
public import C186Tail.Groups
public import C186Tail.ShortSection
import Mathlib.Probability.Moments.SubGaussian

@[expose] public section

/-! Conditional concentration of complete same-color contiguous
groups in the original padded count. The neighbors within a group need
not, and generally do not, have independent label events. -/
noncomputable section
namespace C186Tail
open Classical Finset MeasureTheory ProbabilityTheory C186AT C186Environment C186Intensity C186Pivot
open scoped ENNReal C186AR C186AS
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3400000

section
variable {b₀ bstar ξ : ℝ} (b0 : 0<b₀) (b1 : b₀<1)
  (bs : bstar∈Set.Icc (0:ℝ) 1) (hξ : 0≤ξ)

def meshError (k q : ℕ) (t : ℝ) : ℝ :=
  (meshTypes (labelWidth k) q).card * (3*(labelWidth k:ℝ)) /
    ((labelWidth k:ℝ)/Real.log t-2*(q:ℝ))^2

include bs hξ in
theorem frozen_group_mean {D N k j g q : ℕ} {a : ℤ} {m : MaskGrid b0 b1 ξ}
    {t : ℝ} (off : m∉nativeLongMaskEvent b0 b1 D a (4*N)) (gc : (j+1)*g≤labelCount N k)
    (hk : k∈scales N) (qt : 0<q) (lt : 0<Real.log t)
    (gap : 0<(labelWidth k:ℝ)/Real.log t-2*(q:ℝ)) :
    ∫ w,groupFraction a k g j t (oldFill b0 b1 D m w) ∂fillMu b0 b1 (ξ:=ξ) ≤ meshError k q t := by
  let μ := fillMu b0 b1 (ξ:=ξ)
  let : IsProbabilityMeasure μ := by dsimp [μ]; infer_instance
  let F := oldFill b0 b1 D m
  let A := groupLabels g j
  let p (b : ℕ) := {w : FrozenFill b0 b1 ξ | (labelWidth k:ℝ)/Real.log t <
    discrepancy (localWord a b k (F w))}
  have MF : Measurable F := by
    let H := native_full_frozen_chart b0 b1 bs hξ
    exact (material_cut_measurable b0 b1 ξ D false).comp
      (H.measurable.comp (measurable_const.prodMk measurable_id))
  have MP (b : ℕ) : MeasurableSet (p b) := by
    have h : Measurable (fun z : Fin (3*labelWidth k)→Bool=>discrepancy z) :=
      measurable_of_finite _
    exact measurableSet_lt measurable_const
      (h.comp ((C186AR.view_measurable _ _).comp MF))
  have meas_eq (b : ℕ) (hb : b∈A) :
      p b={w | b∈badLabels a N k t (F w)} := by
    ext w
    unfold p
    change _ < discrepancy (localWord a b k (F w)) ↔ _
    simp only [badLabels,Finset.mem_filter,group_labels_fit gc hb,true_and,Set.mem_ofPred_eq]
  let cut (b : ℕ) := (p b).indicator (fun _ : FrozenFill b0 b1 ξ=>(1:ℝ))
  have ci (b : ℕ) : Integrable (cut b) μ := (integrable_const _).indicator (MP b)
  have co (b : ℕ) : ∫ w,cut b w ∂μ=μ.real (p b) := by
    unfold cut
    rw [integral_indicator (MP b),setIntegral_const]; simp
  have eval (w : FrozenFill b0 b1 ξ) :
      groupFraction a k g j t (F w)=(∑ b∈A,cut b w)/(g:ℝ) := by
    unfold groupFraction
    congr 1
    push_cast [Finset.card_eq_sum_ones]
    unfold cut A
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro b _
    rw [Set.indicator_apply]
    unfold p
    simp only [Set.mem_ofPred_eq,labelWidth,Nat.cast_pow,Nat.cast_ofNat]
  change (∫ w,groupFraction a k g j t (F w) ∂μ)≤_
  simp_rw [eval]
  rw [integral_div,integral_finsetSum _ (fun b _=>ci b)]
  simp_rw [co]
  by_cases gz : g=0
  · rw [gz,Nat.cast_zero,div_zero]
    unfold meshError
    positivity
  have GP : (0:ℝ)<g := by exact_mod_cast Nat.pos_of_ne_zero gz
  apply (div_le_iff₀ GP).2
  calc
    _ ≤ ∑ _b∈A,meshError k q t := by
      apply Finset.sum_le_sum
      intro b hb
      rw [meas_eq b hb]
      exact native_off_contact_one_label b0 b1 bs hξ off (group_labels_fit gc hb) hk qt lt gap
    _ = _ := by
      have ac : A.card=g := by
        dsimp [A]
        rw [groupLabels,Nat.card_Ico,Nat.succ_mul,Nat.add_sub_cancel_left]
      simp [Finset.sum_const,nsmul_eq_mul,ac,mul_comm]

include bs hξ in
/-- Hoeffding applies to exactly the full native color class with true
physical gaps; the emitted word in any one group can be dependent. -/
theorem frozen_native_color_tail {D N k g q : ℕ} {a : ℤ} {m : MaskGrid b0 b1 ξ}
    {t A : ℝ} {I : Type*} [Fintype I] [Nonempty I] (j : I→ℕ) (ji : Function.Injective j)
    (off : m∉nativeLongMaskEvent b0 b1 D a (4*N)) (D0 : 0<D)
    (g2 : 2≤g) (distance : D≤(g-2)*labelWidth k)
    (fits : ∀ i,(j i+1)*g≤labelCount N k) (color : ∀ i l,j i%2=j l%2)
    (hk : k∈scales N) (qt : 0<q) (lt : 0<Real.log t)
    (gap : 0<(labelWidth k:ℝ)/Real.log t-2*(q:ℝ))
    (A0 : 0≤A) (mean : meshError k q t≤A/2) :
    (fillMu b0 b1).real
      {w | A*(Fintype.card I:ℝ)<∑ i,groupFraction a k g (j i) t (oldFill b0 b1 D m w)} ≤
      Real.exp (-((Fintype.card I:ℝ)*A^2/2)) := by
  let μ := fillMu b0 b1 (ξ:=ξ)
  let : IsProbabilityMeasure μ := by dsimp [μ]; infer_instance
  let X (i : I) (w : FrozenFill b0 b1 ξ) := groupFraction a k g (j i) t (oldFill b0 b1 D m w)
  let U (i : I) := groupSites a k g (j i)
  let R (i : I) := nativeFrozenBlock b0 b1 D m (U i)
  let f (i : I) := groupResponse a k g (j i) t
  have exact (i : I) : f i ∘ R i=X i := by
    funext w
    exact group_response_exact a k g (j i) t (oldFill b0 b1 D m w)
  have ind0 : iIndepFun R μ :=
    native_off_contact_block_family b0 b1 off D0 U
      (fun i=>group_sites_in_pad (fits i) hk a)
      (fun i l il x hx y hy=>actual_color_sep g2 distance (color i l) (fun e=>il (ji e)) a x y hx hy)
  have fmeas (i : I) : Measurable (f i) := measurable_of_finite _
  have ind : iIndepFun X μ := by simpa only [exact] using ind0.comp f fmeas
  have u (i : I) (w : FrozenFill b0 b1 ξ) : X i w∈Set.Icc (0:ℝ) 1 := by
    rw [←exact]
    exact group_response_unit a k g (j i) t (R i w)
  have xm (i : I) : Measurable (X i) := by
    rw [←exact]
    exact (fmeas i).comp (native_frozen_block_measurable b0 b1 bs hξ D m (U i))
  let Z (i : I) (w : FrozenFill b0 b1 ξ) := X i w-(∫ w,X i w ∂μ)
  have indZ : iIndepFun Z μ := ind.comp
    (fun i x=>x-(∫ w,X i w ∂μ))
    (fun i=>measurable_id.sub_const _)
  have SG (i : I) (_ : i∈(Finset.univ:Finset I)) : HasSubgaussianMGF (Z i) (1/4:NNReal) μ := by
    have cn : (‖(1:ℝ)-0‖₊/2)^2=(1/4:NNReal) := by norm_num
    simpa only [cn,Z] using hasSubgaussianMGF_of_mem_Icc (xm i).aemeasurable
      (ae_of_all _ (u i))
  let c := (Fintype.card I:ℝ)
  have cp : 0<c := by
    change (0:ℝ)<(Fintype.card I:ℝ)
    exact_mod_cast Fintype.card_pos (α:=I)
  have threshold : 0≤A*c/2 := by positivity
  have H := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun indZ SG threshold
  have inc : {w | A*c<∑ i,X i w}⊆{w | A*c/2≤∑ i∈(Finset.univ:Finset I),Z i w} := by
    intro w h
    have M : ∑ i, (∫ x,X i x ∂μ)≤c*(A/2) := by
      calc
        _ ≤ ∑ _i : I,A/2 := Finset.sum_le_sum (fun i _=>
          (frozen_group_mean b0 b1 bs hξ off (fits i) hk qt lt gap).trans mean)
        _ = _ := by simp [c,Finset.sum_const,nsmul_eq_mul]
    change A*c<∑ i,X i w at h
    change A*c/2≤∑ i,Z i w
    unfold Z
    rw [Finset.sum_sub_distrib]
    linarith only [h,M]
  have E : -((A*c/2)^2)/(2*(∑ _i∈(Finset.univ:Finset I),(1/4:NNReal)):ℝ) = -(c*A^2/2) := by
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    push_cast
    change -((A*c/2)^2)/(2*(c*(1/4))) = _
    field_simp
    ring
  exact (measureReal_mono (μ:=μ) inc (measure_ne_top μ _)).trans (H.trans_eq (congrArg Real.exp E))

end
end C186Tail
