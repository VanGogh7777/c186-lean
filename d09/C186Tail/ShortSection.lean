module
public import C186Tail.Labels
public import C186Environment.Variance
import Mathlib.Probability.Moments.SubGaussian

@[expose] public section

/-! Frozen-mask estimate for the exact original labels. It uses only
the checked variance and actual physical owner separation, never
independence of sites inside a leaf or independence of the masks. -/
noncomputable section
namespace C186Tail
open Classical Finset MeasureTheory ProbabilityTheory C186AT C186Environment C186Intensity C186Pivot
open scoped ENNReal C186AR C186AS
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000

private theorem sign_sum_bound {Ω : Type*} (A : Finset ℤ) (v : Ω→BinaryLine) (w : Ω) :
    |(∑ x∈A,sign (v w x))|≤(A.card:ℝ) := by
  calc
    _ ≤ ∑ x∈A,|sign (v w x)| := Finset.abs_sum_le_sum_abs _ _
    _ = _ := by simp [sign_abs]

section
variable {b₀ bstar ξ : ℝ} (b0 : 0<b₀) (b1 : b₀<1)
  (bs : bstar∈Set.Icc (0:ℝ) 1) (hξ : 0≤ξ)

abbrev fillMu := frozenFillLaw b0 b1 (ξ:=ξ)
abbrev oldFill (D : ℕ) (m : MaskGrid b0 b1 ξ) (w : FrozenFill b0 b1 ξ) :=
  materialCut b0 b1 ξ D false (frozenOldWorld b0 b1 m w)

include bs hξ in
private theorem measurable_old_fill (D : ℕ) (m : MaskGrid b0 b1 ξ) :
    Measurable (oldFill b0 b1 D m) := by
  let F := native_full_frozen_chart b0 b1 bs hξ
  exact (material_cut_measurable b0 b1 ξ D false).comp
    (F.measurable.comp (measurable_const.prodMk measurable_id))

include bs hξ in
private theorem frozen_mesh_bound {D M : ℕ} {a : ℤ} {m : MaskGrid b0 b1 ξ}
    (off : m∉nativeLongMaskEvent b0 b1 D a M) (A : Finset ℤ)
    (within : ∀ x∈A,a≤x ∧ x<a+(M:ℤ)) {s : ℝ} (s0 : 0<s) :
    (fillMu b0 b1).real {w | s < |(∑ x∈A,sign (oldFill b0 b1 D m w x))|} ≤
      (A.card:ℝ)/s^2 := by
  let μ := fillMu b0 b1 (ξ:=ξ)
  let : IsProbabilityMeasure μ := by dsimp [μ]; infer_instance
  let Z (w : FrozenFill b0 b1 ξ) := ∑ x∈A,sign (oldFill b0 b1 D m w x)
  have Zm : Measurable Z := Finset.measurable_fun_sum _ (fun x _=>
    (measurable_of_finite sign).comp ((measurable_pi_apply x).comp (measurable_old_fill b0 b1 bs hξ D m)))
  have zB (w : FrozenFill b0 b1 ξ) : |Z w|≤(A.card:ℝ) := sign_sum_bound A _ w
  have zi : Integrable (fun w=>Z w^2) μ := by
    apply Integrable.of_bound (C:=(A.card:ℝ)^2) (Zm.pow_const 2).aestronglyMeasurable
    exact ae_of_all _ (fun w=>by rw [Real.norm_eq_abs,abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (zB w) _)
  have J : (∫ w,Z w^2 ∂μ)=(A.card:ℝ) :=
    native_off_contact_spin_second_moment b0 b1 off A within
  have sub : {w | s < |Z w|}⊆{w | s^2≤Z w^2} := by
    intro w h
    change s < |Z w| at h
    change s^2≤Z w^2
    rw [←sq_abs (Z w)]
    exact pow_le_pow_left₀ s0.le h.le _
  have h := (measureReal_mono (μ:=μ) sub)
  apply (le_div_iff₀ (sq_pos_of_pos s0)).mpr
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left h (sq_nonneg s)).trans
    ((mul_meas_ge_le_integral_of_nonneg (ae_of_all _ (fun _=>sq_nonneg _)) zi _).trans_eq J)

include bs hξ in
/-- Conditional adverse probability of an original three-bin label for
one actual frozen mask outside the literal long event. The explicit
grid bound is `O(log(t)^4/t)` on the original middle scales. -/
theorem native_off_contact_one_label {D N b k q : ℕ} {a : ℤ} {m : MaskGrid b0 b1 ξ}
    {t : ℝ} (off : m∉nativeLongMaskEvent b0 b1 D a (4*N)) (hb : b∈starts N k)
    (hk : k∈scales N) (qt : 0<q) (lt : 0<Real.log t)
    (gap : 0<(labelWidth k:ℝ)/Real.log t-2*(q:ℝ)) :
    (fillMu b0 b1).real {w | b∈badLabels a N k t (oldFill b0 b1 D m w)} ≤
      (meshTypes (labelWidth k) q).card * (3*(labelWidth k:ℝ)) /
        ((labelWidth k:ℝ)/Real.log t-2*(q:ℝ))^2 := by
  let T := meshTypes (labelWidth k) q
  let μ := fillMu b0 b1 (ξ:=ξ)
  let : IsProbabilityMeasure μ := by dsimp [μ]; infer_instance
  let J (u : ℕ×ℕ) := testSites a b k (u.1*q) (u.2*q)
  let g := (labelWidth k:ℝ)/Real.log t-2*(q:ℝ)
  let E (u : ℕ×ℕ) := {w : FrozenFill b0 b1 ξ | g < |(∑ x∈J u,sign (oldFill b0 b1 D m w x))|}
  have incl : {w | b∈badLabels a N k t (oldFill b0 b1 D m w)}⊆⋃ u∈T,E u := by
    intro w hw
    obtain ⟨u,hu,hm⟩:=actual_bad_forces_mesh qt lt hw
    exact Set.mem_iUnion₂.mpr ⟨u,hu,hm⟩
  have localBound (u : ℕ×ℕ) (hu : u∈T) : μ.real (E u)≤(3*(labelWidth k:ℝ))/g^2 := by
    have v : u.2≤3*labelWidth k/q :=
      Nat.le_of_lt_succ (mem_range.mp (mem_product.mp (mem_filter.mp hu).1).2)
    have bb : u.2*q≤3*labelWidth k := (Nat.mul_le_mul_right q v).trans (Nat.div_mul_le_self _ _)
    have within : ∀ x∈J u,a≤x ∧ x<a+((4*N:ℕ):ℤ) :=
      test_sites_in_pad hb hk bb a
    have cd : (J u).card≤3*labelWidth k := by
      unfold J
      rw [test_sites_card]
      exact (Nat.sub_le _ _).trans bb
    have C := frozen_mesh_bound b0 b1 bs hξ off (J u) within gap
    apply C.trans
    apply div_le_div_of_nonneg_right _ (sq_nonneg g)
    exact_mod_cast cd
  calc
    _ ≤ μ.real (⋃ u∈T,E u) := measureReal_mono incl (measure_ne_top μ _)
    _ ≤ ∑ u∈T,μ.real (E u) := measureReal_biUnion_finset_le T E
    _ ≤ ∑ _u∈T,(3*(labelWidth k:ℝ))/g^2 := Finset.sum_le_sum localBound
    _ = _ := by simp [T,Finset.sum_const,nsmul_eq_mul,g,mul_div_assoc]

end
end C186Tail
