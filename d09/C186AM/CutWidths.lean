module
public import C186AM.MarkerLaw
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section


/-! The continuous original single-site threshold categories have
exactly the masses of the common bin draw; no smoothing is involved. -/
noncomputable section
open Set MeasureTheory
open scoped ENNReal
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option backward.isDefEq.respectTransparency false
namespace C186AM

theorem uniform_interval_categories {u v : ℝ} (u0 : 0≤u) (uv : u≤v) (v1:v≤1) :
    let μ := (volume : Measure ℝ).restrict (Icc 0 1)
    μ.real (Iic u)=u ∧ μ.real (Ioc u v)=v-u ∧ μ.real (Ioi v)=1-v := by
  intro μ
  have u1 : u≤1 := uv.trans v1
  have v0 : 0≤v := u0.trans uv
  have a : Iic u ∩ Icc (0:ℝ) 1=Icc 0 u := by
    ext x
    simp only [mem_inter_iff,mem_Iic,mem_Icc]
    constructor
    · intro h;exact ⟨h.2.1,h.1⟩
    · intro h;exact ⟨h.2,h.1,h.2.trans u1⟩
  have b : Ioc u v ∩ Icc (0:ℝ) 1=Ioc u v := by
    apply inter_eq_left.mpr
    intro x hx
    exact ⟨u0.trans hx.1.le,hx.2.trans v1⟩
  have c : Ioi v ∩ Icc (0:ℝ) 1=Ioc v 1 := by
    ext x
    simp only [mem_inter_iff,mem_Ioi,mem_Icc,mem_Ioc]
    constructor
    · exact fun h=>⟨h.1,h.2.2⟩
    · exact fun h=>⟨h.1,v0.trans h.1.le,h.2⟩
  change ((volume : Measure ℝ).restrict (Icc 0 1)).real (Iic u)=u ∧ _ ∧ _
  refine ⟨?_,?_,?_⟩
  · rw [Measure.real,Measure.restrict_apply measurableSet_Iic,a,Real.volume_Icc,sub_zero,
      ENNReal.toReal_ofReal u0]
  · change ((volume : Measure ℝ).restrict (Icc 0 1)).real (Ioc u v)=_
    rw [Measure.real,Measure.restrict_apply measurableSet_Ioc,b,Real.volume_Ioc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr uv)]
  · change ((volume : Measure ℝ).restrict (Icc 0 1)).real (Ioi v)=_
    rw [Measure.real,Measure.restrict_apply measurableSet_Ioi,c,Real.volume_Ioc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr v1)]

theorem original_two_threshold_projection {H S : ℕ} (hS : 0<S) (d : S∣H) (hH : 0<H)
    (g : Bool→Bool→ℝ) :
    let μ := (volume : Measure ℝ).restrict (Icc 0 1)
    C186AL.ex (C186AL.uniform (Fin H)) (fun z=>g (marker 1 z) (marker (H/S) z))=
      μ.real (Ioi (1/(S:ℝ)))*g false false+
        μ.real (Ioc (1/(H:ℝ)) (1/(S:ℝ)))*g false true+
        μ.real (Iic (1/(H:ℝ)))*g true true := by
  intro μ
  have se : S≤H := Nat.le_of_dvd hH d
  have a0 : 0≤1/(H:ℝ) := by positivity
  have h : (1/(H:ℝ))≤1/(S:ℝ) := one_div_le_one_div_of_le (by exact_mod_cast hS) (by exact_mod_cast se)
  have h1 : (1/(S:ℝ))≤1 := (div_le_iff₀ (by exact_mod_cast hS)).mpr (by simpa only [one_mul] using (show (1:ℝ)≤S by exact_mod_cast (show 1≤S from hS)))
  have m := uniform_interval_categories a0 h h1
  change μ.real (Iic (1/(H:ℝ)))=1/(H:ℝ) ∧ _ ∧ _ at m
  rw [m.1,m.2.1,m.2.2,exact_nested_pair hS d hH]

end C186AM
