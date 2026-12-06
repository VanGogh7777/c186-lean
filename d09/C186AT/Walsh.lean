module
import Mathlib.MeasureTheory.Integral.Prod
public import C186AT.Code
public import C186AK.LatentEightWise

@[expose] public section


/-! From the original finite-site cylinder law to Walsh and back. The
transparent Walsh weight integrates out only the independent old field,
never an assumed independent flag process. -/
namespace C186AT
open Set Finset Filter MeasureTheory ProbabilityTheory C186AR C186AS
open scoped Classical ENNReal C186AR C186AS
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3500000

abbrev BinaryLine := ℤ → Bool
abbrev MarkedLine := ℤ → Option Bool

def FairWalsh8 (μ : Measure BinaryLine) : Prop :=
  ∀ s : Finset ℤ,s.Nonempty → s.card ≤ 8 → (∫ y,ws s y ∂μ)=0

theorem ws_integrable {I : Type*} (μ : Measure (I → Bool)) [IsFiniteMeasure μ] (s : Finset I) :
    Integrable (ws s) μ := by
  apply Integrable.of_bound (C:=1) (ws_measurable s).aestronglyMeasurable
  exact ae_of_all _ (fun x=>by rw [Real.norm_eq_abs,ws_abs])

theorem fairK_walsh (μ : Measure BinaryLine) [IsProbabilityMeasure μ] (h : C186AJ.FairK μ 8) :
    FairWalsh8 μ := by
  intro s hn h8
  have h' := C186AK.true_walsh μ h s h8
  change (∫ y,ws s y ∂μ)=(if s=∅ then 1 else 0) at h'
  simpa [hn.ne_empty] using h'

theorem test_sign_match (a b : Bool) : 1+sign a*sign b=(if a=b then (2:ℝ) else 0) := by
  cases a <;> cases b <;> norm_num [sign]

theorem walsh_indicator_expand (s : Finset ℤ) (w y : BinaryLine) :
    (Set.pi (s:Set ℤ) (fun i=>{w i})).indicator (fun _=>1 : BinaryLine → ℝ) y =
      (1/2:ℝ)^s.card * ∑ t∈s.powerset,ws t w*ws t y := by
  have E : (∏ i∈s,(1+sign (w i)*sign (y i)))=∑ t∈s.powerset,ws t w*ws t y := by
    calc
      _ = ∏ i∈s,(sign (w i)*sign (y i)+1) := Finset.prod_congr rfl (fun _ _=>add_comm _ _)
      _ = _ := by rw [Finset.prod_add]; simp [ws,Finset.prod_mul_distrib]
  rw [←E]
  simp_rw [test_sign_match]
  by_cases h : y∈Set.pi (s:Set ℤ) (fun i=>{w i})
  · have H (i : ℤ) (hi : i∈s) : y i=w i := h i hi
    rw [Set.indicator_of_mem h]
    have e : (∏ i∈s,if w i=y i then (2:ℝ) else 0)=(2:ℝ)^s.card := by
      rw [←Finset.prod_const]
      exact Finset.prod_congr rfl (fun i hi=>by simp [H i hi])
    rw [e,←mul_pow]
    norm_num
  · rw [Set.indicator_of_notMem h]
    have e : ∃ i∈s,y i≠w i := by
      by_contra! q
      exact h (fun i hi=>q i hi)
    obtain ⟨i,hi,ne⟩:=e
    have ht : (∏ k∈s,if w k=y k then (2:ℝ) else 0)=0 :=
      Finset.prod_eq_zero hi (by simp [ne.symm])
    rw [ht,mul_zero]

theorem walsh_fairK (μ : Measure BinaryLine) [IsProbabilityMeasure μ] (h : FairWalsh8 μ) :
    C186AJ.FairK μ 8 := by
  intro s w hs
  let E := Set.pi (s:Set ℤ) (fun i=>{w i})
  have mE : MeasurableSet E := MeasurableSet.pi s.countable_toSet (fun _ _=>measurableSet_singleton _)
  have H : μ.real E=(1/2:ℝ)^s.card := by
    rw [←integral_indicator_one mE]
    have e (x : BinaryLine) : E.indicator (fun _=>1 : BinaryLine→ℝ) x=
        (1/2:ℝ)^s.card * ∑ t∈s.powerset,ws t w*ws t x := walsh_indicator_expand s w x
    change (∫ x,E.indicator (fun _=>1 : BinaryLine→ℝ) x ∂μ)=_
    simp_rw [e]
    rw [integral_const_mul,integral_finsetSum]
    · simp_rw [integral_const_mul]
      rw [Finset.sum_eq_single_of_mem ∅ (by simp)]
      · simp [ws]
      · intro t ht hne
        rw [h t (Finset.nonempty_iff_ne_empty.mpr hne)
          ((Finset.card_le_card (Finset.mem_powerset.mp ht)).trans hs),mul_zero]
    · intro t _
      exact (ws_integrable μ t).const_mul _
  change μ E=(1/2:ℝ≥0∞)^s.card
  rw [←ENNReal.ofReal_toReal (measure_ne_top μ E),←measureReal_def,H,ENNReal.ofReal_pow (by norm_num),
      ENNReal.ofReal_div_of_pos (by norm_num : 0 < (2:ℝ)),ENNReal.ofReal_one]
  norm_num

def markSign : Option Bool → ℝ
  | none => 0
  | some b => sign b

def maskedWalsh (s : Finset ℤ) (z : MarkedLine) : ℝ := ∏ i∈s,markSign (z i)

def MarkWalsh8 (ν : Measure MarkedLine) : Prop :=
  ∀ s : Finset ℤ,s.Nonempty → s.card ≤ 8 → (∫ z,maskedWalsh s z ∂ν)=0

def overlay (w : BinaryLine×MarkedLine) : BinaryLine := fun x=>(w.2 x).getD (w.1 x)

theorem overlay_measurable : Measurable overlay := by
  apply Measurable.of_eval
  intro x
  have m₁ : Measurable (fun w : BinaryLine×MarkedLine=>w.2 x) :=
    (measurable_pi_apply x).comp measurable_snd
  have m₂ : Measurable (fun w : BinaryLine×MarkedLine=>w.1 x) :=
    (measurable_pi_apply x).comp measurable_fst
  exact (measurable_of_finite (fun v : Option Bool×Bool=>v.1.getD v.2)).comp (m₁.prodMk m₂)

theorem markSign_abs (x : Option Bool) : |markSign x| ≤ 1 := by
  cases x with
  | none => simp [markSign]
  | some b => simp [markSign,sign_abs]

theorem maskedWalsh_measurable (s : Finset ℤ) : Measurable (maskedWalsh s) :=
  Finset.measurable_fun_prod _ (fun i _=>(measurable_of_finite markSign).comp (measurable_pi_apply i))

theorem maskedWalsh_integrable (μ : Measure MarkedLine) [IsFiniteMeasure μ] (s : Finset ℤ) :
    Integrable (maskedWalsh s) μ := by
  apply Integrable.of_bound (C:=1) (maskedWalsh_measurable s).aestronglyMeasurable
  exact ae_of_all _ (fun x=>by
    rw [Real.norm_eq_abs,maskedWalsh,Finset.abs_prod]
    simpa using Finset.prod_le_prod₀ (f:=fun i=>|markSign (x i)|) (g:=fun _=>1)
      (s:=s) (fun _ _=>abs_nonneg _) (fun i _=>markSign_abs (x i)))

theorem overlay_integrate_old (μ : Measure BinaryLine) [IsProbabilityMeasure μ]
    (hf : FairWalsh8 μ) (s : Finset ℤ) (hs : s.card ≤ 8) (z : MarkedLine) :
    (∫ w,ws s (overlay (w,z)) ∂μ)=maskedWalsh s z := by
  let U := s.filter (fun i=>z i=none)
  let A := s.filter (fun i=>z i≠none)
  by_cases H : U.Nonempty
  · obtain ⟨i,hi⟩:=H
    have im := Finset.mem_filter.mp hi
    have z0 : maskedWalsh s z=0 := Finset.prod_eq_zero im.1 (by simp [im.2,markSign])
    rw [z0]
    have E (w : BinaryLine) :
        ws s (overlay (w,z))=ws U w*maskedWalsh A z := by
      unfold ws maskedWalsh
      rw [←Finset.prod_filter_mul_prod_filter_not (s:=s) (p:=fun i=>z i=none)]
      congr 1
      · apply Finset.prod_congr rfl
        intro k hk
        simp [overlay,(Finset.mem_filter.mp hk).2]
      · apply Finset.prod_congr rfl
        intro k hk
        have h := (Finset.mem_filter.mp hk).2
        cases v : z k with
        | none => exact (h v).elim
        | some b => simp [overlay,v,markSign]
    simp_rw [E]
    rw [integral_mul_const,hf U ⟨i,hi⟩ ((Finset.card_filter_le _ _).trans hs),zero_mul]
  · have N : ∀ i∈s,z i≠none := by
      intro i hi e
      exact H ⟨i,Finset.mem_filter.mpr ⟨hi,e⟩⟩
    have E (w : BinaryLine) : ws s (overlay (w,z))=maskedWalsh s z := by
      apply Finset.prod_congr rfl
      intro i hi
      cases e : z i with
      | none => exact (N i hi e).elim
      | some b => simp [overlay,markSign,e]
    simp_rw [E,integral_const,probReal_univ,one_smul]

theorem independent_overlay_walsh (μ : Measure BinaryLine) (ν : Measure MarkedLine)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hμ : FairWalsh8 μ) (hν : MarkWalsh8 ν) :
    FairWalsh8 ((μ.prod ν).map overlay) := by
  intro s hn h8
  rw [integral_map overlay_measurable.aemeasurable (ws_measurable s).aestronglyMeasurable]
  have hf : Integrable (fun w=>ws s (overlay w)) (μ.prod ν) := by
    apply Integrable.of_bound (C:=1) ((ws_measurable s).comp overlay_measurable).aestronglyMeasurable
    exact ae_of_all _ (fun w=>by rw [Real.norm_eq_abs]; exact le_of_eq (ws_abs s (overlay w)))
  rw [integral_prod_symm _ hf]
  simp_rw [overlay_integrate_old μ hμ s h8]
  exact hν s hn h8

end
end C186AT
