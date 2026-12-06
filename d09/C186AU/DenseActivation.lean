module
public import C186AU.NativeFlags

@[expose] public section


/-! The genuine endpoint component of the native dense grain. The rare
condition fixes all four coefficients, not the independent orientation tape. -/
namespace C186AU
open Finset MeasureTheory ProbabilityTheory C186AR C186AT C186AS
open scoped Classical ENNReal C186AR C186AS
noncomputable section
local instance nativeDensePrimeTwo : Fact (Nat.Prime 2) := ⟨by decide⟩
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false

def tileOrientation {B S T : ℕ} (tile : Fin T≃Fin B×Fin S) (o : Fin B→Bool) : Grain T :=
  fun i=>o (tile i).1

def orientationLaw {B S T : ℕ} (tile : Fin T≃Fin B×Fin S) : Measure (Grain T) :=
  (iid (Fin B) fairCoin).map (tileOrientation tile)

instance orientationLaw_prob {B S T : ℕ} (tile : Fin T≃Fin B×Fin S) :
    IsProbabilityMeasure (orientationLaw tile) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_of_finite _).aemeasurable).2 inferInstance

theorem dense_true_leaf_is_constant {q S : ℕ} (a : Fin S≃BinaryField q) (bit : BinaryRead q) :
    denseLeafFlagWord a bit true=fairCoin.map (fun b (_ : Fin S)=>b) := by
  unfold denseLeafFlagWord denseCodec
  simp only [ite_true]
  rw [Measure.prod_dirac,Measure.map_map (measurable_of_finite _) (measurable_of_finite _)]
  congr 1
  funext b i
  cases b <;> simp [Function.comp_def,actualOddWord]

theorem iid_apply_map {I X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [IsProbabilityMeasure μ] (f : X→Y) (mf : Measurable f) :
    let _ := (Measure.isProbabilityMeasure_map_iff (μ:=μ) mf.aemeasurable).2 (inferInstance : IsProbabilityMeasure μ)
    (iid I μ).map (fun x i=>f (x i))=iid I (μ.map f) := by
  intro inst
  unfold iid
  exact Measure.infinitePi_map_pi (fun _=>μ) (fun _=>mf)

def grainTape {q S B : ℕ} (a : Fin S≃BinaryField q) (bit : BinaryRead q) (hq : 0<q) :
    Measure (Fin B→Grain S×Grain S) := by
  let _ (b : Bool) := denseLeafFlagWord_prob a bit hq b
  exact iid (Fin B) ((denseLeafFlagWord a bit true).prod (denseLeafFlagWord a bit false))

instance grainTape_prob {q S B : ℕ} (a : Fin S≃BinaryField q) (bit : BinaryRead q) (hq : 0<q) :
    IsProbabilityMeasure (grainTape (B:=B) a bit hq) := by
  let _ (b : Bool) := denseLeafFlagWord_prob a bit hq b
  unfold grainTape
  infer_instance

def renderGrain {B S T : ℕ} (tile : Fin T≃Fin B×Fin S)
    (w : (Fin B→Bool)×(Fin B→Grain S×Grain S)) : Grain T :=
  fun i=>let j:=tile i; (if w.1 j.1 then (w.2 j.1).1 else (w.2 j.1).2) j.2

theorem exact_all_flag_grain_component {q S B T : ℕ} (a : Fin S≃BinaryField q) (bit : BinaryRead q)
    (hq : 0<q) (tile : Fin T≃Fin B×Fin S) (μ : Measure (Fin B→Bool))
    [IsProbabilityMeasure μ] :
    ((μ.restrict {fun _=>true}).prod (grainTape a bit hq)).map (renderGrain tile)=
      μ {fun _=>true} • orientationLaw tile := by
  let _ (b : Bool) := denseLeafFlagWord_prob a bit hq b
  rw [Measure.restrict_singleton,Measure.prod_smul_left,
    Measure.map_smul (μ {fun _=>true}) (f:=renderGrain tile) (measurable_of_finite _).aemeasurable,Measure.dirac_prod,
    Measure.map_map (measurable_of_finite _) (measurable_of_finite _)]
  congr 1
  unfold grainTape
  let P := ((denseLeafFlagWord a bit true).prod (denseLeafFlagWord a bit false))
  have mF : Measurable (Prod.fst : Grain S×Grain S→Grain S) := measurable_fst
  have iidF : (iid (Fin B) P).map (fun x i=>(x i).1)=iid (Fin B) (denseLeafFlagWord a bit true) := by
    have e := iid_apply_map (I:=Fin B) P Prod.fst mF
    simpa only [P,Measure.map_fst_prod,measure_univ,one_smul] using e
  have iidConst : (iid (Fin B) fairCoin).map (fun (y : Fin B→Bool) i (_ : Fin S)=>y i)=
      iid (Fin B) (denseLeafFlagWord a bit true) := by
    have e := iid_apply_map (I:=Fin B) fairCoin (fun b (_ : Fin S)=>b) (measurable_of_finite _)
    simpa only [←dense_true_leaf_is_constant a bit] using e
  let eval (y : Fin B→Grain S) : Grain T := fun i=>y (tile i).1 (tile i).2
  calc
    _ = ((iid (Fin B) P).map (fun (x : Fin B→Grain S×Grain S) i=>(x i).1)).map eval :=
      (Measure.map_map (measurable_of_finite eval)
        (measurable_of_finite (fun (x : Fin B→Grain S×Grain S) i=>(x i).1))).symm
    _ = orientationLaw tile := by
      rw [iidF,←iidConst,Measure.map_map (measurable_of_finite eval) (measurable_of_finite _)]
      rfl

theorem actual_dense_grain_dominates_endpoint {q S B T : ℕ} (a : Fin S≃BinaryField q)
    (bit : BinaryRead q) (hq : 0<q) (tile : Fin T≃Fin B×Fin S)
    (μ : Measure (Fin B→Bool)) [IsProbabilityMeasure μ] :
    μ {fun _=>true} • orientationLaw tile ≤ nativeGrainLaw a bit hq tile μ := by
  rw [←exact_all_flag_grain_component a bit hq tile μ]
  exact Measure.map_mono (Measure.prod_mono Measure.restrict_le_self le_rfl) (measurable_of_finite _)

theorem native_fitting_dense_rare_endpoint {q S B T : ℕ} (a : Fin S≃BinaryField q) (bit : BinaryRead q)
    (hb : bit≠0) (hq : 0<q) (hS : S=2^q) (tile : Fin T≃Fin B×Fin S)
    (hT : T=B*S) (large : (256:ℝ)*(S:ℝ)^4≤B) :
    ∃ (μ : Measure (Fin B→Bool)) (_ : IsProbabilityMeasure μ),
      FourFlagLaw μ (coeffFlagRate q) ∧
      (∀ e : Equiv.Perm (Fin B),μ.map (fun x i=>x (e i))=μ) ∧
      FiniteWalsh8 (nativeGrainLaw a bit hq tile μ) ∧
      (ENNReal.ofReal (Real.exp (-128)/128/((T:ℝ)^2*(S:ℝ)^6))) • orientationLaw tile ≤
        nativeGrainLaw a bit hq tile μ := by
  have hs : (1:ℝ)<S := by
    exact_mod_cast (hS ▸ one_lt_pow₀ (show 1< (2:ℕ) by decide) hq.ne')
  have hS4 : (0:ℝ)<(S:ℝ)^4 := by positivity
  have rate := coeff_rate_exact hq hS
  have small : (coeffFlagRate q:ℝ)≤1/2 := by
    have h : 2≤S := by exact_mod_cast hs
    rw [rate]
    apply (div_le_iff₀ hS4).2
    nlinarith [pow_le_pow_left₀ (show (0:ℝ)≤2 by norm_num) (show (2:ℝ)≤S by exact_mod_cast h) 4]
  have big : (16:ℝ)^2≤(B:ℝ)*(coeffFlagRate q:ℝ) := by
    rw [rate,mul_one_div]
    exact (le_div_iff₀ hS4).2 (by norm_num; exact large)
  obtain ⟨μ,inst,four,exchange,endpoint⟩ := native_exchangeable_rare_flags B (coeffFlagRate q) small big
  let _ := inst
  refine ⟨μ,inst,four,exchange,native_eight_dense_grain a bit hb hq tile μ four,?_⟩
  have pr : (0:ℝ)<B := by nlinarith [mul_pos (show (0:ℝ)<256 by norm_num) hS4]
  have e : Real.exp (-128)/128/((T:ℝ)^2*(S:ℝ)^6) =
      Real.exp (-128)/128*(coeffFlagRate q:ℝ)^2/(B:ℝ)^2 := by
    rw [rate,hT,Nat.cast_mul]
    field_simp
  apply le_trans _ (actual_dense_grain_dominates_endpoint a bit hq tile μ)
  apply Measure.le_iff.2
  intro A _
  simp only [Measure.smul_apply,smul_eq_mul]
  have mass : ENNReal.ofReal (Real.exp (-128)/128/((T:ℝ)^2*(S:ℝ)^6)) ≤ μ {fun _=>true} := by
    rw [e,←ENNReal.ofReal_toReal (measure_ne_top μ {fun _=>true})]
    exact ENNReal.ofReal_le_ofReal endpoint
  exact mul_le_mul_left mass _

end
end C186AU
