module
public import C186AT.Walsh
public import C186AT.Flags
public import Mathlib.Probability.Independence.Integration

@[expose] public section


/-! Literal §06 leaf conditional moments and the small-fiber test: a
single leaf with occupancy 1–3 kills a test without any flag independence;
otherwise at most two flag projections are used. -/
namespace C186AT
open Set Finset MeasureTheory ProbabilityTheory C186AR C186AS C186AQ
open scoped Classical ENNReal C186AR C186AS
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 4200000

local instance leafPrimeTwo : Fact (Nat.Prime 2) := ⟨by decide⟩

theorem coin_bmean (r : UnitRate) (f : Bool → ℝ) : (∫ b,f b ∂startCoin r)=bmean r f := by
  rw [integral_fintype Integrable.of_finite,Fintype.sum_bool]
  simp [smul_eq_mul,startCoin_true,startCoin_false,bmean,add_comm]

def moment {S : ℕ} (μ : Measure (Grain S)) (s : Finset (Fin S)) : ℝ := ∫ w,ws s w ∂μ

def highSection {q S : ℕ} (a : Fin S≃BinaryField q) (bit : BinaryRead q) (s : Finset (Fin S))
    (h : HighWord q) : ℝ := ∫ u,∫ b,ws s (actualOddWord a bit b u h) ∂fairCoin ∂uniformField q

theorem codeKernel_section {q S : ℕ} (a : Fin S≃BinaryField q) (bit : BinaryRead q)
    (s : Finset (Fin S)) (ν : Measure (HighWord q)) [IsProbabilityMeasure ν] :
    moment (codeKernel a bit ν) s=∫ h,highSection a bit s h ∂ν := by
  unfold moment codeKernel
  change (∫ w,ws s w ∂((fairCoin.prod ((uniformField q).prod ν)).map
    (fun x=>actualOddWord a bit x.1 x.2.1 x.2.2)))=_
  rw [integral_map (measurable_of_finite _).aemeasurable (ws_measurable s).aestronglyMeasurable,
    integral_prod_symm _ Integrable.of_finite,integral_prod_symm _ Integrable.of_finite]
  rfl

theorem flagged_section {q S : ℕ} (a : Fin S≃BinaryField q) (bit : BinaryRead q)
    (s : Finset (Fin S)) : moment (flaggedWordLaw a bit) s=highSection a bit s 0 := by
  unfold moment flaggedWordLaw
  rw [integral_map (measurable_of_finite _).aemeasurable (ws_measurable s).aestronglyMeasurable,
    integral_prod_symm _ Integrable.of_finite]
  rfl

theorem literal_flagged_three {q S : ℕ} (a : Fin S≃BinaryField q) (bit : BinaryRead q) (hb : bit≠0)
    (s : Finset (Fin S)) (hn : s.Nonempty) (h3 : s.card ≤ 3) :
    moment (flaggedWordLaw a bit) s=0 := by
  have e : moment (codeKernel a bit (Measure.dirac (0:HighWord q))) s=
      moment (flaggedWordLaw a bit) s := by
    rw [codeKernel_section,flagged_section,integral_dirac]
  rw [←e]
  exact literal_conditioned_three_walsh a bit hb _ _ hn h3

theorem reference_code_decomposition {q S : ℕ} (a : Fin S≃BinaryField q) (bit : BinaryRead q)
    (s : Finset (Fin S)) (hq : 0 < q) (hS : S=2^q) :
    moment (codeKernel a bit (uniformAnyHigh q)) s=
    (1/(S:ℝ)^3)*moment (flaggedWordLaw a bit) s+
    (1-1/(S:ℝ)^3)*moment (unflaggedCodeLaw a bit) s := by
  change _=_+_*moment (codeKernel a bit (uniformNonzeroHigh q)) s
  rw [codeKernel_section,flagged_section,codeKernel_section]
  let μ:=uniformAnyHigh q
  let E : Set (HighWord q):={0}
  have mE : MeasurableSet E := measurableSet_singleton _
  have e : μ=μ E • Measure.dirac (0:HighWord q)+μ Eᶜ • uniformNonzeroHigh q := by
    calc
      _ = μ.restrict E+μ.restrict Eᶜ := (Measure.restrict_add_restrict_compl mE).symm
      _ = _ := by unfold E μ; rw [Measure.restrict_singleton,nonzeroHigh_is_restriction]
  have hr : μ.real E=1/(S:ℝ)^3 := by
    rw [measureReal_def]
    change (uniformAnyHigh q {0}).toReal=_
    rw [anyHigh_zero hq hS,ENNReal.toReal_inv,ENNReal.toReal_pow,ENNReal.toReal_natCast,one_div]
  have hc : μ.real Eᶜ=1-1/(S:ℝ)^3 := by rw [measureReal_compl mE,probReal_univ,hr]
  have J := integral_add_measure
    (μ:=μ E • Measure.dirac (0:HighWord q)) (ν:=μ Eᶜ • uniformNonzeroHigh q)
    (f:=highSection a bit s)
    (Integrable.of_finite.smul_measure (measure_ne_top μ E))
    (Integrable.of_finite.smul_measure (measure_ne_top μ Eᶜ))
  calc
    _ = ∫ h,highSection a bit s h ∂(μ E • Measure.dirac (0:HighWord q)+μ Eᶜ • uniformNonzeroHigh q) := by
      exact congrArg (fun ρ=>∫ h,highSection a bit s h ∂ρ) e
    _ = _ := by rw [J,integral_smul_measure,integral_smul_measure,integral_dirac];simp [←measureReal_def,hr,hc]

def leafRawWalsh {S : ℕ} (s : Finset (Fin S)) (flag : Bool) (v : LeafSample S) : ℝ :=
  if flag || v.1 then ws s (if flag then v.2.1 else v.2.2) else 0

def leafMean (C : Config D) (Q₁ Q₀ : Measure (Grain C.width)) (s : Finset (Fin C.width))
    (flag : Bool) : ℝ :=
  if flag then moment Q₁ s else (extraRate C:ℝ)*moment Q₀ s

theorem leafRaw_mean (C : Config D) (Q₁ Q₀ : Measure (Grain C.width))
    [IsProbabilityMeasure Q₁] [IsProbabilityMeasure Q₀] (s : Finset (Fin C.width)) (flag : Bool) :
    (∫ v,leafRawWalsh s flag v ∂leafSampleLaw C Q₁ Q₀)=leafMean C Q₁ Q₀ s flag := by
  unfold leafSampleLaw
  rw [integral_prod _ Integrable.of_finite]
  have e (c : Bool) : (∫ v,leafRawWalsh s flag (c,v) ∂Q₁.prod Q₀)=
      if flag then moment Q₁ s else if c then moment Q₀ s else 0 := by
    cases flag <;> cases c <;> simp only [leafRawWalsh,Bool.true_or,Bool.false_or,Bool.true_eq,
      Bool.false_eq_true,ite_true,ite_false,integral_zero]
    · unfold moment
      rw [integral_prod_symm _ Integrable.of_finite]
      simp
    · unfold moment
      rw [integral_prod _ Integrable.of_finite]
      simp
    · unfold moment
      rw [integral_prod _ Integrable.of_finite]
      simp
  simp_rw [e]
  rw [coin_bmean]
  cases flag <;> simp [bmean,leafMean] <;> ring

theorem native_leaf_conditioned_three (C : Config D) {q : ℕ} (a : Fin C.width≃BinaryField q)
    (bit : BinaryRead q) (hb : bit≠0) (s : Finset (Fin C.width)) (hn : s.Nonempty) (h3 : s.card ≤ 3)
    (flag : Bool) :
    leafMean C (flaggedWordLaw a bit) (unflaggedCodeLaw a bit) s flag=0 := by
  cases flag
  · have e := literal_conditioned_three_walsh a bit hb (uniformNonzeroHigh q) s hn h3
    change moment (unflaggedCodeLaw a bit) s=0 at e
    simp [leafMean,e]
  · simpa [leafMean] using literal_flagged_three a bit hb s hn h3

theorem native_leaf_reference_eight (C : Config D) {q : ℕ} (a : Fin C.width≃BinaryField q)
    (bit : BinaryRead q) (hb : bit≠0) (s : Finset (Fin C.width)) (hn : s.Nonempty) (h8 : s.card ≤ 8)
    (hq : 0 < q) (hS : C.width=2^q) (hp : flagP C.s=(C.delta:ℝ)/(C.width:ℝ)^3) :
    bmean (flagP C.s) (leafMean C (flaggedWordLaw a bit) (unflaggedCodeLaw a bit) s)=0 := by
  have e := reference_code_decomposition a bit s hq hS
  have zero := literal_code_eight_walsh a bit hb s hn h8
  change moment (codeKernel a bit (uniformAnyHigh q)) s=0 at zero
  rw [zero] at e
  obtain T := (sub_pos.mpr (flagP_lt_one C.s0)).ne'
  unfold bmean leafMean
  simp only [Bool.false_eq_true,Bool.true_eq,ite_false,ite_true]
  have E : (1-flagP C.s)*((extraRate C:ℝ)*moment (unflaggedCodeLaw a bit) s)=
      ((C.delta:ℝ)-flagP C.s)*moment (unflaggedCodeLaw a bit) s := by
    change _*((otherCode (C.delta:ℝ) (flagP C.s))*_)=_
    unfold otherCode
    field_simp
  rw [E,hp]
  have R : ((C.delta:ℝ)-(C.delta:ℝ)/(C.width:ℝ)^3)*moment (unflaggedCodeLaw a bit) s+
        ((C.delta:ℝ)/(C.width:ℝ)^3)*moment (flaggedWordLaw a bit) s =
      (C.delta:ℝ)*((1/(C.width:ℝ)^3)*moment (flaggedWordLaw a bit) s+
        (1-1/(C.width:ℝ)^3)*moment (unflaggedCodeLaw a bit) s) := by ring
  rw [R,←e,mul_zero]

theorem iid_finite_coordinate_moments {I X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (s : Finset I) (f : I → X → ℝ)
    (hm : ∀ i,Measurable (f i)) :
    (∫ w,∏ i∈s,f i (w i) ∂iid I μ)=∏ i∈s,∫ a,f i a ∂μ := by
  have M (i : s) : AEMeasurable (fun (w : I → X)=>w i.val) (iid I μ) := (measurable_pi_apply _).aemeasurable
  have h : iIndepFun (fun (i : s) (w : I → X)=>w i.val) (iid I μ) :=
    (iIndepFun_infinitePi (X:=fun _ (x : X)=>x) (fun _=>measurable_id)).precomp Subtype.val_injective
  simp_rw [←Finset.prod_attach s,←Finset.univ_eq_attach s]
  rw [h.integral_fun_prod_comp M (fun i=>(hm i.val).aestronglyMeasurable)]
  apply Finset.prod_congr rfl
  intro i _
  rw [←integral_map (M i) (hm i.val).aestronglyMeasurable]
  change (∫ a,f i.val a ∂((iid I μ).map (fun w=>w i.val)))=_
  rw [show (iid I μ).map (fun w=>w i.val)=μ from Measure.infinitePi_map_eval _ _]

theorem sparse_grouped_outer_cancel {J Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (groups : Finset J) (occ : J → ℕ) (flags : Ω → J → Bool)
    (mean : J → Bool → ℝ) (no_empty : groups.Nonempty) (count : (∑ j∈groups,occ j) ≤ 8)
    (small : ∀ j∈groups,occ j ≤ 3 → ∀ b,mean j b=0)
    (one : ∀ j∈groups,(∫ w,mean j (flags w j) ∂μ)=0)
    (two : ∀ i∈groups,∀ j∈groups,i≠j → 
      (∫ w,mean i (flags w i)*mean j (flags w j) ∂μ)=0) :
    (∫ w,∏ j∈groups,mean j (flags w j) ∂μ)=0 := by
  by_cases h : ∃ j∈groups,occ j ≤ 3
  · obtain ⟨j,jm,jc⟩:=h
    have e (w : Ω) : (∏ i∈groups,mean i (flags w i))=0 :=
      Finset.prod_eq_zero jm (small j jm jc _)
    simp_rw [e,integral_zero]
  · have hi : ∀ j∈groups,4 ≤ occ j := by
      intro j jm
      by_contra! e
      exact h ⟨j,jm,by omega⟩
    have hlow : 4*groups.card ≤ ∑ j∈groups,occ j := by
      simpa [Finset.sum_const,nsmul_eq_mul,Nat.mul_comm] using
        (Finset.sum_le_sum (s:=groups) hi)
    have k : groups.card=1 ∨ groups.card=2 := by have hp:=Finset.card_pos.mpr no_empty;omega
    rcases k with e|e
    · obtain ⟨i,rfl⟩:=Finset.card_eq_one.mp e
      simpa using one i (by simp)
    · obtain ⟨i,j,ne,rfl⟩:=Finset.card_eq_two.mp e
      simpa [ne] using two i (by simp) j (by simp) ne

end
end C186AT
