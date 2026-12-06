module
public import C186AT.Leaf

@[expose] public section

/-! Literal long partial leaf from original DRE09: a fresh branch coin
uses one of the already-present two independent payload words. No code or
mask is changed and the coin is not a new thinning of the code selection. -/
noncomputable section
namespace C186Environment
open Set Finset MeasureTheory ProbabilityTheory C186AR C186AS C186AT
open scoped Classical ENNReal C186AR C186AS
set_option backward.isDefEq.respectTransparency false
local instance : Fact (Nat.Prime 2) := ⟨by decide⟩

def zeroBranch (q : ℕ) : UnitRate :=
  ⟨(uniformAnyHigh q).real {0}, ENNReal.toReal_nonneg,
    (measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)).trans_eq probReal_univ⟩

theorem zero_branch_rate {q S : ℕ} (hq : 0 < q) (hS : S=2^q) :
    (zeroBranch q : ℝ)=1/(S:ℝ)^3 := by
  change ((uniformAnyHigh q) {0}).toReal=_
  rw [anyHigh_zero hq hS,ENNReal.toReal_inv,ENNReal.toReal_pow,
    ENNReal.toReal_natCast,one_div]

def choosePayload {S : ℕ} (b : Bool) (g : Grain S×Grain S) : Grain S :=
  if b then g.1 else g.2

theorem choose_payload_law {S : ℕ} (r : UnitRate) (Q₁ Q₀ : Measure (Grain S))
    [IsProbabilityMeasure Q₁] [IsProbabilityMeasure Q₀] :
    ((startCoin r).prod (Q₁.prod Q₀)).map (fun v=>choosePayload v.1 v.2)
      = (startCoin r {true}) • Q₁ + (startCoin r {false}) • Q₀ := by
  apply Measure.ext
  intro A hA
  rw [Measure.map_apply (measurable_of_finite _) hA,
    Measure.prod_apply (hA.preimage (measurable_of_finite _)), lintegral_fintype,
    Fintype.sum_bool, add_apply, smul_apply, smul_apply]
  have pre (b : Bool) : Prod.mk b ⁻¹' ((fun v : Bool×(Grain S×Grain S) =>
      choosePayload v.1 v.2) ⁻¹' A) = if b then A ×ˢ Set.univ else Set.univ ×ˢ A := by
    cases b <;> ext x <;> simp [choosePayload]
  simp only [pre, Bool.false_eq_true, ite_false, ite_true, Measure.prod_prod, measure_univ,
    mul_one, one_mul, smul_eq_mul]
  ac_rfl

theorem original_payload_mixture {q S : ℕ} (a : Fin S≃BinaryField q)
    (bit : BinaryRead q) :
    (startCoin (zeroBranch q) {true}) • flaggedWordLaw a bit +
      (startCoin (zeroBranch q) {false}) • unflaggedCodeLaw a bit =
      codeKernel a bit (uniformAnyHigh q) := by
  let μ := uniformAnyHigh q
  let E : Set (HighWord q) := {0}
  have mE : MeasurableSet E := measurableSet_singleton _
  have decomp : μ = μ E • Measure.dirac (0:HighWord q) +
      μ Eᶜ • uniformNonzeroHigh q := by
    calc
      _ = μ.restrict E + μ.restrict Eᶜ := (Measure.restrict_add_restrict_compl mE).symm
      _ = _ := by unfold E μ; rw [Measure.restrict_singleton,nonzeroHigh_is_restriction]
  have mass1 : startCoin (zeroBranch q) {true}=μ E := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top (startCoin (zeroBranch q)) {true}),
      ← measureReal_def,startCoin_true]
    change ENNReal.ofReal ((μ E).toReal)=μ E
    exact ENNReal.ofReal_toReal (measure_ne_top _ _)
  have mass0 : startCoin (zeroBranch q) {false}=μ Eᶜ := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top (startCoin (zeroBranch q)) {false}),
      ← measureReal_def,startCoin_false]
    change ENNReal.ofReal (1-μ.real E)=μ Eᶜ
    rw [← probReal_univ (μ:=μ),← measureReal_compl mE]
    exact ENNReal.ofReal_toReal (measure_ne_top _ _)
  rw [mass1,mass0]
  let plot := fun v : Bool×(BinaryField q×HighWord q) =>
    actualOddWord a bit v.1 v.2.1 v.2.2
  have mp : Measurable plot := measurable_of_finite _
  have zm : ((fairCoin.prod ((uniformField q).prod (Measure.dirac (0:HighWord q)))).map plot)
      = flaggedWordLaw a bit := by
    have f : Measurable (fun c : BinaryField q=>(c,(0:HighWord q))) :=
      measurable_id.prodMk measurable_const
    unfold flaggedWordLaw
    have chart : (fairCoin.prod (uniformField q)).map
        (Prod.map id (fun c : BinaryField q=>(c,(0:HighWord q)))) =
        fairCoin.prod ((uniformField q).map (fun c=>(c,(0:HighWord q)))) := by
      rw [←Measure.map_prod_map _ _ measurable_id f,Measure.map_id]
    rw [Measure.prod_dirac,←chart,Measure.map_map mp (measurable_id.prodMap f)]
    rfl
  change _=((fairCoin.prod ((uniformField q).prod μ)).map plot)
  conv_rhs => rw [decomp]
  rw [Measure.prod_add,Measure.prod_smul_right,Measure.prod_smul_right,
    Measure.prod_add,Measure.prod_smul_right,Measure.prod_smul_right,
    Measure.map_add _ _ mp,Measure.map_smul _ mp.aemeasurable,
    Measure.map_smul _ mp.aemeasurable,zm]
  rfl

theorem native_fresh_payload_law {q S : ℕ} (a : Fin S≃BinaryField q) (bit : BinaryRead q) :
    ((startCoin (zeroBranch q)).prod ((flaggedWordLaw a bit).prod (unflaggedCodeLaw a bit))).map
        (fun v=>choosePayload v.1 v.2) = codeKernel a bit (uniformAnyHigh q) := by
  rw [choose_payload_law, original_payload_mixture]

theorem native_frozen_leaf_walsh {q S : ℕ} (a : Fin S≃BinaryField q)
    (bit : BinaryRead q) (hb : bit≠0) (f : Bool) (s : Finset (Fin S))
    (nonempty : s.Nonempty) (small : s.card≤2) :
    ∫ w,ws s w ∂(if f then flaggedWordLaw a bit else unflaggedCodeLaw a bit)=0 := by
  cases f
  · simpa only [Bool.false_eq_true,ite_false,unflaggedCodeLaw,codeKernel] using
      literal_conditioned_three_walsh a bit hb (uniformNonzeroHigh q) s nonempty
        (small.trans (by decide))
  · simpa only [ite_true, moment] using
      literal_flagged_three a bit hb s nonempty (small.trans (by decide))

end C186Environment
