module
public import C186AT.Mixed

@[expose] public section


/-! The literal sparse flag-one emission law on a complete prefix.
Only the orientation and low coefficient are sampled here, and the
independent per-start draws are the existing native leaf tapes. -/
namespace C186AW
open Set Finset MeasureTheory ProbabilityTheory C186AR C186AS C186AT
open scoped Classical ENNReal C186AR C186AS
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4900000
local instance sparsePrimeTwo : Fact (Nat.Prime 2) := ⟨by decide⟩

def quietWord {S : ℕ} (w : Grain S) : Bool := decide (∀ i,w i=false)

private theorem affine_quiet_iff {q S : ℕ} (site : Fin S≃BinaryField q)
    (bit : BinaryRead q) (hb : bit≠0) (A : Bool) (a : BinaryField q) :
    quietWord (actualOddWord site bit A a 0)=true ↔ A=false ∧ a=0 := by
  have z : actualOddWord site bit A a 0=fun i=>xor A (decide (bit (a*site i)=1)) := by
    funext i
    simp [actualOddWord]
  rw [quietWord,z,decide_eq_true_eq]
  constructor
  · intro H
    have e := H (site.symm 0)
    simp only [Equiv.apply_symm_apply,mul_zero,map_zero,zero_ne_one,decide_false,Bool.xor_false] at e
    refine ⟨e,?_⟩
    by_contra a0
    apply hb
    ext x
    have u := H (site.symm (a⁻¹*x))
    change (A ^^ decide (bit (a*site (site.symm (a⁻¹*x)))=1))=false at u
    rw [e,Equiv.apply_symm_apply,←mul_assoc,mul_inv_cancel₀ a0,one_mul,Bool.false_xor,
      decide_eq_false_iff_not] at u
    have d : ∀ y : ZMod 2,y=0 ∨ y=1 := by decide
    rcases d (bit x) with H0|H1
    · exact H0
    · exact (u H1).elim
  · rintro ⟨rfl,rfl⟩ i
    simp

/-- A complete flag-one prefix is zero with its exact original
probability 1/(2*S), not the older four-wise constant orientation law. -/
theorem flagged_quiet_mass {q S : ℕ} (hq : 0<q) (hS : S=2^q)
    (site : Fin S≃BinaryField q) (bit : BinaryRead q) (hb : bit≠0) :
    flaggedWordLaw site bit {w | quietWord w=true}= (2*(S:ℝ≥0∞))⁻¹ := by
  let D : Set (Grain S) := {w | quietWord w=true}
  have mD : MeasurableSet D := (Set.toFinite D).measurableSet
  have ef : (fun w : Bool×BinaryField q=>actualOddWord site bit w.1 w.2 0) ⁻¹' D =
      ({false}:Set Bool) ×ˢ ({0}:Set (BinaryField q)) := by
    ext w
    exact affine_quiet_iff site bit hb _ _
  change flaggedWordLaw site bit D=_
  rw [flaggedWordLaw,Measure.map_apply (measurable_of_finite _) mD,ef,Measure.prod_prod,
    C186AT.fairCoin_atom]
  have v : uniformField q {0}=(S:ℝ≥0∞)⁻¹ := by
    unfold uniformField
    rw [Measure.uniformOfFinset_apply_singleton_of_mem (mem_univ _),Finset.card_univ,
      show Fintype.card (BinaryField q)=S by rw [Fintype.card_eq_nat_card,hS,GaloisField.card 2 q hq.ne']]
  rw [v,ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _)) (Or.inl (by norm_num))]
  norm_num

def pureUnit (S : ℕ) (hs : 0<S) : UnitRate :=
  ⟨1/(2*(S:ℝ)),by positivity,(div_le_one (by positivity)).mpr (by
    have e : (1:ℝ)≤S := by exact_mod_cast hs
    linarith)⟩

theorem flagged_quiet_coin {q S : ℕ} (hq : 0<q) (hS : S=2^q) (hs : 0<S)
    (site : Fin S≃BinaryField q) (bit : BinaryRead q) (hb : bit≠0) :
    (flaggedWordLaw site bit).map quietWord=startCoin (pureUnit S hs) := by
  apply bool_measure_eq_of_true
  rw [Measure.map_apply (measurable_of_finite _) (measurableSet_singleton _)]
  change flaggedWordLaw site bit {w | quietWord w=true} = _
  rw [flagged_quiet_mass hq hS site bit hb]
  have e : startCoin (pureUnit S hs) {true}=
      ENNReal.ofReal ((startCoin (pureUnit S hs)).real {true}) :=
    (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  rw [e,startCoin_true]
  change (2*(S:ℝ≥0∞))⁻¹=ENNReal.ofReal (1/(2*(S:ℝ)))
  rw [ENNReal.ofReal_div_of_pos (show 0<2*(S:ℝ) by positivity),
    ENNReal.ofReal_one,ENNReal.ofReal_mul (show 0≤(2:ℝ) by norm_num),ENNReal.ofReal_natCast]
  norm_num [one_div]

/-- At distinct physical starts, the original native leaf tape's
unused flag-one words have exactly the iid pure-prefix coin law.
This does not treat correlated root flags as independent. -/
theorem actual_pure_prefix_coins (C : Config R) {q : ℕ} (hq : 0<q)
    (hS : C.width=2^q) (bit : BinaryRead q) (hb : bit≠0)
    {J : Type*} [Fintype J] {sites : J→ℤ} (inj : Function.Injective sites) :
    let a := actualFields q hq C.width hS
    (leafFieldLaw C (flaggedWordLaw a bit) (unflaggedCodeLaw a bit)).map
      (fun w i=>quietWord ((w (sites i)).2.1)) =
        Measure.pi (fun _ : J=>startCoin (pureUnit C.width C.positiveWidth)) := by
  dsimp only
  let a := actualFields q hq C.width hS
  let Q₁ := flaggedWordLaw a bit
  let Q₀ := unflaggedCodeLaw a bit
  let U := leafSampleLaw C Q₁ Q₀
  let f (z : LeafSample C.width) := quietWord z.2.1
  have m : Measurable f := measurable_of_finite _
  have m' : Measurable (fun (z : J→LeafSample C.width) i=>f (z i)) :=
    Measurable.of_eval fun _=>m.comp (measurable_pi_apply _)
  have mr : Measurable (fun (w : LeafField C) (i : J)=>w (sites i)) :=
    Measurable.of_eval fun _=>measurable_pi_apply _
  change ((iid ℤ U).map ((fun (z : J→LeafSample C.width) i=>f (z i)) ∘
    (fun (w : LeafField C) i=>w (sites i))))=_
  rw [←Measure.map_map m' mr,iid_read U inj]
  have core : U.map f=startCoin (pureUnit C.width C.positiveWidth) := by
    change U.map ((quietWord ∘ Prod.fst) ∘ Prod.snd)=_
    rw [←Measure.map_map ((measurable_of_finite quietWord).comp measurable_fst) measurable_snd]
    dsimp only [U,leafSampleLaw]
    rw [Measure.map_snd_prod,measure_univ,one_smul,
      ←Measure.map_map (measurable_of_finite quietWord) measurable_fst,Measure.map_fst_prod,
      measure_univ,one_smul]
    exact flagged_quiet_coin hq hS C.positiveWidth a bit hb
  unfold iid
  rw [Measure.infinitePi_map_pi _ (fun _=>m),core,Measure.infinitePi_eq_pi]

end
end C186AW
