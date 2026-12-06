module
public import C186AS.Contact
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.FieldTheory.Finite.GaloisField

@[expose] public section


/-! The literal §06A native eight-wise *emission* kernels and geometric
thresholds. This file does not assert an unproved four/eight-site Walsh
bound for the infinite mixed material. -/
namespace C186AS
open Set Finset MeasureTheory MeasureTheory.Measure ProbabilityTheory C186AR C186AL
open scoped Classical ENNReal C186AR C186AS
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3800000

local instance primeTwo : Fact (Nat.Prime 2) := ⟨by decide⟩

abbrev BinaryField (q : ℕ) := GaloisField 2 q

instance codecFieldFintype (q : ℕ) : Fintype (BinaryField q) := Fintype.ofFinite _

scoped instance codecFieldMeasurable (q : ℕ) : MeasurableSpace (BinaryField q) := ⊤
scoped instance codecFieldSingleton (q : ℕ) : MeasurableSingletonClass (BinaryField q) := ⟨fun _=>by trivial⟩

def actualFields (q : ℕ) (h : 0 < q) (S : ℕ) (e : S=2^q) : Fin S≃BinaryField q :=
  (Fintype.equivFinOfCardEq (show Fintype.card (BinaryField q)=S by
    rw [Fintype.card_eq_nat_card,e,GaloisField.card 2 q h.ne'])).symm

abbrev BinaryRead (q : ℕ) := BinaryField q →ₗ[ZMod 2] ZMod 2
abbrev HighWord (q : ℕ) := Fin 3→BinaryField q

def actualOddWord {q S : ℕ} (site : Fin S≃BinaryField q) (bit : BinaryRead q)
    (A : Bool) (c₁ : BinaryField q) (high : HighWord q) : Grain S :=
  fun j=>xor A (decide (bit (c₁*(site j)+high 0*(site j)^3+
    high 1*(site j)^5+high 2*(site j)^7)=1))

theorem uniformSet_probability {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    {A : Finset X} (h : A.Nonempty) : IsProbabilityMeasure (uniformOfFinset A) := by
  constructor
  rw [Measure.uniformOfFinset_apply]
  simp only [Set.mem_univ,Finset.filter_true]
  exact ENNReal.div_self (by exact_mod_cast (Finset.card_pos.mpr h).ne') (ENNReal.natCast_ne_top _)

def uniformField (q : ℕ) : Measure (BinaryField q) := uniformOfFinset univ

instance uniformField_prob (q : ℕ) : IsProbabilityMeasure (uniformField q) :=
  uniformSet_probability ⟨0,mem_univ _⟩

def eligibleHigh (q : ℕ) : Finset (HighWord q) := univ.erase 0

theorem eligibleHigh_nonempty (q : ℕ) : (eligibleHigh q).Nonempty := by
  refine ⟨fun _=>1,Finset.mem_erase.mpr ⟨?_,mem_univ _⟩⟩
  intro H
  exact one_ne_zero (congrFun H (0:Fin 3))

def uniformNonzeroHigh (q : ℕ) : Measure (HighWord q) := uniformOfFinset (eligibleHigh q)

instance uniformNonzeroHigh_prob (q : ℕ) : IsProbabilityMeasure (uniformNonzeroHigh q) :=
  uniformSet_probability (eligibleHigh_nonempty q)

def uniformAnyHigh (q : ℕ) : Measure (HighWord q) := uniformOfFinset univ

instance uniformAnyHigh_prob (q : ℕ) : IsProbabilityMeasure (uniformAnyHigh q) :=
  uniformSet_probability ⟨0,mem_univ _⟩

theorem anyHigh_zero {q S : ℕ} (hq : 0 < q) (hS : S=2^q) :
    (uniformAnyHigh q) {0} = ((S:ℝ≥0∞)^3)⁻¹ := by
  unfold uniformAnyHigh
  rw [uniformOfFinset_apply_singleton_of_mem (mem_univ _),Finset.card_univ,Fintype.card_fun,
      Fintype.card_fin,show Fintype.card (BinaryField q)=S by
        rw [Fintype.card_eq_nat_card,hS,GaloisField.card 2 q hq.ne']]
  simp

theorem nonzeroHigh_is_restriction (q : ℕ) :
    (uniformAnyHigh q).restrict ({0}:Set (HighWord q))ᶜ =
      ((uniformAnyHigh q) ({0}:Set (HighWord q))ᶜ) • uniformNonzeroHigh q := by
  apply Measure.ext_of_singleton
  intro c
  by_cases h : c=0
  · subst c
    simp [Measure.restrict_apply,uniformNonzeroHigh,eligibleHigh]
  · have hz : c∈eligibleHigh q := Finset.mem_erase.mpr ⟨h,mem_univ _⟩
    have H : {c}∩({0}:Set (HighWord q))ᶜ={c} := by ext x; simp [h] <;> rintro rfl <;> exact h
    have hc : ((eligibleHigh q).card:ℝ≥0∞)≠0 := by
      exact_mod_cast (Finset.card_pos.mpr (eligibleHigh_nonempty q)).ne'
    rw [Measure.restrict_apply (measurableSet_singleton _),H,Measure.smul_apply,smul_eq_mul,
        uniformNonzeroHigh,uniformOfFinset_apply_singleton_of_mem hz]
    let a : ℝ≥0∞ := (eligibleHigh q).card
    let d : ℝ≥0∞ := (Finset.univ : Finset (HighWord q)).card
    have F : (uniformAnyHigh q) ({0}:Set (HighWord q))ᶜ = a/d := by
      unfold uniformAnyHigh
      refine (Measure.uniformOfFinset_apply _).trans ?_
      refine congrArg (fun t : Finset (HighWord q)=>(t.card:ℝ≥0∞)/d) ?_
      ext x
      simp [eligibleHigh]
    rw [F]
    unfold uniformAnyHigh
    rw [uniformOfFinset_apply_singleton_of_mem (mem_univ _),div_eq_mul_inv]
    change d⁻¹=(a*d⁻¹)*a⁻¹
    symm
    calc
      _ = (a*a⁻¹)*d⁻¹ := by ac_rfl
      _ = _ := by rw [ENNReal.mul_inv_cancel hc (ENNReal.natCast_ne_top _),one_mul]

theorem anyHigh_independent_fields (q : ℕ) :
    uniformAnyHigh q=Measure.pi (fun _ : Fin 3=>uniformField q) := by
  apply Measure.ext_of_singleton
  intro f
  rw [Measure.pi_singleton]
  unfold uniformAnyHigh uniformField
  rw [Measure.uniformOfFinset_apply_singleton_of_mem (mem_univ _)]
  simp only [Measure.uniformOfFinset_apply_singleton_of_mem (mem_univ _),Finset.card_univ,Fintype.card_fun,
      Fintype.card_fin,Finset.prod_const,ENNReal.inv_pow,Nat.cast_pow]

theorem actual_reference_flag_mass {q S s : ℕ} (hq : 0 < q) (hS : S=2^q) (δ : UnitRate)
    (hp : flagP s=(δ:ℝ)/(S:ℝ)^3) :
    ((startCoin δ).prod (uniformAnyHigh q)).real (({true}:Set Bool) ×ˢ ({0}:Set (HighWord q)))=
      flagP s := by
  rw [measureReal_prod_prod,startCoin_true,measureReal_def,anyHigh_zero hq hS,
      ENNReal.toReal_inv,ENNReal.toReal_pow,ENNReal.toReal_natCast,hp]
  exact (div_eq_mul_inv _ _).symm

def nativeBinaryRead (q : ℕ) (h : 0 < q) : BinaryRead q :=
  (Module.finBasisOfFinrankEq (R:=ZMod 2) (M:=BinaryField q)
    (GaloisField.finrank 2 h.ne')).coord ⟨0,h⟩

theorem nativeBinaryRead_nonzero (q : ℕ) (h : 0 < q) :
    nativeBinaryRead q h≠0 := by
  let b := Module.finBasisOfFinrankEq (R:=ZMod 2) (M:=BinaryField q)
    (GaloisField.finrank 2 h.ne')
  intro E
  have H := DFunLike.congr_fun E (b ⟨0,h⟩)
  change b.coord ⟨0,h⟩ (b ⟨0,h⟩)=0 at H
  simp [Module.Basis.coord_apply] at H

def flaggedWordLaw {q S : ℕ} (site : Fin S≃BinaryField q) (bit : BinaryRead q) : Measure (Grain S) :=
  (fairCoin.prod (uniformField q)).map (fun w=>actualOddWord site bit w.1 w.2 0)

instance flaggedWordLaw_prob {q S : ℕ} (site : Fin S≃BinaryField q) (bit : BinaryRead q) :
    IsProbabilityMeasure (flaggedWordLaw site bit) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_of_finite _).aemeasurable).2 inferInstance

def unflaggedCodeLaw {q S : ℕ} (site : Fin S≃BinaryField q) (bit : BinaryRead q) : Measure (Grain S) :=
  (fairCoin.prod ((uniformField q).prod (uniformNonzeroHigh q))).map
    (fun w=>actualOddWord site bit w.1 w.2.1 w.2.2)

instance unflaggedCodeLaw_prob {q S : ℕ} (site : Fin S≃BinaryField q) (bit : BinaryRead q) :
    IsProbabilityMeasure (unflaggedCodeLaw site bit) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_of_finite _).aemeasurable).2 inferInstance

def markerLength (H S D : ℕ) (i : Fin (D+1)) : ℝ :=
  (S:ℝ)*((H:ℝ)/(S:ℝ))^((i.val:ℝ)/(D:ℝ))

theorem markerLength_ge {H S D : ℕ} (hs : 0 < S) (hHS : S ≤ H) (i : Fin (D+1)) :
    (S:ℝ) ≤ markerLength H S D i := by
  have base : (1:ℝ) ≤ (H:ℝ)/(S:ℝ) := (le_div_iff₀ (by exact_mod_cast hs)).2 (by rw [one_mul]; exact_mod_cast hHS)
  unfold markerLength
  exact le_mul_of_one_le_right (Nat.cast_nonneg _) (Real.one_le_rpow base (by positivity))

def actualThreshold {H S : ℕ} (hs : 0 < S) (hHS : S ≤ H) (D : ℕ) (i : Fin (D+1)) : UnitRate :=
  ⟨1/markerLength H S D i,by
    have p : (0:ℝ) < S := by exact_mod_cast hs
    exact div_nonneg zero_le_one (p.le.trans (markerLength_ge hs hHS i)),by
    have s1 : (1:ℝ) ≤ S := by exact_mod_cast hs
    have h := s1.trans (markerLength_ge hs hHS i)
    exact (div_le_one (zero_lt_one.trans_le h)).2 h⟩

theorem actualThreshold_descending {H S D : ℕ} (hs : 0 < S) (hHS : S ≤ H) :
    Descending (actualThreshold hs hHS D) := by
  intro i j ij
  apply one_div_le_one_div_of_le
  · exact (show (0:ℝ) < S by exact_mod_cast hs).trans_le (markerLength_ge hs hHS i)
  · unfold markerLength
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    have base : (1:ℝ) ≤ (H:ℝ)/(S:ℝ) := (le_div_iff₀ (by exact_mod_cast hs)).2 (by rw [one_mul]; exact_mod_cast hHS)
    exact Real.rpow_le_rpow_of_exponent_le base
      (div_le_div_of_nonneg_right (by exact_mod_cast ij) (Nat.cast_nonneg _))

theorem actualThreshold_pos {H S D : ℕ} (hs : 0 < S) (hHS : S ≤ H) (i : Fin (D+1)) :
    0 < (actualThreshold hs hHS D i:ℝ) :=
  one_div_pos.mpr ((show (0:ℝ) < S by exact_mod_cast hs).trans_le (markerLength_ge hs hHS i))

theorem actualThreshold_bottom {H S D : ℕ} (hs : 0 < S) (hHS : S ≤ H) :
    (actualThreshold hs hHS D 0:ℝ)=1/(S:ℝ) := by
  change 1/markerLength H S D 0=_
  simp [markerLength]

def originalConfig (H S D s : ℕ) (hs : 0 < S) (hHS : S ≤ H)
    (s0 : 0 < s) (δ : UnitRate) (hp : flagP s=(δ:ℝ)/(S:ℝ)^3)
    (b η : ℝ) (b0 : 0 < b) (b1 : b < 1) (η0 : 0 ≤ η) : Config D where
  s:=s
  s0:=s0
  width:=S
  positiveWidth:=hs
  delta:=δ
  pBelow:=by
    rw [hp]
    have h : (1:ℝ) ≤ S := by exact_mod_cast hs
    exact div_le_self δ.property.1 (one_le_pow₀ h)
  b:=b
  b0:=b0
  b1:=b1
  eta:=η
  eta0:=η0
  rates:=actualThreshold hs hHS D
  descending:=actualThreshold_descending hs hHS
  topPositive:=actualThreshold_pos hs hHS _
  bottom:=actualThreshold_bottom hs hHS

def originalEightMarked (C : Config D) (q : ℕ) (hq : 0 < q) (hS : C.width=2^q)
    (bit : BinaryRead q) : MarkLayer :=
  let e:=actualFields q hq C.width hS
  sparseMarked C (flaggedWordLaw e bit) (unflaggedCodeLaw e bit)

abbrev SparseSequence := (ℕ×ℕ)→ℤ→Option Bool

def sparseGridLaw (L : ℕ→ℕ→MarkLayer) : Measure SparseSequence :=
  Measure.infinitePi (fun j : ℕ×ℕ=>(L j.1 j.2).law)

instance sparseGridLaw_prob (L : ℕ→ℕ→MarkLayer) : IsProbabilityMeasure (sparseGridLaw L) := by
  let _ := fun j : ℕ×ℕ=>(L j.1 j.2).prob
  unfold sparseGridLaw
  infer_instance

def gridTouch (a : ℤ) (M j R : ℕ) : Set SparseSequence :=
  (fun w=>w (j,R))⁻¹' windowHit a M

theorem gridTouch_exact (L : ℕ→ℕ→MarkLayer) (a : ℤ) (M j R : ℕ) :
    sparseGridLaw L (gridTouch a M j R)=(L j R).law (windowHit a M) := by
  let _ := fun x : ℕ×ℕ=>(L x.1 x.2).prob
  have mf : Measurable (fun w : SparseSequence=>w (j,R)) := measurable_pi_apply (j,R)
  unfold gridTouch
  rw [←Measure.map_apply (μ:=sparseGridLaw L) mf (windowHit_measurable _ _)]
  unfold sparseGridLaw
  rw [Measure.infinitePi_map_eval]

def originalSparseFamily (C : (j R : ℕ)→Config R) (q : ℕ→ℕ)
    (hq : ∀ j,0 < q j) (hS : ∀ j R,(C j R).width=2^(q j))
    (bit : (j : ℕ)→BinaryRead (q j)) : ℕ→ℕ→MarkLayer :=
  fun j R=>originalEightMarked (C j R) (q j) (hq j) (hS j R) (bit j)

theorem original_sparse_guarded_scale_tail (C : (j R : ℕ)→Config R) (q : ℕ→ℕ)
    (hq : ∀ j,0 < q j) (hS : ∀ j R,(C j R).width=2^(q j)) (bit : (j : ℕ)→BinaryRead (q j))
    (depths : ℕ→Finset ℕ) (b0 c : ℝ) (bpos : 0 ≤ b0) (cpos : 0 ≤ c)
    {J M : ℕ} (hJ : 2 ≤ J) (hM : (M:ℝ) ≤ c*(J:ℝ)) (a : ℤ)
    (widths : ∀ j R,R∈depths j→(C j R).width=sparseWidth j)
    (δcap : ∀ j R,R∈depths j→(↑(C j R).delta:ℝ) ≤
      sparseBudget b0 j R*(1+(sparseWidth j:ℝ))^(-(C j R).eta)) :
    sparseGridLaw (originalSparseFamily C q hq hS bit)
      (⋃ k : ℕ,⋃ R∈depths (J+k),gridTouch a M (J+k) R) ≤
      ENNReal.ofReal (4*(1+c)*b0/(J:ℝ)) := by
  apply sparse_later_contact _ depths (fun j R=>(C j R).delta) (gridTouch a M) b0 c bpos cpos hJ hM
  · intro j R m
    exact ⟨(C j R).delta.property.1,
      sparseBudget_of_literal_cap bpos (C j R).eta0 (δcap j R m)⟩
  · intro j R m
    rw [gridTouch_exact]
    have H := (originalSparseFamily C q hq hS bit j R).touch a M
    change _ ≤ ENNReal.ofReal ((C j R).delta*(1+(M:ℝ)/sparseWidth j))
    change _ ≤ ENNReal.ofReal ((C j R).delta*(1+(M:ℝ)/(C j R).width)) at H
    rw [widths j R m] at H
    exact H

end
end C186AS
