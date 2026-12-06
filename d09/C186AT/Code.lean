module
public import C186AS.Original
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Tactic.FinCases

@[expose] public section


/-! Native finite characteristic-two code; finite fields are the actual
fields of §06 rather than replaced by a stipulated Walsh law. -/
namespace C186AT
open Set Finset MeasureTheory MeasureTheory.Measure ProbabilityTheory C186AR C186AS
open scoped Classical ENNReal C186AR C186AS
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 4200000

local instance primeTwo : Fact (Nat.Prime 2) := ⟨by decide⟩

def sign (b : Bool) : ℝ := if b then -1 else 1

def ws {I : Type*} (s : Finset I) (x : I→Bool) : ℝ := ∏ i∈s,sign (x i)

theorem sign_abs (b : Bool) : |sign b|=1 := by cases b <;> norm_num [sign]

theorem ws_abs {I : Type*} (s : Finset I) (x : I→Bool) : |ws s x|=1 := by
  rw [ws,Finset.abs_prod]
  simp [sign_abs]

theorem ws_measurable {I : Type*} (s : Finset I) : Measurable (ws s) :=
  Finset.measurable_fun_prod _ (fun i _=>(measurable_of_finite sign).comp (measurable_pi_apply i))

def parityPhase (z : ZMod 2) : ℝ := if z=0 then 1 else -1
def boolParity (b : Bool) : ZMod 2 := if b then 1 else 0

theorem phase_add (a b : ZMod 2) :
    parityPhase (a+b)=parityPhase a*parityPhase b := by
  fin_cases a <;> fin_cases b <;> norm_num [parityPhase] <;> rfl

theorem phase_one : parityPhase (1:ZMod 2)=(-1:ℝ) := by norm_num [parityPhase]

theorem native_phase_bit (A : Bool) (v : ZMod 2) :
    sign (xor A (decide (v=1)))=parityPhase (boolParity A+v) := by
  cases A <;> fin_cases v <;> norm_num [sign,boolParity,parityPhase] <;> rfl

theorem phase_sum {I : Type*} (s : Finset I) (f : I→ZMod 2) :
    parityPhase (∑ i∈s,f i)=∏ i∈s,parityPhase (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [parityPhase]
  | insert i s ih h =>
    rw [sum_insert ih,prod_insert ih,phase_add,h]

def powerSum {I F : Type*} [Semiring F] (s : Finset I) (x : I→F) (e : ℕ) : F :=
  ∑ i∈s,(x i)^e

theorem twice_powerSum {I F : Type*} [CommRing F] [CharP F 2]
    (s : Finset I) (x : I→F) (e : ℕ) :
    powerSum s x (e*2)=(powerSum s x e)^2 := by
  unfold powerSum
  simp only [pow_mul,←frobenius_def]
  exact (map_sum (frobenius F 2) _ _).symm

theorem vandermonde_power_nonzero {F : Type*} [Field F] [CharP F 2] {n : ℕ}
    (x : Fin n→F) (inj : Function.Injective x) (ne : 0<n)
    {E : ℕ} (hE : n≤E) (hh : ∀ j : Fin E,∑ i : Fin n,(x i)^j.val=0) : False := by
  have hdet := (Matrix.det_vandermonde_ne_zero_iff (v:=x)).2 inj
  have C : Matrix.vecMul (fun _ : Fin n=>(1:F)) (Matrix.vandermonde x)=0 := by
    funext j
    simpa [Matrix.vecMul,dotProduct,Matrix.vandermonde_apply] using
      hh ⟨j.val,j.isLt.trans_le hE⟩
  have K := Matrix.eq_zero_of_vecMul_eq_zero hdet C
  exact one_ne_zero (congrFun K ⟨0,ne⟩)

theorem native_odd_sums_nonzero {I F : Type*} [Field F] [CharP F 2]
    (s : Finset I) (x : I→F) (inj : Set.InjOn x (s:Set I)) (hn : s.Nonempty)
    (h8 : s.card≤8) (ev : Even s.card) :
    powerSum s x 1≠0 ∨ powerSum s x 3≠0 ∨ powerSum s x 5≠0 ∨ powerSum s x 7≠0 := by
  by_contra! Q
  obtain ⟨o,t,f,v⟩:=Q
  have p0 : powerSum s x 0=0 := by
    obtain ⟨k,hk⟩:=ev
    have e : s.card=2*k := by omega
    simp only [powerSum,pow_zero,Finset.sum_const,nsmul_eq_mul,mul_one,e,Nat.cast_mul,Nat.cast_ofNat]
    rw [show (2:F)=0 from CharP.cast_eq_zero F 2,zero_mul]
  have p2 : powerSum s x 2=0 := by rw [show 2=1*2 by decide,twice_powerSum,o,zero_pow (by decide)]
  have p4 : powerSum s x 4=0 := by rw [show 4=2*2 by decide,twice_powerSum,p2,zero_pow (by decide)]
  have p6 : powerSum s x 6=0 := by rw [show 6=3*2 by decide,twice_powerSum,t,zero_pow (by decide)]
  let e : Fin s.card≃s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
  have hinj : Function.Injective (fun i=>x (e i).val) := by
    intro i j h
    exact e.injective (Subtype.ext (inj (e i).property (e j).property h))
  refine vandermonde_power_nonzero _ hinj (Finset.card_pos.mpr hn) h8 ?_
  intro j
  have E : (∑ i : Fin s.card,x (e i).val ^ j.val)=powerSum s x j.val := by
    unfold powerSum
    rw [←Finset.sum_attach s (fun i=>x i^j.val)]
    simpa only [Finset.univ_eq_attach] using e.sum_comp (fun i : s=>x i.val^j.val)
  rw [E]
  fin_cases j <;> assumption

theorem binary_sign_surjectivity {q : ℕ} {bit : BinaryRead q} (h : bit≠0)
    {s : BinaryField q} (hs : s≠0) : ∃ d,bit (d*s)=1 := by
  have b : ∃ x, bit x≠0 := by
    by_contra! K
    apply h
    ext x
    exact K x
  obtain ⟨x,hx⟩:=b
  have e : bit x=1 := by
    generalize bit x = y at hx ⊢
    fin_cases y <;> first | exact (hx rfl).elim | rfl
  refine ⟨x/s,?_⟩
  rwa [div_mul_cancel₀ _ hs]

def linearScore {q S : ℕ} (site : Fin S≃BinaryField q) (s : Finset (Fin S))
    (u : BinaryField q) (h : HighWord q) : BinaryField q :=
  u*powerSum s site 1+h 0*powerSum s site 3+h 1*powerSum s site 5+h 2*powerSum s site 7

theorem actual_word_walsh_phase {q S : ℕ} (site : Fin S≃BinaryField q) (bit : BinaryRead q)
    (s : Finset (Fin S)) (A : Bool) (u : BinaryField q) (h : HighWord q) :
    ws s (actualOddWord site bit A u h)=
      parityPhase ((s.card:ZMod 2)*boolParity A+bit (linearScore site s u h)) := by
  unfold ws actualOddWord
  simp_rw [native_phase_bit]
  rw [←phase_sum,Finset.sum_add_distrib]
  simp only [Finset.sum_const,nsmul_eq_mul]
  have E : (∑ i∈s,bit (u*(site i)+h 0*(site i)^3+h 1*(site i)^5+h 2*(site i)^7)) =
      bit (linearScore site s u h) := by
    rw [←_root_.map_sum]
    congr 1
    unfold linearScore powerSum
    simp only [Finset.sum_add_distrib,Finset.mul_sum,pow_one]
  rw [E]

theorem uniformFull_translate {X : Type*} [AddGroup X] [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (d : X) :
    MeasurePreserving (fun x=>x+d) (uniformOfFinset (Finset.univ:Finset X))
      (uniformOfFinset (Finset.univ:Finset X)) := by
  refine ⟨measurable_of_finite _,?_⟩
  apply Measure.ext_of_singleton
  intro a
  have E : (fun x : X=>x+d) ⁻¹' {a}={a-d} := by
    ext x
    exact (eq_sub_iff_add_eq).symm
  rw [Measure.map_apply (measurable_of_finite _) (measurableSet_singleton _),E]
  simp only [uniformOfFinset_apply_singleton_of_mem (mem_univ _)]

theorem cancel_integral {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X→ℝ} {g : X→X} (pres : MeasurePreserving g μ μ)
    (m : Measurable f) (anti : ∀ x,f (g x)=-f x) : ∫ x,f x ∂μ=0 := by
  have H := integral_map (μ:=μ) pres.measurable.aemeasurable m.aestronglyMeasurable
  rw [pres.map_eq] at H
  simp_rw [anti] at H
  rw [integral_neg] at H
  linarith

theorem fairCoin_flip_preserving :
    MeasurePreserving not fairCoin fairCoin := by
  refine ⟨measurable_of_finite _,?_⟩
  apply Measure.ext_of_singleton
  intro b
  have E : (fun b : Bool=> !b) ⁻¹' {b}={ !b} := by
    ext x
    cases x <;> cases b <;> simp
  have one : ∀ x : Bool,fairCoin {x}=1/2 := by
    intro x
    have H:=ENNReal.ofReal_toReal (measure_ne_top fairCoin ({x}:Set Bool))
    cases x with
    | true =>
      change ENNReal.ofReal (fairCoin.real {true})=_ at H
      rw [show fairCoin.real {true}=1/2 from startCoin_true _] at H
      rw [←H]
      norm_num [ENNReal.ofReal_div_of_pos (by norm_num : 0 < (2:ℝ))]
    | false =>
      change ENNReal.ofReal (fairCoin.real {false})=_ at H
      rw [show fairCoin.real {false}=1-(1/2:ℝ) from startCoin_false _] at H
      rw [←H]
      norm_num [ENNReal.ofReal_div_of_pos (by norm_num : 0 < (2:ℝ))]
  rw [Measure.map_apply (measurable_of_finite _) (measurableSet_singleton _),E,one,one]

def codeKernel {q S : ℕ} (site : Fin S≃BinaryField q) (bit : BinaryRead q)
    (ν : Measure (HighWord q)) [IsProbabilityMeasure ν] : Measure (Grain S) :=
  (fairCoin.prod ((uniformField q).prod ν)).map (fun w=>actualOddWord site bit w.1 w.2.1 w.2.2)

instance codeKernel_prob {q S : ℕ} (site : Fin S≃BinaryField q) (bit : BinaryRead q)
    (ν : Measure (HighWord q)) [IsProbabilityMeasure ν] : IsProbabilityMeasure (codeKernel site bit ν) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_of_finite _).aemeasurable).2 inferInstance

theorem codeKernel_walsh_odd {q S : ℕ} (site : Fin S≃BinaryField q) (bit : BinaryRead q)
    (ν : Measure (HighWord q)) [IsProbabilityMeasure ν] (s : Finset (Fin S)) (h : Odd s.card) :
    (∫ x,ws s x ∂codeKernel site bit ν)=0 := by
  unfold codeKernel
  rw [integral_map (measurable_of_finite _).aemeasurable (ws_measurable s).aestronglyMeasurable]
  apply cancel_integral (fairCoin_flip_preserving.prod
      (MeasurePreserving.id ((uniformField q).prod ν))) (measurable_of_finite _)
  intro w
  change ws s (actualOddWord site bit (!w.1) w.2.1 w.2.2)=
    -ws s (actualOddWord site bit w.1 w.2.1 w.2.2)
  have card : (s.card:ZMod 2)=1 := by
    obtain ⟨k,hk⟩:=h
    have E : s.card=2*k+1 := by omega
    rw [E,Nat.cast_add,Nat.cast_mul,show (↑(2:ℕ):ZMod 2)=0 from rfl,zero_mul,zero_add,Nat.cast_one]
  simp only [actual_word_walsh_phase,card,one_mul]
  cases b : w.1 <;> simp [b,boolParity,phase_add,phase_one]

theorem codeKernel_walsh_low_sum {q S : ℕ} (site : Fin S≃BinaryField q) (bit : BinaryRead q)
    (hb : bit≠0) (ν : Measure (HighWord q)) [IsProbabilityMeasure ν]
    (s : Finset (Fin S)) (h : powerSum s site 1≠0) :
    (∫ x,ws s x ∂codeKernel site bit ν)=0 := by
  obtain ⟨d,hd⟩:=binary_sign_surjectivity hb h
  unfold codeKernel
  rw [integral_map (measurable_of_finite _).aemeasurable (ws_measurable s).aestronglyMeasurable]
  refine cancel_integral ((MeasurePreserving.id fairCoin).prod
      ((uniformFull_translate d).prod (MeasurePreserving.id ν))) (measurable_of_finite _) ?_
  intro w
  change ws s (actualOddWord site bit w.1 (w.2.1+d) w.2.2)=
    -ws s (actualOddWord site bit w.1 w.2.1 w.2.2)
  simp only [actual_word_walsh_phase]
  have E : linearScore site s (w.2.1+d) w.2.2=
      linearScore site s w.2.1 w.2.2+d*powerSum s site 1 := by unfold linearScore;ring
  rw [E,map_add,hd,←add_assoc,phase_add,phase_one]
  ring

theorem codeKernel_walsh_high_sum {q S : ℕ} (site : Fin S≃BinaryField q) (bit : BinaryRead q)
    (hb : bit≠0) (s : Finset (Fin S)) {i : Fin 3}
    (h : powerSum s site (2*i.val+3)≠0) :
    (∫ x,ws s x ∂codeKernel site bit (uniformAnyHigh q))=0 := by
  obtain ⟨d,hd⟩:=binary_sign_surjectivity hb h
  let a : HighWord q := fun k=>if k=i then d else 0
  unfold codeKernel
  rw [integral_map (measurable_of_finite _).aemeasurable (ws_measurable s).aestronglyMeasurable]
  refine cancel_integral ((MeasurePreserving.id fairCoin).prod
      ((MeasurePreserving.id (uniformField q)).prod (uniformFull_translate a)))
      (measurable_of_finite _) ?_
  intro w
  change ws s (actualOddWord site bit w.1 w.2.1 (w.2.2+a))=
    -ws s (actualOddWord site bit w.1 w.2.1 w.2.2)
  simp only [actual_word_walsh_phase]
  have E : linearScore site s w.2.1 (w.2.2+a)=
      linearScore site s w.2.1 w.2.2+d*powerSum s site (2*i.val+3) := by
    fin_cases i <;> simp [a,linearScore,Pi.add_apply] <;> ring
  rw [E,map_add,hd,←add_assoc,phase_add,phase_one]
  ring

theorem literal_code_eight_walsh {q S : ℕ} (site : Fin S≃BinaryField q) (bit : BinaryRead q)
    (hb : bit≠0) (s : Finset (Fin S)) (hn : s.Nonempty) (h8 : s.card≤8) :
    (∫ x,ws s x ∂codeKernel site bit (uniformAnyHigh q))=0 := by
  rcases Nat.even_or_odd s.card with ev|od
  · rcases native_odd_sums_nonzero s site site.injective.injOn hn h8 ev with e|e|e|e
    · exact codeKernel_walsh_low_sum site bit hb _ s e
    · exact codeKernel_walsh_high_sum site bit hb s (i:=0) e
    · exact codeKernel_walsh_high_sum site bit hb s (i:=1) e
    · exact codeKernel_walsh_high_sum site bit hb s (i:=2) e
  · exact codeKernel_walsh_odd site bit _ s od

theorem literal_conditioned_three_walsh {q S : ℕ} (site : Fin S≃BinaryField q) (bit : BinaryRead q)
    (hb : bit≠0) (ν : Measure (HighWord q)) [IsProbabilityMeasure ν]
    (s : Finset (Fin S)) (hn : s.Nonempty) (h3 : s.card≤3) :
    (∫ x,ws s x ∂codeKernel site bit ν)=0 := by
  rcases Nat.even_or_odd s.card with ev|od
  · have e : s.card=2 := by have hh:=Finset.card_pos.mpr hn; obtain ⟨k,hk⟩:=ev;omega
    obtain ⟨i,j,ne,eq⟩:=Finset.card_eq_two.mp e
    apply codeKernel_walsh_low_sum site bit hb ν s
    rw [eq,powerSum,Finset.sum_pair ne,pow_one,pow_one]
    intro h
    apply ne
    apply site.injective
    have z : site i+site i=0 := by rw [←two_mul,show (2:BinaryField q)=0 from CharP.cast_eq_zero _ _,zero_mul]
    exact add_left_cancel (z.trans h.symm)
  · exact codeKernel_walsh_odd site bit _ s od

end
end C186AT
