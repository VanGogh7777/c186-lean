module
public import C186AS.Parser
public import C186AR.Rates

@[expose] public section


/-! A physical site has one independent root tape. Its coordinate indexed
by the whole relative geometry has exactly the native evaluated B149 law.
Using a countable product of finite-law tape registers avoids any inverse
CDF or fake independence of flags in one root. -/
namespace C186AS
open Set Finset MeasureTheory ProbabilityTheory C186AR C186AL C186AQ C186F
open scoped Classical ENNReal C186AR C186AS
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3600000

def flagP (s : ℕ) : ℝ := 1/(2:ℝ)^s

theorem flagP_nonneg (s : ℕ) : 0 ≤ flagP s := by unfold flagP; positivity

theorem flagP_lt_one {s : ℕ} (s0 : 0 < s) : flagP s < 1 := by
  unfold flagP
  have h : (1:ℝ) < (2:ℝ)^s := one_lt_pow₀ (by norm_num) s0.ne'
  exact (div_lt_one (by positivity)).2 h

structure Config (D : ℕ) where
  s : ℕ
  s0 : 0 < s
  width : ℕ
  positiveWidth : 0 < width
  delta : UnitRate
  pBelow : flagP s ≤ (delta:ℝ)
  b : ℝ
  b0 : 0 < b
  b1 : b < 1
  eta : ℝ
  eta0 : 0 ≤ eta
  rates : Fin (D+1) → UnitRate
  descending : Descending rates
  topPositive : 0 < (rates (Fin.last D):ℝ)
  bottom : (rates 0:ℝ)=1/(width:ℝ)

def flagRateUnit (C : Config D) : UnitRate :=
  ⟨flagP C.s,flagP_nonneg _,(flagP_lt_one C.s0).le⟩

def extraRate (C : Config D) : UnitRate :=
  ⟨otherCode C.delta (flagP C.s),other_code_unit (flagP_lt_one C.s0) C.pBelow C.delta.property.2⟩

def shapeActive (C : Config D) (c : Shape D) : Active (flagP C.s) :=
  evaluate (flagP_nonneg _) (flagP_lt_one C.s0).le C.b0 C.b1 C.eta0 (shapeTree C.s C.s0 c)

abbrev RootRegister (C : Config D) (c : Shape D) := (shapeActive C c).Word
instance rootRegisterFintype (C : Config D) (c : Shape D) : Fintype (RootRegister C c) :=
  (shapeActive C c).finite
scoped instance rootRegisterMeasurable (C : Config D) (c : Shape D) :
    MeasurableSpace (RootRegister C c) := ⊤
scoped instance rootRegisterSingleton (C : Config D) (c : Shape D) :
    MeasurableSingletonClass (RootRegister C c) := ⟨fun _=>by trivial⟩

def rootRegisterLaw (C : Config D) (c : Shape D) : Measure (RootRegister C c) :=
  finiteWeight (shapeActive C c).lawFun (shapeActive C c).goodLaw

instance rootRegisterLaw_prob (C : Config D) (c : Shape D) : IsProbabilityMeasure (rootRegisterLaw C c) := by
  unfold rootRegisterLaw
  infer_instance

abbrev RootTape (C : Config D) := ∀ c : Shape D,RootRegister C c

def rootTapeLaw (C : Config D) : Measure (RootTape C) :=
  Measure.infinitePi (rootRegisterLaw C)

instance rootTapeLaw_prob (C : Config D) : IsProbabilityMeasure (rootTapeLaw C) := by unfold rootTapeLaw; infer_instance

def tapedRoots (C : Config D) : Measure (ℤ → RootTape C) := iid ℤ (rootTapeLaw C)
instance tapedRoots_prob (C : Config D) : IsProbabilityMeasure (tapedRoots C) := by unfold tapedRoots; infer_instance

theorem register_exact (C : Config D) (l : ℤ) (c : Shape D) :
    (tapedRoots C).map (fun t=>t l c)=rootRegisterLaw C c := by
  change (tapedRoots C).map ((fun t : RootTape C=>t c) ∘ (fun t : ℤ → RootTape C=>t l))=_
  rw [←Measure.map_map (measurable_pi_apply c) (measurable_pi_apply l)]
  unfold tapedRoots iid rootTapeLaw
  rw [Measure.infinitePi_map_eval,Measure.infinitePi_map_eval]

theorem distinct_roots_exact_finite_law (C : Config D) {I : Type*} [Fintype I]
    {roots : I → ℤ} (distinct : Function.Injective roots) (cells : I → Shape D) :
    (tapedRoots C).map (fun w i=>w (roots i) (cells i))=
      Measure.pi (fun i=>rootRegisterLaw C (cells i)) := by
  change (tapedRoots C).map ((fun (t : I → RootTape C) i=>t i (cells i)) ∘ (fun w i=>w (roots i)))=_
  have m : Measurable (fun (t : I → RootTape C) i=>t i (cells i)) :=
    Measurable.of_eval (fun i=>(measurable_pi_apply (cells i)).comp (measurable_pi_apply i))
  have r : Measurable (fun (w : ℤ → RootTape C) (i : I)=>w (roots i)) :=
    Measurable.of_eval (fun i=>measurable_pi_apply (roots i))
  rw [←Measure.map_map m r]
  unfold tapedRoots
  rw [iid_read (rootTapeLaw C) distinct]
  unfold iid
  rw [Measure.infinitePi_map_pi _ (fun i=>measurable_pi_apply (cells i))]
  simp_rw [show ∀ c, (rootTapeLaw C).map (fun t=>t c)=rootRegisterLaw C c from
    fun c=>Measure.infinitePi_map_eval _ _]
  rw [Measure.infinitePi_eq_pi]

theorem finiteWeight_event {X : Type*} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (p : X → ℝ) (h : C186F.law p) (f : X → Bool) :
    finiteWeight p h {x | f x=true} = ENNReal.ofReal (ex p (fun x=>if f x then 1 else 0)) := by
  unfold finiteWeight ex
  rw [PMF.toMeasure_apply_fintype,ENNReal.ofReal_sum_of_nonneg]
  · apply Finset.sum_congr rfl
    intro x _
    cases e : f x <;> simp [e,Set.indicator]
  · intro x _
    cases e : f x <;> simp [e,h.1 x]

def readRegister (C : Config D) (c : Shape D) (off : ℕ) (t : RootRegister C c) : Bool :=
  if h : off < c.1 then
    readLeaf (flagP_nonneg _) (flagP_lt_one C.s0).le C.b0 C.b1 C.eta0
      (shapeTree C.s C.s0 c) (shapeRoute C.s C.s0 c off h) t
  else false

theorem register_flag_true (C : Config D) (c : Shape D) {i : ℕ} (h : i < c.1) :
    rootRegisterLaw C c {t | readRegister C c i t=true}=ENNReal.ofReal (flagP C.s) := by
  unfold rootRegisterLaw
  rw [finiteWeight_event]
  have Q:=evaluated_leaf_marginal (flagP_nonneg C.s) (flagP_lt_one C.s0).le
      C.b0 C.b1 C.eta0 (shapeTree C.s C.s0 c) (fun v=>if v then (1:ℝ) else 0) (shapeRoute C.s C.s0 c i h)
  rw [bernoulli_read] at Q
  apply congrArg ENNReal.ofReal
  change @ex (RootRegister C c) (shapeActive C c).finite (shapeActive C c).lawFun
    (fun t=>if readRegister C c i t then (1:ℝ) else 0)=flagP C.s
  simp only [readRegister,dite_eq_left h]
  unfold shapeActive
  have Z := Q
  norm_num at Z
  refine Eq.trans ?_ Z
  unfold ex
  apply Finset.sum_congr
  · ext v
    simp
  · intro v _
    congr 1

theorem bool_measure_eq_of_true {μ ν : Measure Bool} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : μ {true}=ν {true}) : μ=ν := by
  refine Measure.ext_of_singleton ?_
  intro b
  cases b with
  | true => exact h
  | false =>
    have t : ({false}:Set Bool)=({true}:Set Bool)ᶜ := by ext x; cases x <;> simp
    rw [t,prob_compl_eq_one_sub (measurableSet_singleton _),prob_compl_eq_one_sub (measurableSet_singleton _),h]

theorem register_flag_law (C : Config D) (l : ℤ) (c : Shape D) (i : ℕ) (h : i < c.1) :
    (tapedRoots C).map (fun w=>readRegister C c i (w l c))=startCoin (flagRateUnit C) := by
  have a : Measurable (fun w : ℤ → RootTape C=>w l c) :=
    (measurable_pi_apply c).comp (measurable_pi_apply l)
  have v : Measurable (readRegister C c i) := measurable_of_finite _
  have m : Measurable (fun w : ℤ → RootTape C=>readRegister C c i (w l c)) := v.comp a
  let _ := (Measure.isProbabilityMeasure_map_iff m.aemeasurable).2 (tapedRoots_prob C)
  apply bool_measure_eq_of_true
  change ((tapedRoots C).map (readRegister C c i ∘ (fun t=>t l c))) {true}=_
  rw [←Measure.map_map v a,register_exact,Measure.map_apply v (measurableSet_singleton _)]
  have R := register_flag_true C c h
  change rootRegisterLaw C c {t | readRegister C c i t=true}=_
  rw [R]
  have hcoin:=startCoin_true (flagRateUnit C)
  have e : ENNReal.ofReal ((startCoin (flagRateUnit C)).real {true})=startCoin (flagRateUnit C) {true} :=
    ENNReal.ofReal_toReal (measure_ne_top _ _)
  rw [hcoin] at e
  exact e

end
end C186AS
