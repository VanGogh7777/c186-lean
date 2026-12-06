module
public import C186BF.ProtectedUpdate
public import Mathlib.Probability.Kernel.Composition.MeasureComp

@[expose] public section


/-! Conditional native update given the entire proposal register.
A shape-fiber tag retains the actual parser state. Null proposal rows
fall back to their own word; the integrated joint and target are exact. -/
namespace C186BF
open Set MeasureTheory ProbabilityTheory C186AR C186AS C186AL C186F
open scoped Classical ENNReal BigOperators C186AR C186AS ProbabilityTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

def updateRow {X : Type*} [Fintype X] {Q : X→ℝ} {c : ℝ}
    (U : Update X Q c) (x y : X) : ℝ :=
  if 0<U.proposal x then U.joint x y/U.proposal x else atom x y

theorem update_row_law {X : Type*} [Fintype X] {Q : X→ℝ} {c : ℝ}
    (U : Update X Q c) (x : X) : law (updateRow U x) := by
  by_cases h : 0<U.proposal x
  · have e : updateRow U x=fun y=>U.joint x y/U.proposal x := by
      funext y
      exact ite_eq_left h
    rw [e]
    refine ⟨fun y=>div_nonneg (U.nonnegative x y) h.le,?_⟩
    rw [←Finset.sum_div,U.leftLaw,div_self h.ne']
  · have e : updateRow U x=atom x := by
      funext y
      exact ite_eq_right h
    rw [e]
    exact atom_law x

theorem update_row_recovers_joint {X : Type*} [Fintype X] {Q : X→ℝ} {c : ℝ}
    (U : Update X Q c) (x y : X) : U.proposal x*updateRow U x y=U.joint x y := by
  unfold updateRow
  split
  · rename_i h
    rw [←mul_div_assoc,mul_comm,mul_div_cancel_right₀ _ h.ne']
  · rename_i h
    have zero : U.proposal x=0 := le_antisymm (le_of_not_gt h) (U.proposalLaw.1 x)
    have y0 : U.joint x y=0 := by
      apply le_antisymm _ (U.nonnegative x y)
      rw [←zero,←U.leftLaw]
      exact Finset.single_le_sum (fun z _=>U.nonnegative x z) (Finset.mem_univ y)
    rw [zero,y0,zero_mul]

private theorem weight_atom {X : Type*} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (P : X→ℝ) (hp : law P) (x : X) :
    finiteWeight P hp {x}=ENNReal.ofReal (P x) := by
  calc
    _=ENNReal.ofReal ((finiteWeight P hp).real {x}) := (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
    _=_ := congrArg ENNReal.ofReal (finiteWeight_singleton P hp x)

def finiteRowKernel {X : Type*} [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    {Q : X→ℝ} {c : ℝ} (U : Update X Q c) : Kernel X X :=
  ⟨fun x=>finiteWeight (updateRow U x) (update_row_law U x),measurable_of_countable _⟩

instance finiteRowKernel_markov {X : Type*} [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    {Q : X→ℝ} {c : ℝ} (U : Update X Q c) : IsMarkovKernel (finiteRowKernel U) :=
  ⟨fun x=>finiteWeight_prob (updateRow U x) (update_row_law U x)⟩

theorem finite_joint_law {X : Type*} [Fintype X] {Q : X→ℝ} {c : ℝ}
    (U : Update X Q c) : law (fun v : X×X=>U.joint v.1 v.2) := by
  refine ⟨fun x=>U.nonnegative x.1 x.2,?_⟩
  rw [Fintype.sum_prod_type]
  simp_rw [U.leftLaw]
  exact U.proposalLaw.2

private theorem finite_kernel_joint {X : Type*} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] {Q : X→ℝ} {c : ℝ} (U : Update X Q c) :
    (finiteWeight U.proposal U.proposalLaw) ⊗ₘ (finiteRowKernel U) =
      finiteWeight (fun v : X×X=>U.joint v.1 v.2) (finite_joint_law U) := by
  apply Measure.ext_of_singleton
  rintro ⟨x,y⟩
  rw [←Set.singleton_prod_singleton,Measure.compProd_apply_prod (measurableSet_singleton _) (measurableSet_singleton _),
    lintegral_singleton]
  change finiteWeight (updateRow U x) (update_row_law U x) {y}*finiteWeight U.proposal U.proposalLaw {x}=_
  rw [Set.singleton_prod_singleton,weight_atom,weight_atom,weight_atom,mul_comm,
    ←ENNReal.ofReal_mul (U.proposalLaw.1 x),update_row_recovers_joint]

private theorem finite_kernel_output {X : Type*} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] {Q : X→ℝ} {c : ℝ} (good : law Q)
    (U : Update X Q c) :
    (finiteWeight U.proposal U.proposalLaw).bind (finiteRowKernel U) = finiteWeight Q good := by
  apply Measure.ext_of_singleton
  intro y
  rw [Measure.bind_apply (measurableSet_singleton _) (finiteRowKernel U).aemeasurable,lintegral_fintype]
  change ∑ x,finiteWeight (updateRow U x) (update_row_law U x) {y}*finiteWeight U.proposal U.proposalLaw {x}=_
  simp_rw [weight_atom]
  have e (x : X) : ENNReal.ofReal (updateRow U x y)*ENNReal.ofReal (U.proposal x)=ENNReal.ofReal (U.joint x y) := by
    rw [mul_comm,←ENNReal.ofReal_mul (U.proposalLaw.1 x),update_row_recovers_joint]
  simp_rw [e]
  rw [←ENNReal.ofReal_sum_of_nonneg (fun x _=>U.nonnegative x y),U.rightLaw]

def shapeUpdate (C : Config D) (c : Shape D) :
    Update (RootRegister C c) (shapeActive C c).lawFun (packetCap C.b C.eta (shapeTree C.s C.s0 c)) :=
  treeUpdate (flagP_nonneg C.s) (flagP_lt_one C.s0).le C.b0 C.b1 C.eta0 (shapeTree C.s C.s0 c)

def shapeProposal (C : Config D) (c : Shape D) : Measure (RootRegister C c) :=
  finiteWeight (shapeUpdate C c).proposal (shapeUpdate C c).proposalLaw

def shapeJoint (C : Config D) (c : Shape D) : Measure (RootRegister C c×RootRegister C c) :=
  finiteWeight (fun z=>(shapeUpdate C c).joint z.1 z.2) (finite_joint_law (shapeUpdate C c))

abbrev TaggedRegister (C : Config D) := Σ c : Shape D,RootRegister C c

scoped instance taggedRegisterMeasurable (C : Config D) : MeasurableSpace (TaggedRegister C) := ⊤
scoped instance taggedRegisterSingleton (C : Config D) : MeasurableSingletonClass (TaggedRegister C) := ⟨fun _=>by trivial⟩

private theorem tag_measurable (C : Config D) (c : Shape D) :
    Measurable (Sigma.mk c : RootRegister C c→TaggedRegister C) := measurable_of_finite _

/-- This is the actual Markov update given a tagged proposal word.
The output is never sent to a different shape fiber. -/
def shapeKernel (C : Config D) : Kernel (TaggedRegister C) (TaggedRegister C) :=
  ⟨fun w=>((finiteRowKernel (shapeUpdate C w.1)) w.2).map (Sigma.mk w.1),measurable_of_countable _⟩

scoped instance shapeKernel_markov (C : Config D) : IsMarkovKernel (shapeKernel C) := by
  constructor
  rintro ⟨c,x⟩
  change IsProbabilityMeasure (((finiteRowKernel (shapeUpdate C c)) x).map (Sigma.mk c))
  exact (Measure.isProbabilityMeasure_map_iff (tag_measurable C c).aemeasurable).mpr inferInstance

theorem shape_kernel_fiber (C : Config D) (w : TaggedRegister C) :
    shapeKernel C w {v | v.1=w.1}=1 := by
  rcases w with ⟨c,x⟩
  change ((finiteRowKernel (shapeUpdate C c)) x).map (Sigma.mk c) {v : TaggedRegister C | v.1=c}=1
  rw [Measure.map_apply (tag_measurable C c) ((Set.to_countable _).measurableSet)]
  simp

/-- A fresh independent tape for a node can be preassigned before
its proposal is known. Read the entry addressed by the actual
shape and the entire proposal word, not just its start. -/
def updateTapeLaw (C : Config D) : Measure (TaggedRegister C→TaggedRegister C) :=
  Measure.infinitePi (fun w=>shapeKernel C w)

theorem update_tape_eval (C : Config D) (w : TaggedRegister C) :
    (updateTapeLaw C).map (fun t=>t w)=shapeKernel C w :=
  Measure.infinitePi_map_eval _ _

theorem update_tape_address_measurable (C : Config D) :
    Measurable (fun p : TaggedRegister C×(TaggedRegister C→TaggedRegister C)=>p.2 p.1) := by
  let F (w : TaggedRegister C) (p : TaggedRegister C×(TaggedRegister C→TaggedRegister C)) := p.2 w
  exact switch_measurable measurable_fst F (fun w=>(measurable_pi_apply w).comp measurable_snd)

/-- Read the true geometric marker table at the two actual walls
before selecting its child-proposal law. Countability of literal
finite marker tables gives the measurable switching map. -/
def nativeProposalKernel (C : Config D) (l r : ℤ) : Kernel Geometry (TaggedRegister C) :=
  ⟨fun u=>let c := shapeOf C.rates u l r
    (shapeProposal C c).map (Sigma.mk c),
    (measurable_of_countable (fun c : Shape D=>(shapeProposal C c).map (Sigma.mk c))).comp
      (shapeOf_measurable C.rates l r)⟩

scoped instance nativeProposalKernel_markov (C : Config D) (l r : ℤ) :
    IsMarkovKernel (nativeProposalKernel C l r) := by
  constructor
  intro u
  let c := shapeOf C.rates u l r
  change IsProbabilityMeasure ((shapeProposal C c).map (Sigma.mk c))
  exact (Measure.isProbabilityMeasure_map_iff (tag_measurable C c).aemeasurable).mpr (by
    unfold shapeProposal
    infer_instance)

/-- Applying the conditional update to the actual child proposal
recovers exactly the old native register law, at each geometry.
This is a single-node identity, not an induction across cells. -/
theorem native_shape_kernel_output (C : Config D) (l r : ℤ) (u : Geometry) :
    let c := shapeOf C.rates u l r
    (shapeKernel C ∘ₖ nativeProposalKernel C l r) u=(rootRegisterLaw C c).map (Sigma.mk c) := by
  dsimp only
  let c := shapeOf C.rates u l r
  let k := finiteRowKernel (shapeUpdate C c)
  let P := shapeProposal C c
  let f : RootRegister C c→TaggedRegister C := Sigma.mk c
  have mf := tag_measurable C c
  have mk := k.measurable
  rw [Kernel.comp_apply]
  change (P.map f).bind (shapeKernel C)=(rootRegisterLaw C c).map f
  rw [Measure.bind_map mf.aemeasurable (shapeKernel C).aemeasurable]
  change P.bind (fun x=>(k x).map f)=_
  rw [←Measure.map_bind mk.aemeasurable mf.aemeasurable]
  exact congrArg (Measure.map f) (finite_kernel_output (shapeActive C c).goodLaw (shapeUpdate C c))

/-- Affixing the genuine table does not change the proposal/output
pair; the row kernel on its finite fiber implements the exact joint. -/
theorem native_shape_kernel_joint (C : Config D) (c : Shape D) :
    (shapeProposal C c) ⊗ₘ finiteRowKernel (shapeUpdate C c)=shapeJoint C c :=
  finite_kernel_joint (shapeUpdate C c)

theorem shape_measured_change (C : Config D) (c : Shape D) :
    (shapeJoint C c).real {z | z.1≠z.2}≤packetCap C.b C.eta (shapeTree C.s C.s0 c) := by
  let U := shapeUpdate C c
  let f (z : RootRegister C c×RootRegister C c) := decide (z.1≠z.2)
  have e : {z | f z=true}={z | z.1≠z.2} := by ext z;simp [f]
  unfold Measure.real
  rw [←e,shapeJoint,finiteWeight_event]
  have nz : 0≤ex (fun z : RootRegister C c×RootRegister C c=>U.joint z.1 z.2) (fun z=>if f z then 1 else 0) :=
    Finset.sum_nonneg (fun z _=>mul_nonneg (U.nonnegative z.1 z.2) (by dsimp only;split <;> norm_num))
  rw [ENNReal.toReal_ofReal nz]
  unfold ex
  rw [Fintype.sum_prod_type]
  have eq (x y : RootRegister C c) :
      U.joint x y*(if f (x,y) then (1:ℝ) else 0)=(if x=y then 0 else U.joint x y) := by
    by_cases h : x=y <;> simp [f,h]
  simp_rw [eq]
  exact U.change_bound

/-- At a genuinely parsed root the change expenditure is bounded
by the true root length. Depth zero is an identity update. -/
theorem native_root_measured_protected_update (C : Config D) {u : Geometry} {x l r : ℤ}
    (br : rootAt C u x=some (l,r)) :
    let c := shapeOf C.rates u l r
    (shapeJoint C c).real {z | z.1≠z.2}≤C.b*(1+((r-l).toNat:ℝ))^(-C.eta) := by
  let c := shapeOf C.rates u l r
  have good : admissible c := actual_shape_admissible C.rates C.descending (cellAt_some.mp br)
  apply (shape_measured_change C c).trans
  change packetCap C.b C.eta (shapeTree C.s C.s0 c)≤_
  unfold shapeTree
  rw [dite_eq_left good]
  cases D with
  | zero =>
    change 0≤_
    exact mul_nonneg C.b0.le (Real.rpow_nonneg (by positivity) _)
  | succ D => rfl

end
end C186BF
