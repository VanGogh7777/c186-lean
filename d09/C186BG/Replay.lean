module
public import C186BG.ParserTrace

@[expose] public section


/-! Bottom-up evaluation driven by independent tapes at genuine native
parser nodes. The ordered child tape product and the fresh node tape
are separate; conditional sampling uses the actual B346 joint rows. -/
namespace C186BG
open Set MeasureTheory ProbabilityTheory C186AR C186AL C186AS C186BF C186F
open scoped Classical ENNReal BigOperators C186AR C186AS C186BF ProbabilityTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxHeartbeats 2200000

def nodeTree {p : ℝ} : (T : PacketTree p)→NodePath T→PacketTree p
  | .leaf,_ => .leaf
  | .node m d cs,none => .node m d cs
  | .node _ _ cs,some v => nodeTree (cs v.1) v.2

abbrev active (C : Config D) (T : PacketTree (flagP C.s)) : Active (flagP C.s) :=
  evaluate (flagP_nonneg C.s) (flagP_lt_one C.s0).le C.b0 C.b1 C.eta0 T

abbrev EvalWord (C : Config D) (T : PacketTree (flagP C.s)) := (active C T).Word

instance evalWordFinite (C : Config D) (T : PacketTree (flagP C.s)) : Fintype (EvalWord C T) :=
  (active C T).finite
scoped instance evalWordMeasurable (C : Config D) :
    (T : PacketTree (flagP C.s)) → MeasurableSpace (EvalWord C T)
  | .leaf => inferInstanceAs (MeasurableSpace Bool)
  | .node _ _ cs => @MeasurableSpace.pi _ (fun i=>EvalWord C (cs i)) (fun i=>evalWordMeasurable C (cs i))

scoped instance evalWordSingleton (C : Config D) (T : PacketTree (flagP C.s)) :
    MeasurableSingletonClass (EvalWord C T) := by
  induction T with
  | leaf => exact inferInstanceAs (MeasurableSingletonClass Bool)
  | node m d cs ih =>
    letI (j : Fin (m+1)) : MeasurableSingletonClass (EvalWord C (cs j)) := ih j
    exact inferInstanceAs (MeasurableSingletonClass (∀ j,EvalWord C (cs j)))

def evaluatedRegisterLaw (C : Config D) (T : PacketTree (flagP C.s)) : Measure (EvalWord C T) :=
  finiteWeight (active C T).lawFun (active C T).goodLaw

instance evaluatedRegisterLaw_prob (C : Config D) (T : PacketTree (flagP C.s)) :
    IsProbabilityMeasure (evaluatedRegisterLaw C T) := by unfold evaluatedRegisterLaw;infer_instance

def evalUpdate (C : Config D) (T : PacketTree (flagP C.s)) :
    Update (EvalWord C T) (active C T).lawFun (packetCap C.b C.eta T) :=
  treeUpdate (flagP_nonneg C.s) (flagP_lt_one C.s0).le C.b0 C.b1 C.eta0 T

def seedRow (C : Config D) : (T : PacketTree (flagP C.s))→Kernel (EvalWord C T) (EvalWord C T)
  | .leaf=>Kernel.const _ (evaluatedRegisterLaw C .leaf)
  | .node m d cs=>finiteRowKernel (evalUpdate C (.node m d cs))

instance seedRow_markov (C : Config D) (T : PacketTree (flagP C.s)) :
    IsMarkovKernel (seedRow C T) := by cases T <;> simp only [seedRow] <;> infer_instance

abbrev NodeSeed (C : Config D) (T : PacketTree (flagP C.s)) := EvalWord C T→EvalWord C T

def nodeSeedLaw (C : Config D) (T : PacketTree (flagP C.s)) : Measure (NodeSeed C T) :=
  Measure.infinitePi (fun x=>seedRow C T x)

instance nodeSeedLaw_prob (C : Config D) (T : PacketTree (flagP C.s)) :
    IsProbabilityMeasure (nodeSeedLaw C T) := by
  letI (x : EvalWord C T) : IsProbabilityMeasure (seedRow C T x) := IsMarkovKernel.isProbabilityMeasure x
  unfold nodeSeedLaw
  infer_instance

abbrev GeneTape (C : Config D) (T : PacketTree (flagP C.s)) := ∀ v : NodePath T,NodeSeed C (nodeTree T v)

def geneTapeLaw (C : Config D) (T : PacketTree (flagP C.s)) : Measure (GeneTape C T) :=
  Measure.infinitePi (fun v=>nodeSeedLaw C (nodeTree T v))

instance geneTapeLaw_prob (C : Config D) (T : PacketTree (flagP C.s)) :
    IsProbabilityMeasure (geneTapeLaw C T) := by unfold geneTapeLaw;infer_instance

def bottomUp (C : Config D) : (T : PacketTree (flagP C.s))→GeneTape C T→EvalWord C T
  | .leaf,w => w () (active C .leaf).zeroWord
  | .node _ _ cs,w => w none (fun j=>bottomUp C (cs j) (fun v=>w (some ⟨j,v⟩)))

theorem bottom_up_measurable (C : Config D) (T : PacketTree (flagP C.s)) :
    Measurable (bottomUp C T) := by
  induction T with
  | leaf => exact (measurable_pi_apply _).comp (measurable_pi_apply ())
  | node m d cs ih =>
    let A := PacketTree.node m d cs
    let f (w : GeneTape C A) : EvalWord C A :=
      fun j=>bottomUp C (cs j) (fun v=>w (some ⟨j,v⟩))
    let g (x : EvalWord C A) (w : GeneTape C A) := w none x
    have mf : Measurable f :=
      Measurable.of_eval (fun j=>(ih j).comp (Measurable.of_eval fun _=>measurable_pi_apply _))
    change Measurable (fun w=>g (f w) w)
    exact switch_measurable mf g (fun x=>(measurable_pi_apply x).comp (measurable_pi_apply none))

def childTapes (C : Config D) {m : ℕ} (d : NodeData (flagP C.s) m) (cs : Fin (m+1)→PacketTree (flagP C.s))
    (w : GeneTape C (.node m d cs)) (j : Fin (m+1)) : GeneTape C (cs j) :=
  fun v=>w (some ⟨j,v⟩)

/-- The raw tapes of differently indexed actual ordered children are
jointly independent. Each has its own full native node-tape law. -/
theorem ordered_child_tapes_product (C : Config D) {m : ℕ}
    (d : NodeData (flagP C.s) m) (cs : Fin (m+1)→PacketTree (flagP C.s)) :
    (geneTapeLaw C (.node m d cs)).map (childTapes C d cs)=Measure.infinitePi (fun j=>geneTapeLaw C (cs j)) := by
  let X (j : Fin (m+1)) (v : NodePath (cs j)) := NodeSeed C (nodeTree (cs j) v)
  let μ (j : Fin (m+1)) (v : NodePath (cs j)) : Measure (X j v) := nodeSeedLaw C (nodeTree (cs j) v)
  let A := PacketTree.node m d cs
  let f (v : Σ j : Fin (m+1),NodePath (cs j)) : NodePath A := some v
  let pull (w : GeneTape C A) (v : Σ j : Fin (m+1),NodePath (cs j)) : X v.1 v.2 := w (f v)
  have mp : Measurable pull := Measurable.of_eval (fun _=>measurable_pi_apply _)
  have hinj : Function.Injective f := fun _ _=>Option.some.inj
  have law : (geneTapeLaw C A).map pull=Measure.infinitePi (fun v=>μ v.1 v.2) :=
    Measure.map_infinitePi_infinitePi_of_inj hinj
  have eq : childTapes C d cs=MeasurableEquiv.piCurry X ∘ pull := rfl
  rw [eq,←Measure.map_map (MeasurableEquiv.measurable _) mp,law]
  exact Measure.infinitePi_map_piCurry μ

private theorem display_word_mass {X : Type*} [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    (p : X→ℝ) (q : law p) (x : X) : finiteWeight p q {x}=ENNReal.ofReal (p x) := by
  have e := finiteWeight_singleton p q x
  exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm.trans (congrArg ENNReal.ofReal e)

private theorem proposal_product (C : Config D) {m : ℕ}
    (d : NodeData (flagP C.s) m) (cs : Fin (m+1)→PacketTree (flagP C.s)) :
    (Measure.infinitePi (fun j=>evaluatedRegisterLaw C (cs j)) :
      Measure (∀ j,EvalWord C (cs j))) =
      finiteWeight (evalUpdate C (.node m d cs)).proposal (evalUpdate C (.node m d cs)).proposalLaw := by
  apply Measure.ext_of_singleton
  intro x
  let T := PacketTree.node m d cs
  let U := evalUpdate C T
  have e : (finiteWeight U.proposal U.proposalLaw) {(x : EvalWord C T)}=
      ENNReal.ofReal (U.proposal x) := display_word_mass U.proposal U.proposalLaw x
  apply Eq.trans _ e.symm
  rw [Measure.infinitePi_singleton_of_fintype]
  simp_rw [evaluatedRegisterLaw,display_word_mass]
  change (∏ j,ENNReal.ofReal ((active C (cs j)).lawFun (x j)))=
    ENNReal.ofReal (∏ j,(active C (cs j)).lawFun (x j))
  exact (ENNReal.ofReal_prod_of_nonneg (fun j _=>(active C (cs j)).goodLaw.1 (x j))).symm

private theorem conditional_output_native (C : Config D) {m : ℕ}
    (d : NodeData (flagP C.s) m) (cs : Fin (m+1)→PacketTree (flagP C.s)) :
    let T := PacketTree.node m d cs
    let U := evalUpdate C T
    (finiteWeight U.proposal U.proposalLaw).bind (seedRow C T)=evaluatedRegisterLaw C T := by
  dsimp only
  let T := PacketTree.node m d cs
  let U := evalUpdate C T
  letI : Fintype (active C T).Word := (active C T).finite
  apply Measure.ext_of_singleton
  intro y
  rw [Measure.bind_apply (measurableSet_singleton _) (seedRow C T).aemeasurable,lintegral_fintype]
  change ∑ x,finiteWeight (updateRow U x) (update_row_law U x) {y}*finiteWeight U.proposal U.proposalLaw {x}=
    finiteWeight (active C T).lawFun (active C T).goodLaw {y}
  simp_rw [display_word_mass]
  have e (x : EvalWord C T) : ENNReal.ofReal (updateRow U x y)*ENNReal.ofReal (U.proposal x)=
      ENNReal.ofReal (U.joint x y) := by
    rw [mul_comm,←ENNReal.ofReal_mul (U.proposalLaw.1 x),update_row_recovers_joint]
  simp_rw [e]
  rw [←ENNReal.ofReal_sum_of_nonneg (fun x _=>U.nonnegative x y),U.rightLaw]

private theorem sample_tape (C : Config D) (T : PacketTree (flagP C.s)) (P : Measure (EvalWord C T)) :
    (P.prod (nodeSeedLaw C T)).map (fun p=>p.2 p.1)=P.bind (seedRow C T) := by
  let F (p : EvalWord C T×NodeSeed C T) := p.2 p.1
  have mF : Measurable F := by
    let g (x : EvalWord C T) (p : EvalWord C T×NodeSeed C T) := p.2 x
    exact switch_measurable measurable_fst g (fun x=>(measurable_pi_apply x).comp measurable_snd)
  ext E mE
  rw [Measure.map_apply mF mE,Measure.prod_apply (mF mE),Measure.bind_apply mE (seedRow C T).aemeasurable]
  congr 1
  funext x
  change nodeSeedLaw C T ((fun w : NodeSeed C T=>w x) ⁻¹' E)=_
  rw [←Measure.map_apply (measurable_pi_apply x) mE]
  exact congrArg (fun a : Measure (EvalWord C T)=>a E) (Measure.infinitePi_map_eval _ x)

private theorem parent_and_children (C : Config D) {m : ℕ}
    (d : NodeData (flagP C.s) m) (cs : Fin (m+1)→PacketTree (flagP C.s)) :
    let T := PacketTree.node m d cs
    let children (w : GeneTape C T) (j : Fin (m+1)) := bottomUp C (cs j) (childTapes C d cs w j)
    (geneTapeLaw C T).map (fun w=>(children w,w none))=
      ((geneTapeLaw C T).map children).prod (nodeSeedLaw C T) := by
  dsimp only
  let T := PacketTree.node m d cs
  let μ := geneTapeLaw C T
  let S : Set (NodePath T) := {i | i≠none}
  let Z : Set (NodePath T) := {none}
  let A (u : ∀ i : S,NodeSeed C (nodeTree T i)) (j : Fin (m+1)) :=
    bottomUp C (cs j) (fun v=>u ⟨some ⟨j,v⟩,by simp [S]⟩)
  let B (u : ∀ i : Z,NodeSeed C (nodeTree T i)) := u ⟨none,Set.mem_singleton _⟩
  have ma : Measurable A := Measurable.of_eval (fun j=>(bottom_up_measurable C (cs j)).comp
      (Measurable.of_eval fun _=>measurable_pi_apply _))
  have mb : Measurable B := measurable_pi_apply _
  have sep : Disjoint S Z := by
    apply Set.disjoint_left.mpr
    intro i h i0
    exact h (Set.mem_singleton_iff.mp i0)
  have I : iIndepFun (fun i (w : GeneTape C T)=>w i) μ :=
    iIndepFun_infinitePi (X:=fun _ x=>x) (fun _=>measurable_id)
  let g₁ (w : GeneTape C T) (i : S) := w i
  let g₂ (w : GeneTape C T) (i : Z) := w i
  have m₁ : Measurable g₁ := Measurable.of_eval fun _=>measurable_pi_apply _
  have m₂ : Measurable g₂ := Measurable.of_eval fun _=>measurable_pi_apply _
  have J : IndepFun (A ∘ g₁) (B ∘ g₂) μ := (I.indepFun_set S Z sep (fun i=>measurable_pi_apply i)).comp ma mb
  have W := J.map_prod_eq_prod_map_map (ma.comp m₁).aemeasurable (mb.comp m₂).aemeasurable
  change (μ.map (fun w=>((fun j=>bottomUp C (cs j) (childTapes C d cs w j)),w none)))=
    (μ.map (fun w j=>bottomUp C (cs j) (childTapes C d cs w j))).prod (μ.map (fun w=>w none)) at W
  rw [show (μ.map (fun w=>w none))=nodeSeedLaw C T from Measure.infinitePi_map_eval _ _] at W
  exact W

/-- The independent native node tapes reproduce exactly the evaluated
native root law, not just the individual leaf marginals. -/
theorem bottom_up_register_law (C : Config D) (T : PacketTree (flagP C.s)) :
    (geneTapeLaw C T).map (bottomUp C T)=evaluatedRegisterLaw C T := by
  induction T with
  | leaf =>
    change (geneTapeLaw C .leaf).map ((fun w : NodeSeed C .leaf=>w (active C .leaf).zeroWord) ∘
      (fun w : GeneTape C .leaf=>w ()))=_
    rw [←Measure.map_map (measurable_pi_apply _) (measurable_pi_apply ()),
      show (geneTapeLaw C .leaf).map (fun w=>w ())=nodeSeedLaw C .leaf from Measure.infinitePi_map_eval _ _]
    exact Measure.infinitePi_map_eval _ _
  | node m d cs ih =>
    let T := PacketTree.node m d cs
    let P := geneTapeLaw C T
    let child (w : GeneTape C T) (j : Fin (m+1)) := bottomUp C (cs j) (childTapes C d cs w j)
    let raw (w : GeneTape C T) := childTapes C d cs w
    let outputs (w : ∀ j, GeneTape C (cs j)) (j : Fin (m+1)) := bottomUp C (cs j) (w j)
    have mr : Measurable raw := Measurable.of_eval fun _=>Measurable.of_eval fun _=>measurable_pi_apply _
    have mo : Measurable outputs := Measurable.of_eval fun j=>(bottom_up_measurable C (cs j)).comp (measurable_pi_apply j)
    have mc : Measurable child := mo.comp mr
    have law : P.map child=finiteWeight (evalUpdate C T).proposal (evalUpdate C T).proposalLaw := by
      change P.map ((fun w=>outputs w) ∘ raw)=_
      rw [←Measure.map_map mo mr,ordered_child_tapes_product,
        Measure.infinitePi_map_pi _ (fun j=>bottom_up_measurable C (cs j))]
      simp_rw [ih]
      exact proposal_product C d cs
    let F (w : EvalWord C T×NodeSeed C T) := w.2 w.1
    let G (w : GeneTape C T) : EvalWord C T×NodeSeed C T := (child w,w none)
    have mF : Measurable F := by
      let g (x : EvalWord C T) (w : EvalWord C T×NodeSeed C T) := w.2 x
      exact switch_measurable measurable_fst g (fun x=>(measurable_pi_apply x).comp measurable_snd)
    have mG : Measurable G := mc.prodMk (measurable_pi_apply none)
    change P.map (F ∘ G)=_
    rw [←Measure.map_map mF mG,parent_and_children,law]
    exact (sample_tape C T _).trans (conditional_output_native C d cs)

end
end C186BG
