module
public import C186BI.NativePath

@[expose] public section


/-! Extract a B348 node tape from the common physical site, in the
native local shape fiber. Transport the finite row measures exactly
through the B350 subtree-type equality. -/
namespace C186BI
open Set MeasureTheory ProbabilityTheory C186AR C186AL C186AS C186BF C186BG C186BH
open scoped Classical ENNReal C186AR C186AS C186BF C186BG ProbabilityTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
set_option maxHeartbeats 2200000

abbrev PhysicalSeed (C : Config D) (v : PhysicalNode D) :=
  (Bool→Bool)×LocalUpdateTape (prefixConfig C v.1)

def localEquiv (C : Config D) (v : PhysicalNode D) (c : Shape v.1.val)
    {T : PacketTree (flagP C.s)} (e : T=shapeTree C.s C.s0 c) :
    RootRegister (prefixConfig C v.1) c ≃ᵐ EvalWord C T where
  toEquiv := Equiv.cast (congrArg (EvalWord C) e.symm)
  measurable_toFun := measurable_of_finite _
  measurable_invFun := measurable_of_finite _

def strip (A : Config k) (c : Shape k) (x : RootRegister A c) (z : TaggedRegister A) :
    RootRegister A c :=
  if h : z.1=c then h ▸ z.2 else x

def projectRows (C : Config D) (v : PhysicalNode D) (c : Shape v.1.val)
    (s : PhysicalSeed C v) (x : RootRegister (prefixConfig C v.1) c) :
    RootRegister (prefixConfig C v.1) c :=
  strip _ c x (s.2 ⟨c,x⟩)

def transportRows (C : Config D) (v : PhysicalNode D) (c : Shape v.1.val)
    {T : PacketTree (flagP C.s)} (e : T=shapeTree C.s C.s0 c) :
    (RootRegister (prefixConfig C v.1) c→RootRegister (prefixConfig C v.1) c)→NodeSeed C T :=
  fun f x=>localEquiv C v c e (f ((localEquiv C v c e).symm x))

private theorem transport_rows_meas (C : Config D) (v : PhysicalNode D) (c : Shape v.1.val)
    {T : PacketTree (flagP C.s)} (e : T=shapeTree C.s C.s0 c) :
    Measurable (transportRows C v c e) :=
  Measurable.of_eval (fun x=>(localEquiv C v c e).measurable.comp
    (measurable_pi_apply ((localEquiv C v c e).symm x)))

/-- Native bottom leaves read their physical Bernoulli tape, and a
positive node reads every full-proposal row in its local shape. -/
def projectNode (C : Config D) (v : PhysicalNode D) (c : Shape v.1.val) :
    (T : PacketTree (flagP C.s))→T=shapeTree C.s C.s0 c→PhysicalSeed C v→NodeSeed C T
  | .leaf,_,s => s.1
  | .node _ _ _,e,s => transportRows C v c e (projectRows C v c s)

theorem project_node_measurable (C : Config D) (v : PhysicalNode D) (c : Shape v.1.val)
    (T : PacketTree (flagP C.s)) (e : T=shapeTree C.s C.s0 c) :
    Measurable (projectNode C v c T e) := by
  cases T with
  | leaf=>exact measurable_fst
  | node m d cs=>
    have mr : Measurable (projectRows C v c) := by
      apply Measurable.of_eval
      intro x
      let tag : TaggedRegister (prefixConfig C v.1) := ⟨c,x⟩
      exact (measurable_of_countable (strip _ c x)).comp ((measurable_pi_apply tag).comp measurable_snd)
    exact (transport_rows_meas C v c e).comp mr

private def nativeEvalUpdate (C : Config D) (T : PacketTree (flagP C.s)) :
    Update (EvalWord C T)
      (evaluate (flagP_nonneg C.s) (flagP_lt_one C.s0).le C.b0 C.b1 C.eta0 T).lawFun
      (packetCap C.b C.eta T) :=
  treeUpdate (flagP_nonneg C.s) (flagP_lt_one C.s0).le C.b0 C.b1 C.eta0 T

private theorem row_weight_transport (C : Config D) (v : PhysicalNode D) (c : Shape v.1.val)
    {T : PacketTree (flagP C.s)} (e : T=shapeTree C.s C.s0 c) (x y : EvalWord C T) :
    updateRow (shapeUpdate (prefixConfig C v.1) c) ((localEquiv C v c e).symm x)
      ((localEquiv C v c e).symm y)=updateRow (nativeEvalUpdate C T) x y := by
  subst T
  rfl

private theorem row_law_transport (C : Config D) (v : PhysicalNode D) (c : Shape v.1.val)
    {T : PacketTree (flagP C.s)} (e : T=shapeTree C.s C.s0 c) (x : EvalWord C T) :
    ((finiteRowKernel (shapeUpdate (prefixConfig C v.1) c)) ((localEquiv C v c e).symm x)).map
      (localEquiv C v c e)= (finiteRowKernel (nativeEvalUpdate C T)) x := by
  let A := prefixConfig C v.1
  let F := localEquiv C v c e
  let P := (finiteRowKernel (shapeUpdate A c)) (F.symm x)
  let Q := (finiteRowKernel (nativeEvalUpdate C T)) x
  apply Measure.ext_of_singleton
  intro y
  have hpre : F ⁻¹' {y}={F.symm y} := by
    ext t
    exact F.toEquiv.eq_symm_apply.symm
  change P.map F {y}=Q {y}
  rw [Measure.map_apply F.measurable (measurableSet_singleton _),hpre]
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top P _) (measure_ne_top Q _)).mp
  change P.real {F.symm y}=Q.real {y}
  have p : P.real {F.symm y}=
      updateRow (shapeUpdate A c) (F.symm x) (F.symm y) :=
    finiteWeight_singleton _ (update_row_law (shapeUpdate A c) (F.symm x)) _
  have q : Q.real {y}=updateRow (nativeEvalUpdate C T) x y :=
    finiteWeight_singleton _ (update_row_law (nativeEvalUpdate C T) x) _
  exact p.trans ((row_weight_transport C v c e x y).trans q.symm)

private theorem transport_rows_law (C : Config D) (v : PhysicalNode D) (c : Shape v.1.val)
    {T : PacketTree (flagP C.s)} (e : T=shapeTree C.s C.s0 c) :
    (Measure.infinitePi (fun x=>finiteRowKernel (shapeUpdate (prefixConfig C v.1) c) x)).map
      (transportRows C v c e)=Measure.infinitePi (fun x=>finiteRowKernel (nativeEvalUpdate C T) x) := by
  let A := prefixConfig C v.1
  let F := localEquiv C v c e
  let reindex (f : RootRegister A c→RootRegister A c) (x : EvalWord C T) := f (F.symm x)
  let decode (f : EvalWord C T→RootRegister A c) (x : EvalWord C T) := F (f x)
  let H := Measure.infinitePi (fun x=>finiteRowKernel (shapeUpdate A c) x)
  have mr : Measurable reindex := Measurable.of_eval (fun _=>measurable_pi_apply _)
  have md : Measurable decode := Measurable.of_eval (fun _=>F.measurable.comp (measurable_pi_apply _))
  have h : H.map reindex=Measure.infinitePi (fun x=>finiteRowKernel (shapeUpdate A c) (F.symm x)) :=
    Measure.map_infinitePi_infinitePi_of_inj F.symm.injective
  change H.map (decode ∘ reindex)=_
  rw [←Measure.map_map md mr,h,Measure.infinitePi_map_pi _ (fun _=>F.measurable)]
  apply congrArg Measure.infinitePi
  funext x
  exact row_law_transport C v c e x

private theorem leaf_base (C : Config D) :
    evaluatedRegisterLaw C (.leaf : PacketTree (flagP C.s)) = startCoin (flagRateUnit C) := by
  let P : Measure Bool := evaluatedRegisterLaw C (.leaf : PacketTree (flagP C.s))
  letI : IsProbabilityMeasure P := evaluatedRegisterLaw_prob C _
  change P=startCoin (flagRateUnit C)
  apply bool_measure_eq_of_true
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  change (evaluatedRegisterLaw C (.leaf : PacketTree (flagP C.s))).real {true}=
    (startCoin (flagRateUnit C)).real {true}
  rw [evaluatedRegisterLaw,finiteWeight_singleton,startCoin_true]
  change endpoints (flagP C.s) false true true=flagP C.s
  simp [endpoints,mix,atom]

private theorem common_bottom_seed (C : Config D) (v : PhysicalNode D) :
    (physicalUpdateLaw C).map (fun w=>(w v).1)=nodeSeedLaw C (.leaf : PacketTree (flagP C.s)) := by
  let A := prefixConfig C v.1
  letI (x : TaggedRegister A) : IsProbabilityMeasure (shapeKernel A x) := IsMarkovKernel.isProbabilityMeasure x
  letI : IsProbabilityMeasure (updateTapeLaw A) := by unfold updateTapeLaw;infer_instance
  let P := (iid Bool (startCoin (flagRateUnit C))).prod (updateTapeLaw A)
  have e : (physicalUpdateLaw C).map (fun w=>w v)=P := Measure.infinitePi_map_eval _ _
  change (physicalUpdateLaw C).map (Prod.fst ∘ fun w=>w v)=_
  rw [←Measure.map_map measurable_fst (measurable_pi_apply v),e]
  unfold P
  rw [Measure.map_fst_prod,measure_univ,one_smul]
  change iid Bool (startCoin (flagRateUnit C))=iid Bool (evaluatedRegisterLaw C .leaf)
  let F (μ : {q : Measure Bool // IsProbabilityMeasure q}) : Measure (Bool→Bool) :=
    letI := μ.property
    iid Bool μ.val
  let μ : {q : Measure Bool // IsProbabilityMeasure q} := ⟨startCoin (flagRateUnit C),inferInstance⟩
  let ν : {q : Measure Bool // IsProbabilityMeasure q} :=
    ⟨evaluatedRegisterLaw C (.leaf : PacketTree (flagP C.s)),evaluatedRegisterLaw_prob C _⟩
  have ev : μ=ν := Subtype.ext (leaf_base C).symm
  exact congrArg F ev

/-- One coordinate of the geometry-independent common field induces
exactly the B348 native tape of the typed physical subtree. -/
theorem common_projected_node_law (C : Config D) (v : PhysicalNode D) (c : Shape v.1.val)
    (T : PacketTree (flagP C.s)) (e : T=shapeTree C.s C.s0 c) :
    (physicalUpdateLaw C).map (fun w=>projectNode C v c T e (w v))=nodeSeedLaw C T := by
  cases T with
  | leaf=>exact common_bottom_seed C v
  | node m d cs=>
    have r : Measurable (physicalShapeRows C v c) := by
      apply Measurable.of_eval
      intro x
      let tag : TaggedRegister (prefixConfig C v.1) := ⟨c,x⟩
      exact (measurable_of_countable (strip _ c x)).comp
        ((measurable_pi_apply tag).comp (measurable_snd.comp (measurable_pi_apply v)))
    change (physicalUpdateLaw C).map (transportRows C v c e ∘ physicalShapeRows C v c)=_
    rw [←Measure.map_map (transport_rows_meas C v c e) r,physical_shape_rows_law,transport_rows_law]
    rfl

end
end C186BI
