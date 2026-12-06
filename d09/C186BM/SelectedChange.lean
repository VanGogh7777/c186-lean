module
public import C186BM.RawLeaf

@[expose] public section


/-! Measured change of the actual full proposal and its replayed
output, at a true selected node conditional only on its geometry. -/
namespace C186BM
open Set Finset MeasureTheory ProbabilityTheory C186AR C186AL C186AQ C186AS C186BF C186BG C186BH C186BI C186BK C186BL C186F
open scoped Classical ENNReal BigOperators C186AR C186AS C186BF C186BG C186BH ProbabilityTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
set_option maxHeartbeats 2900000

private def childTape (C : Config D) {m : ℕ} {d : NodeData (flagP C.s) m}
    {cs : Fin (m+1)→PacketTree (flagP C.s)}
    (w : GeneTape C (.node m d cs)) (j : Fin (m+1)) : GeneTape C (cs j) :=
  fun v=>w (some ⟨j,v⟩)

private def proposal (C : Config D) :
    (T : PacketTree (flagP C.s))→GeneTape C T→EvalWord C T
  | .leaf,w=>bottomUp C .leaf w
  | .node _ _ cs,w=>fun j=>bottomUp C (cs j) (childTape C w j)

private def trueUpdate (C : Config D) (T : PacketTree (flagP C.s)) :
    Update (EvalWord C T)
      (evaluate (flagP_nonneg C.s) (flagP_lt_one C.s0).le C.b0 C.b1 C.eta0 T).lawFun
      (packetCap C.b C.eta T) :=
  treeUpdate (flagP_nonneg C.s) (flagP_lt_one C.s0).le C.b0 C.b1 C.eta0 T

private def nodePair (C : Config D) (T : PacketTree (flagP C.s)) (w : GeneTape C T) :
    EvalWord C T×EvalWord C T := (proposal C T w,bottomUp C T w)

private theorem proposal_measurable (C : Config D) (T : PacketTree (flagP C.s)) :
    Measurable (proposal C T) := by
  cases T with
  | leaf=>exact bottom_up_measurable C _
  | node m d cs=>
    exact Measurable.of_eval fun j=>(bottom_up_measurable C (cs j)).comp
      (Measurable.of_eval fun _=>measurable_pi_apply _)

private theorem weight_atom {X : Type*} [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    (P : X→ℝ) (hp : law P) (x : X) : finiteWeight P hp {x}=ENNReal.ofReal (P x) :=
  (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm.trans
    (congrArg ENNReal.ofReal (finiteWeight_singleton P hp x))

private theorem child_proposal_exact (C : Config D) {m : ℕ}
    (d : NodeData (flagP C.s) m) (cs : Fin (m+1)→PacketTree (flagP C.s)) :
    let T := PacketTree.node m d cs
    let U := trueUpdate C T
    (geneTapeLaw C T).map (proposal C T)=finiteWeight U.proposal U.proposalLaw := by
  let T := PacketTree.node m d cs
  let U := trueUpdate C T
  let raw (w : GeneTape C T) (j : Fin (m+1)) := childTape C w j
  let out (w : ∀ j,GeneTape C (cs j)) (j : Fin (m+1)) := bottomUp C (cs j) (w j)
  have mr : Measurable raw := Measurable.of_eval fun _=>Measurable.of_eval fun _=>measurable_pi_apply _
  have mo : Measurable out := Measurable.of_eval fun j=>(bottom_up_measurable C (cs j)).comp (measurable_pi_apply j)
  have F : (geneTapeLaw C T).map (proposal C T)=Measure.infinitePi (fun j=>evaluatedRegisterLaw C (cs j)) := by
    change (geneTapeLaw C T).map (out ∘ raw)=_
    rw [←Measure.map_map mo mr,show (geneTapeLaw C T).map raw=_
      from ordered_child_tapes_product C d cs,
      Measure.infinitePi_map_pi _ (fun j=>bottom_up_measurable C (cs j))]
    simp_rw [bottom_up_register_law]
  change (geneTapeLaw C T).map (proposal C T)=_
  rw [F]
  apply Measure.ext_of_singleton
  intro x
  have e : (finiteWeight U.proposal U.proposalLaw) {(x : EvalWord C T)}=
      ENNReal.ofReal (U.proposal x) := weight_atom _ _ _
  apply Eq.trans _ e.symm
  rw [Measure.infinitePi_singleton_of_fintype]
  simp_rw [evaluatedRegisterLaw,weight_atom]
  change (∏ j,ENNReal.ofReal ((evaluate (flagP_nonneg C.s) (flagP_lt_one C.s0).le
    C.b0 C.b1 C.eta0 (cs j)).lawFun (x j)))=
    ENNReal.ofReal (∏ j,(evaluate (flagP_nonneg C.s) (flagP_lt_one C.s0).le
      C.b0 C.b1 C.eta0 (cs j)).lawFun (x j))
  exact (ENNReal.ofReal_prod_of_nonneg (fun j _=>(evaluate (flagP_nonneg C.s)
    (flagP_lt_one C.s0).le C.b0 C.b1 C.eta0 (cs j)).goodLaw.1 (x j))).symm

private theorem proposal_independent_fresh_rows (C : Config D) {m : ℕ}
    (d : NodeData (flagP C.s) m) (cs : Fin (m+1)→PacketTree (flagP C.s)) :
    let T := PacketTree.node m d cs
    let μ := geneTapeLaw C T
    μ.map (fun w=>(proposal C T w,w none))=(μ.map (proposal C T)).prod (nodeSeedLaw C T) := by
  let T := PacketTree.node m d cs
  let μ := geneTapeLaw C T
  let S : Set (NodePath T) := {j | j≠none}
  let Z : Set (NodePath T) := {none}
  let A (u : ∀ j : S,NodeSeed C (nodeTree T j)) (i : Fin (m+1)) :=
    bottomUp C (cs i) (fun q=>u ⟨some ⟨i,q⟩,by simp [S]⟩)
  let B (u : ∀ j : Z,NodeSeed C (nodeTree T j)) := u ⟨none,Set.mem_singleton _⟩
  have ma : Measurable A := Measurable.of_eval (fun j=>(bottom_up_measurable C (cs j)).comp
    (Measurable.of_eval fun _=>measurable_pi_apply _))
  have mb : Measurable B := measurable_pi_apply _
  have sep : Disjoint S Z := by
    apply Set.disjoint_left.mpr
    intro i h hz
    exact h (Set.mem_singleton_iff.mp hz)
  have iI : iIndepFun (fun i (w : GeneTape C T)=>w i) μ :=
    iIndepFun_infinitePi (X:=fun _ x=>x) (fun _=>measurable_id)
  let f (w : GeneTape C T) (i : S) := w i
  let g (w : GeneTape C T) (i : Z) := w i
  have mf : Measurable f := Measurable.of_eval (fun _=>measurable_pi_apply _)
  have mg : Measurable g := Measurable.of_eval (fun _=>measurable_pi_apply _)
  have jI : IndepFun (A ∘ f) (B ∘ g) μ := (iI.indepFun_set S Z sep (fun _=>measurable_pi_apply _)).comp ma mb
  have W := jI.map_prod_eq_prod_map_map (ma.comp mf).aemeasurable (mb.comp mg).aemeasurable
  change μ.map (fun w=>(proposal C T w,w none))=(μ.map (proposal C T)).prod (μ.map (fun w=>w none)) at W
  rw [show (μ.map (fun w=>w none))=nodeSeedLaw C T from Measure.infinitePi_map_eval _ _] at W
  exact W

private theorem joint_finite_law {X : Type*} [Fintype X] {Q : X→ℝ} {cap : ℝ}
    (U : Update X Q cap) : law (fun v : X×X=>U.joint v.1 v.2) := by
  refine ⟨fun x=>U.nonnegative x.1 x.2,?_⟩
  rw [Fintype.sum_prod_type]
  simp_rw [U.leftLaw]
  exact U.proposalLaw.2

private theorem replay_pair_exact (C : Config D) {m : ℕ}
    (d : NodeData (flagP C.s) m) (cs : Fin (m+1)→PacketTree (flagP C.s)) :
    let T := PacketTree.node m d cs
    let U := trueUpdate C T
    (geneTapeLaw C T).map (nodePair C T)=
      finiteWeight (fun z : EvalWord C T×EvalWord C T=>U.joint z.1 z.2) (joint_finite_law U) := by
  let T := PacketTree.node m d cs
  let U := trueUpdate C T
  let P := finiteWeight U.proposal U.proposalLaw
  let R := nodeSeedLaw C T
  let f (p : EvalWord C T×NodeSeed C T) := (p.1,p.2 p.1)
  let g (w : GeneTape C T) := (proposal C T w,w none)
  have mf : Measurable f := by
    apply measurable_fst.prodMk
    exact switch_measurable measurable_fst (fun x (p : EvalWord C T×NodeSeed C T)=>p.2 x)
      (fun x=>(measurable_pi_apply x).comp measurable_snd)
  have mg : Measurable g := (proposal_measurable C T).prodMk (measurable_pi_apply none)
  change (geneTapeLaw C T).map (f ∘ g)=_
  rw [←Measure.map_map mf mg,proposal_independent_fresh_rows,child_proposal_exact]
  apply Measure.ext_of_singleton
  rintro ⟨x,y⟩
  have seteq : f ⁻¹' {(x,y)}=({x}:Set (EvalWord C T))×ˢ
      ((fun r : NodeSeed C T=>r x) ⁻¹' {y}) := by
    ext t
    rcases t with ⟨u,r⟩
    change (u,r u)=(x,y) ↔ u=x ∧ r x=y
    constructor
    · intro h
      have e : u=x := congrArg Prod.fst h
      have q : r u=y := congrArg Prod.snd h
      subst u
      exact ⟨rfl,q⟩
    · rintro ⟨rfl,h⟩
      rw [h]
  rw [Measure.map_apply mf (measurableSet_singleton _),seteq,Measure.prod_prod,
    ←Measure.map_apply (measurable_pi_apply x) (measurableSet_singleton y)]
  have E : (R.map (fun r : NodeSeed C T=>r x))=(finiteRowKernel U) x :=
    Measure.infinitePi_map_eval _ _
  change P {x} * (R.map (fun r : NodeSeed C T=>r x)) {y}=_
  rw [E]
  change finiteWeight U.proposal U.proposalLaw {x} *
    finiteWeight (updateRow U x) (update_row_law U x) {y}=_
  rw [weight_atom,weight_atom,weight_atom,←ENNReal.ofReal_mul (U.proposalLaw.1 x),update_row_recovers_joint]

private theorem node_change_budget (C : Config D) (T : PacketTree (flagP C.s)) :
    (geneTapeLaw C T).real {w | proposal C T w≠bottomUp C T w} ≤ packetCap C.b C.eta T := by
  cases T with
  | leaf=>simp [proposal,packetCap,Measure.real]
  | node m d cs=>
    let T := PacketTree.node m d cs
    let U := trueUpdate C T
    let f (p : EvalWord C T×EvalWord C T) := decide (p.1≠p.2)
    have mf : Measurable (nodePair C T) :=
      (proposal_measurable C T).prodMk (bottom_up_measurable C T)
    have hm : MeasurableSet {z : EvalWord C T×EvalWord C T | f z=true} :=
      ((measurable_of_finite f) (measurableSet_singleton _))
    have A : {w | proposal C T w≠bottomUp C T w}=nodePair C T ⁻¹' {z| f z=true} := by
      ext w
      simp [f,nodePair]
    change (geneTapeLaw C T).real {w | proposal C T w≠bottomUp C T w} ≤ _
    rw [A,Measure.real,←Measure.map_apply mf hm,replay_pair_exact,finiteWeight_event]
    have nn : 0≤ex (fun p : EvalWord C T×EvalWord C T=>U.joint p.1 p.2)
        (fun p=>if f p then 1 else 0) :=
      Finset.sum_nonneg (fun z _=>mul_nonneg (U.nonnegative z.1 z.2) (by dsimp only;split <;> norm_num))
    rw [ENNReal.toReal_ofReal nn]
    unfold ex
    rw [Fintype.sum_prod_type]
    have E (x y : EvalWord C T) :
        U.joint x y*(if f (x,y) then (1:ℝ) else 0)=(if x=y then 0 else U.joint x y) := by
      by_cases h : x=y <;> simp [f,h]
    simp_rw [E]
    exact U.change_bound

private theorem sub_tape_measurable (C : Config D) (T : PacketTree (flagP C.s)) (q : NodePath T) :
    Measurable (fun w : GeneTape C T=>subTape C T w q) :=
  Measurable.of_eval fun j=>(measurable_of_finite
    (cast (congrArg (NodeSeed C) (append_tree T q j)))).comp (measurable_pi_apply _)

private theorem sub_tape_law (C : Config D) (T : PacketTree (flagP C.s)) (q : NodePath T) :
    (geneTapeLaw C T).map (fun w=>subTape C T w q)=geneTapeLaw C (nodeTree T q) := by
  induction T with
  | leaf =>
    cases q
    have e : (fun w : GeneTape C (.leaf : PacketTree (flagP C.s))=>subTape C .leaf w ())=id := by
      funext w v
      cases v
      rfl
    rw [e,Measure.map_id]
    rfl
  | node m d cs ih =>
    cases q with
    | none =>
      have e : (fun w : GeneTape C (.node m d cs)=>subTape C (.node m d cs) w none)=id := by
        funext w v
        rfl
      rw [e,Measure.map_id]
      rfl
    | some q =>
      let T := PacketTree.node m d cs
      let j := q.1
      let F (w : GeneTape C T) (i : Fin (m+1)) := childTape C w i
      let G (w : GeneTape C (cs j)) := subTape C (cs j) w q.2
      have mF : Measurable F := Measurable.of_eval (fun _=>Measurable.of_eval fun _=>measurable_pi_apply _)
      have mG : Measurable G := sub_tape_measurable C (cs j) q.2
      change (geneTapeLaw C T).map (G ∘ ((fun w=>w j) ∘ F))=_
      rw [←Measure.map_map mG ((measurable_pi_apply j).comp mF),←Measure.map_map (measurable_pi_apply j) mF,
        show (geneTapeLaw C T).map F=_ from ordered_child_tapes_product C d cs,
        Measure.infinitePi_map_eval]
      exact ih j q.2

private theorem native_tape_exact (C : Config D) {u : Geometry} {x l r : ℤ}
    (b : rootAt C u x=some (l,r)) :
    (physicalUpdateLaw C).map (nativeTape C b)=geneTapeLaw C (NativeT C u l r) := by
  let X := fun _ : Unit=>x
  let L := fun _ : Unit=>l
  let R := fun _ : Unit=>r
  let rb : ∀ i,rootAt C u (X i)=some (L i,R i) := fun _=>b
  let F := commonForestTapes C u X L R rb
  change (physicalUpdateLaw C).map ((fun w=>w ()) ∘ F)=_
  rw [←Measure.map_map (measurable_pi_apply ()) (common_forest_tapes_measurable C u X L R rb),
    common_forest_tapes_law C u X L R rb (fun i j _=>Subsingleton.elim i j),Measure.infinitePi_map_eval]

private theorem changed_is_actual_subpair (C : Config D) (T : PacketTree (flagP C.s))
    (w : GeneTape C T) (v : LeafPath T) (n : ℕ) :
    let p := cutPath T v n
    let S := nodeTree T p
    let a := subTape C T w p
    changedAt C T w v n ↔ proposal C S a≠bottomUp C S a := by
  induction T generalizing n with
  | leaf=>simp [proposal,changedAt,cutPath,nodeTree]
  | node m d cs ih=>
    cases n with
    | zero=>
      have e : subTape C (.node m d cs) w none=w := by funext j;rfl
      change _ ↔ proposal C (.node m d cs) (subTape C (.node m d cs) w none)≠_
      rw [e]
      exact ne_comm
    | succ n=>exact ih v.1 (childTape C w v.1) v.2 n

/-- At the actual ancestor selected by the native route, the change
probability is the genuine same-world assembled-proposal/output
event. Geometry is fixed; the child words and own fresh tape retain
the independent native genealogy law. -/
theorem native_selected_change_probability (C : Config D) {u : Geometry} {x l r : ℤ}
    (b : rootAt C u x=some (l,r)) (n : ℕ) :
    let a := cutBounds C b n
    (physicalUpdateLaw C).real {w | nativeChangedAt C b w n}≤
      C.b*(1+((a.2-a.1).toNat:ℝ))^(-C.eta) := by
  let T := NativeT C u l r
  let q := cutPath T (nativeRoute C b) n
  let S := nodeTree T q
  let A := prefixConfig C (cutLevel C b n)
  let a := cutBounds C b n
  let f := fun w : PhysicalUpdateField C=>subTape C T (nativeTape C b w) q
  let F (w : GeneTape C S) := proposal C S w≠bottomUp C S w
  have mt : Measurable (nativeTape C b) :=
    (measurable_pi_apply ()).comp
      (common_forest_tapes_measurable C u (fun _ : Unit=>x) (fun _=>l) (fun _=>r) (fun _=>b))
  have mf : Measurable f := (sub_tape_measurable C T q).comp mt
  have hF : MeasurableSet {w | F w} := by
    have md : Measurable (nodePair C S) :=
      (proposal_measurable C S).prodMk (bottom_up_measurable C S)
    let J : Set (EvalWord C S×EvalWord C S) := {z | z.1≠z.2}
    change MeasurableSet (nodePair C S ⁻¹' J)
    exact md J.to_countable.measurableSet
  have eq : {w | nativeChangedAt C b w n}=f ⁻¹' {w | F w} := by
    ext w
    exact changed_is_actual_subpair C T (nativeTape C b w) (nativeRoute C b) n
  have E : (physicalUpdateLaw C).map f=geneTapeLaw C S := by
    change (physicalUpdateLaw C).map ((fun w=>subTape C T w q) ∘ nativeTape C b)=_
    rw [←Measure.map_map (sub_tape_measurable C T q) mt,native_tape_exact,sub_tape_law]
  change (physicalUpdateLaw C).real {w | nativeChangedAt C b w n}≤_
  rw [Measure.real,eq,←Measure.map_apply mf hF,E,←Measure.real]
  apply (node_change_budget C S).trans
  have br : rootAt A u x=some a := (native_cut_is_actual_cell C b n).2
  have H : S=shapeTree A.s A.s0 (shapeOf A.rates u a.1 a.2) := native_path_relative_shape C b q
  rw [H]
  have g : admissible (shapeOf A.rates u a.1 a.2) :=
    actual_shape_admissible A.rates A.descending (cellAt_some.mp br)
  let U := shapeOf A.rates u a.1 a.2
  have bound' {K : ℕ} (B : Config K) (c : Shape K) (h : admissible c) :
      packetCap B.b B.eta (shapeTree B.s B.s0 c)≤B.b*(1+(c.1:ℝ))^(-B.eta) := by
    unfold shapeTree
    rw [dite_eq_left h]
    cases K with
    | zero=>exact mul_nonneg B.b0.le (Real.rpow_nonneg (by positivity) _)
    | succ K=>rfl
  exact bound' A U g

end
end C186BM
