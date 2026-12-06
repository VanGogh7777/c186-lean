module
public import C186BG.Replay

@[expose] public section


/-! Fixed genuine geometry and any finite collection of disjoint
actual top roots. The independent seed coordinates are indexed by
the original physical (level,start), including all descendant nodes. -/
namespace C186BG
open Set MeasureTheory ProbabilityTheory C186AR C186AL C186AS C186BF
open scoped Classical ENNReal C186AR C186AS C186BG C186BF
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

private theorem distinct_top_walls {C : Config D} {u : Geometry} {x y l r a b : ℤ}
    (br : rootAt C u x=some (l,r)) (br' : rootAt C u y=some (a,b)) (different : l≠a) :
    r≤a ∨ b≤l := by
  have h := cellAt_some.mp br
  have g := cellAt_some.mp br'
  rcases lt_or_gt_of_ne different with lr|al
  · left
    by_contra! ar
    have eq := h.2.2.2.2 a lr ar
    rw [g.2.2.1] at eq
    contradiction
  · right
    by_contra! lb
    have eq := g.2.2.2.2 l al lb
    rw [h.2.2.1] at eq
    contradiction

private theorem actual_trace_physical_bounds (C : Config D) {u : Geometry} {x l r : ℤ}
    (br : rootAt C u x=some (l,r)) (v : NodePath (shapeTree C.s C.s0 (shapeOf C.rates u l r))) :
    l≤(nodeAddress l (physicalRootTrace C br) v).2 ∧ (nodeAddress l (physicalRootTrace C br) v).2<r := by
  let c := shapeOf C.rates u l r
  let P := physicalRootTrace C br
  have h := native_node_interval P v
  have lt : (nodeInterval P v).2.1<c.1 := h.2.2.2.1.trans_le h.2.2.1
  have w : (c.1:ℤ)=r-l := by
    have e := cellAt_some.mp br
    change ((r-l).toNat:ℤ)=r-l
    exact Int.toNat_of_nonneg (sub_nonneg.mpr (e.1.trans e.2.1.le))
  have L : (0:ℤ)≤((nodeInterval P v).2.1:ℤ) := by positivity
  have R : ((nodeInterval P v).2.1:ℤ)<(c.1:ℤ) := by exact_mod_cast lt
  change l≤l+((nodeInterval P v).2.1:ℤ) ∧ l+((nodeInterval P v).2.1:ℤ)<r
  rw [w] at R
  exact ⟨le_add_of_nonneg_right L,by linarith only [R]⟩

variable {I : Type*} {D : ℕ}

abbrev physicalTree (C : Config D) (u : Geometry) (l r : ℤ) :=
  shapeTree C.s C.s0 (shapeOf C.rates u l r)

abbrev ForestPath (C : Config D) (u : Geometry) (l r : I→ℤ) :=
  Σ i : I,NodePath (physicalTree C u (l i) (r i))

def forestAddress (C : Config D) (u : Geometry) (x l r : I→ℤ)
    (br : ∀ i,rootAt C u (x i)=some (l i,r i))
    (p : ForestPath C u l r) : ℕ×ℤ :=
  nodeAddress (l p.1) (physicalRootTrace C (br p.1)) p.2

theorem native_forest_address_injective (C : Config D) (u : Geometry) (x l r : I→ℤ)
    (br : ∀ i,rootAt C u (x i)=some (l i,r i)) (distinct : Function.Injective l) :
    Function.Injective (forestAddress C u x l r br) := by
  intro p q eq
  have E (v : ForestPath C u l r) :=
    actual_trace_physical_bounds C (br v.1) v.2
  have H : p.1=q.1 := by
    by_contra hn
    have ne : l p.1≠l q.1 := fun e=>hn (distinct e)
    have a : (forestAddress C u x l r br p).2=(forestAddress C u x l r br q).2 := congrArg Prod.snd eq
    rcases distinct_top_walls (br p.1) (br q.1) ne with h|h
    · exact (not_lt_of_ge ((E q).1.trans' h)) (a ▸ (E p).2)
    · exact (not_lt_of_ge ((E p).1.trans' h)) (a.symm ▸ (E q).2)
  obtain ⟨i,p⟩:=p
  obtain ⟨j,q⟩:=q
  change i=j at H
  subst j
  have e := native_node_address_injective (l i) (physicalRootTrace C (br i)) eq
  change p=q at e
  cases e
  rfl

variable (C : Config D) (u : Geometry) (x l r : I→ℤ)
    (br : ∀ i,rootAt C u (x i)=some (l i,r i)) (distinct : Function.Injective l)

abbrev familySeed (p : ForestPath C u l r) :=
  NodeSeed C (nodeTree (physicalTree C u (l p.1) (r p.1)) p.2)

def addressEquiv := Equiv.ofInjective _ (native_forest_address_injective C u x l r br distinct)

abbrev PhysicalForestTape :=
  ∀ a : Set.range (forestAddress C u x l r br),familySeed C u l r ((addressEquiv C u x l r br distinct).symm a)

def physicalForestTapeLaw : Measure (PhysicalForestTape C u x l r br distinct) :=
  Measure.infinitePi (fun a=>let p := (addressEquiv C u x l r br distinct).symm a
    nodeSeedLaw C (nodeTree (physicalTree C u (l p.1) (r p.1)) p.2))

def recoverNestedTapes : PhysicalForestTape C u x l r br distinct ≃ᵐ
    (∀ i, GeneTape C (physicalTree C u (l i) (r i))) :=
  (MeasurableEquiv.piCongrLeft (familySeed C u l r) (addressEquiv C u x l r br distinct).symm).trans
    (MeasurableEquiv.piCurry (fun (i : I) v=>familySeed C u l r ⟨i,v⟩))

private theorem physical_tapes_product :
    (physicalForestTapeLaw C u x l r br distinct).map (recoverNestedTapes C u x l r br distinct)=
      Measure.infinitePi (fun i=>geneTapeLaw C (physicalTree C u (l i) (r i))) := by
  let μ := fun p : ForestPath C u l r=>nodeSeedLaw C (nodeTree (physicalTree C u (l p.1) (r p.1)) p.2)
  let F := MeasurableEquiv.piCongrLeft (familySeed C u l r) (addressEquiv C u x l r br distinct).symm
  let G := MeasurableEquiv.piCurry (fun (i : I) v=>familySeed C u l r ⟨i,v⟩)
  change (physicalForestTapeLaw C u x l r br distinct).map (G ∘ F)=_
  rw [←Measure.map_map G.measurable F.measurable]
  have e : (physicalForestTapeLaw C u x l r br distinct).map F=Measure.infinitePi μ :=
    Measure.infinitePi_map_piCongrLeft μ _
  rw [e]
  exact Measure.infinitePi_map_piCurry (fun i v=>μ ⟨i,v⟩)

def physicalForestReplay (w : PhysicalForestTape C u x l r br distinct) (i : I) :
    EvalWord C (physicalTree C u (l i) (r i)) :=
  bottomUp C _ ((recoverNestedTapes C u x l r br distinct) w i)

theorem physical_forest_replay_measurable :
    Measurable (physicalForestReplay C u x l r br distinct) :=
  (Measurable.of_eval fun i=>(bottom_up_measurable C _).comp (measurable_pi_apply i)).comp
    (recoverNestedTapes C u x l r br distinct).measurable

/-- Conditional on this actual geometry, bottom-up updates on distinct
physical addresses produce exactly the product of native whole-root
register laws. No common across-geometry glue is used. -/
theorem physical_forest_replay_law :
    (physicalForestTapeLaw C u x l r br distinct).map (physicalForestReplay C u x l r br distinct)=
      Measure.infinitePi (fun i=>evaluatedRegisterLaw C (physicalTree C u (l i) (r i))) := by
  let F (w : ∀ i, GeneTape C (physicalTree C u (l i) (r i))) (i : I) :=
    bottomUp C (physicalTree C u (l i) (r i)) (w i)
  have mF : Measurable F := Measurable.of_eval
    (fun i=>(bottom_up_measurable C _).comp (measurable_pi_apply i))
  change (physicalForestTapeLaw C u x l r br distinct).map
    (F ∘ recoverNestedTapes C u x l r br distinct)=_
  rw [←Measure.map_map mF (recoverNestedTapes C u x l r br distinct).measurable,
    physical_tapes_product,Measure.infinitePi_map_pi _ (fun i=>bottom_up_measurable C _)]
  simp_rw [bottom_up_register_law]

private theorem root_eval_cast (c : Shape D) :
    let T := shapeTree C.s C.s0 c
    let f : EvalWord C T→RootRegister C c := fun w=>w
    (evaluatedRegisterLaw C T).map f=rootRegisterLaw C c := by
  dsimp only
  let T := shapeTree C.s C.s0 c
  let f : EvalWord C T→RootRegister C c := fun w=>w
  have mf : Measurable f := measurable_of_finite _
  apply Measure.ext_of_singleton
  intro z
  change (evaluatedRegisterLaw C T).map f {z}=rootRegisterLaw C c {z}
  rw [Measure.map_apply mf (measurableSet_singleton _)]
  change evaluatedRegisterLaw C T {(z : EvalWord C T)}=rootRegisterLaw C c {z}
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  change (evaluatedRegisterLaw C T).real {(z : EvalWord C T)}=(rootRegisterLaw C c).real {z}
  rw [evaluatedRegisterLaw,finiteWeight_singleton,rootRegisterLaw,finiteWeight_singleton]
  rfl

/-- The new physically indexed conditional read and the already
formalized wholesale root tape agree on every finite collection
of distinct true roots in the *same fixed* geometry. -/
theorem bottom_up_equals_native_root_reads [Fintype I] :
    let f (w : PhysicalForestTape C u x l r br distinct) :
      ∀ i, RootRegister C (shapeOf C.rates u (l i) (r i)) :=
      fun i=>physicalForestReplay C u x l r br distinct w i
    (physicalForestTapeLaw C u x l r br distinct).map f=
      (tapedRoots C).map (fun t i=>t (l i) (shapeOf C.rates u (l i) (r i))) := by
  dsimp only
  let c (i : I) := shapeOf C.rates u (l i) (r i)
  let f (i : I) : EvalWord C (physicalTree C u (l i) (r i))→RootRegister C (c i) := fun w=>w
  have mf (i : I) : Measurable (f i) := measurable_of_finite _
  let F (z : ∀ i,EvalWord C (physicalTree C u (l i) (r i))) (i : I) := f i (z i)
  have mF : Measurable F := Measurable.of_eval fun i=>(mf i).comp (measurable_pi_apply i)
  change (physicalForestTapeLaw C u x l r br distinct).map
    (F ∘ physicalForestReplay C u x l r br distinct)= (tapedRoots C).map (fun t i=>t (l i) (c i))
  rw [←Measure.map_map mF (physical_forest_replay_measurable C u x l r br distinct),
    physical_forest_replay_law,Measure.infinitePi_map_pi _ mf,Measure.infinitePi_eq_pi,
    distinct_roots_exact_finite_law C distinct c]
  have eq (i : I) : (evaluatedRegisterLaw C (physicalTree C u (l i) (r i))).map (f i)=rootRegisterLaw C (c i) :=
    root_eval_cast C (c i)
  simp_rw [eq]

end
end C186BG
