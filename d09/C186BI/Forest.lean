module
public import C186BI.Projection

@[expose] public section


/-! Pull the one common physical tape back onto every node of an
actual finite forest. Its ancestry-dependent fibers reproduce the
old register reads on the fixed genuine geometry. -/
namespace C186BI
open Set MeasureTheory ProbabilityTheory C186AR C186AL C186AS C186BF C186BG C186BH
open scoped Classical ENNReal C186AR C186AS C186BF C186BG C186BH
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

variable {I : Type*} {D : ℕ} (C : Config D) (u : Geometry) (x l r : I→ℤ)
    (br : ∀ i,rootAt C u (x i)=some (l i,r i))

def addressed (p : ForestPath C u l r) : PhysicalNode D :=
  pathAddress C (br p.1) p.2

def localTree (p : ForestPath C u l r) : PacketTree (flagP C.s) :=
  nodeTree (ActualTree C u (l p.1) (r p.1)) p.2

def foldSite (p : ForestPath C u l r) (s : PhysicalSeed C (addressed C u x l r br p)) :
    NodeSeed C (localTree C u l r p) :=
  projectNode C (addressed C u x l r br p) (pathShape C (br p.1) p.2)
    (localTree C u l r p) (native_path_relative_shape C (br p.1) p.2) s

def commonForestTapes (w : PhysicalUpdateField C) (i : I) :
    GeneTape C (ActualTree C u (l i) (r i)) :=
  fun p=>foldSite C u x l r br ⟨i,p⟩ (w (addressed C u x l r br ⟨i,p⟩))

theorem common_forest_tapes_measurable :
    Measurable (commonForestTapes C u x l r br) := by
  apply Measurable.of_eval
  intro i
  apply Measurable.of_eval
  intro p
  exact (project_node_measurable _ _ _ _ _).comp (measurable_pi_apply _)

/-- Simultaneously for all descendants of all given actual roots,
local projections of the one common law give exactly the separately
independent native recursive tape blocks, at this geometry. -/
theorem common_forest_tapes_law (distinct : Function.Injective l) :
    (physicalUpdateLaw C).map (commonForestTapes C u x l r br)=
      Measure.infinitePi (fun i=>geneTapeLaw C (ActualTree C u (l i) (r i))) := by
  let P := physicalUpdateLaw C
  let J := ForestPath C u l r
  let a := addressed C u x l r br
  let f (w : PhysicalUpdateField C) (p : J) := w (a p)
  let g (w : ∀ p : J,PhysicalSeed C (a p)) (p : J) := foldSite C u x l r br p (w p)
  let B (i : I) (p : NodePath (ActualTree C u (l i) (r i))) := NodeSeed C (localTree C u l r ⟨i,p⟩)
  let R := MeasurableEquiv.piCurry B
  have ma : Function.Injective a := by
    intro p q h
    apply native_forest_address_injective C u x l r br distinct
    exact congrArg (fun v : PhysicalNode D=>(v.1.val,v.2)) h
  have mf : Measurable f := Measurable.of_eval (fun _=>measurable_pi_apply _)
  have gp (p : J) : Measurable (foldSite C u x l r br p) := project_node_measurable _ _ _ _ _
  have mg : Measurable g := Measurable.of_eval (fun p=>(gp p).comp (measurable_pi_apply _))
  have e : P.map f=Measure.infinitePi (fun p=> P.map (fun w=>w (a p))) := by
    unfold P physicalUpdateLaw
    rw [show (Measure.infinitePi _).map f=Measure.infinitePi _ from
      Measure.map_infinitePi_infinitePi_of_inj ma]
    simp_rw [Measure.infinitePi_map_eval]
    rfl
  have e' (p : J) :
      (P.map (fun w=>w (a p))).map (foldSite C u x l r br p)=nodeSeedLaw C (localTree C u l r p) := by
    rw [Measure.map_map (gp p) (measurable_pi_apply _)]
    exact common_projected_node_law _ _ _ _ _
  change P.map (R ∘ (g ∘ f))=_
  rw [←Measure.map_map R.measurable (mg.comp mf),←Measure.map_map mg mf,e,
    Measure.infinitePi_map_pi _ gp]
  simp_rw [e']
  exact Measure.infinitePi_map_piCurry (fun i p=>nodeSeedLaw C (localTree C u l r ⟨i,p⟩))

private theorem evaluated_as_original (c : Shape D) :
    let Tk := shapeTree C.s C.s0 c
    let f : EvalWord C Tk→RootRegister C c := fun y=>y
    (evaluatedRegisterLaw C Tk).map f=rootRegisterLaw C c := by
  dsimp only
  let Tk := shapeTree C.s C.s0 c
  let f : EvalWord C Tk→RootRegister C c := fun y=>y
  have mf : Measurable f := measurable_of_finite _
  apply Measure.ext_of_singleton
  intro z
  change (evaluatedRegisterLaw C Tk).map f {z}=rootRegisterLaw C c {z}
  rw [Measure.map_apply mf (measurableSet_singleton _)]
  change evaluatedRegisterLaw C Tk {(z : EvalWord C Tk)}=rootRegisterLaw C c {z}
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  change (evaluatedRegisterLaw C Tk).real {(z : EvalWord C Tk)}=(rootRegisterLaw C c).real {z}
  rw [evaluatedRegisterLaw,finiteWeight_singleton,rootRegisterLaw,finiteWeight_singleton]
  rfl

def commonForestRegisters (w : PhysicalUpdateField C) :
    ∀ i,RootRegister C (shapeOf C.rates u (l i) (r i)) :=
  fun i=>bottomUp C (ActualTree C u (l i) (r i)) (commonForestTapes C u x l r br w i)

theorem common_forest_registers_measurable : Measurable (commonForestRegisters C u x l r br) := by
  let f (w : ∀ i, GeneTape C (ActualTree C u (l i) (r i))) :
      ∀ i,RootRegister C (shapeOf C.rates u (l i) (r i)) :=
    fun i=>bottomUp C _ (w i)
  let conv (i : I) (y : EvalWord C (ActualTree C u (l i) (r i))) :
      RootRegister C (shapeOf C.rates u (l i) (r i)) := y
  have m (i : I) : Measurable (conv i) := measurable_of_finite _
  have mf : Measurable f := Measurable.of_eval (fun i=>(m i).comp
    ((bottom_up_measurable C _).comp (measurable_pi_apply i)))
  exact mf.comp (common_forest_tapes_measurable C u x l r br)

/-- The actual finite collection of root reads from the one common
field equals the original wholesale native register measure,
conditional on the given genuine geometry. -/
theorem common_forest_registers_exact [Fintype I] (distinct : Function.Injective l) :
    (physicalUpdateLaw C).map (commonForestRegisters C u x l r br)=
      (tapedRoots C).map (fun t i=>t (l i) (shapeOf C.rates u (l i) (r i))) := by
  let c (i : I) := shapeOf C.rates u (l i) (r i)
  let f (i : I) (w : GeneTape C (ActualTree C u (l i) (r i))) : RootRegister C (c i) :=
    bottomUp C _ w
  let G (w : ∀ i,GeneTape C (ActualTree C u (l i) (r i))) (i : I) := f i (w i)
  let conv (i : I) (z : EvalWord C (ActualTree C u (l i) (r i))) : RootRegister C (c i) := z
  have m (i : I) : Measurable (conv i) := measurable_of_finite _
  have mf (i : I) : Measurable (f i) := (m i).comp (bottom_up_measurable C _)
  have mG : Measurable G := Measurable.of_eval (fun i=>(mf i).comp (measurable_pi_apply i))
  have F (i : I) :
      (geneTapeLaw C (ActualTree C u (l i) (r i))).map (f i)=rootRegisterLaw C (c i) := by
    change (geneTapeLaw C (ActualTree C u (l i) (r i))).map
      (conv i ∘ bottomUp C (ActualTree C u (l i) (r i)))=_
    rw [←Measure.map_map (m i) (bottom_up_measurable C _),bottom_up_register_law]
    exact evaluated_as_original C (c i)
  change (physicalUpdateLaw C).map (G ∘ commonForestTapes C u x l r br)=_
  rw [←Measure.map_map mG (common_forest_tapes_measurable C u x l r br),
    common_forest_tapes_law C u x l r br distinct,Measure.infinitePi_map_pi _ mf,
    distinct_roots_exact_finite_law C distinct c]
  simp_rw [F]
  exact Measure.infinitePi_eq_pi _

end
end C186BI
