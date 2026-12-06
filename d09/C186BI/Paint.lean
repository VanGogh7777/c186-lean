module
public import C186BI.Forest

@[expose] public section


/-! Native finite marked outputs conditional on fixed actual geometry,
using the common recursive register source and the very same
independent original leaf emission law. -/
namespace C186BI
open Set Finset MeasureTheory ProbabilityTheory C186AR C186AS C186BH C186BG
open scoped Classical ENNReal C186AR C186AS C186BG C186BH C186BF
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {I : Type*} {D : ℕ} (C : Config D) (u : Geometry) (l r : I→ℤ)

abbrev RootVector := ∀ i,RootRegister C (shapeOf C.rates u (l i) (r i))

def coveredFlag (w : RootVector C u l r) (a : ℤ) : Bool :=
  if h : ∃ i,rootAt C u a=some (l i,r i) then
    readRegister C (shapeOf C.rates u (l h.choose) (r h.choose)) (offset a (l h.choose)) (w h.choose)
  else false

private theorem covered_flag_measurable (a : ℤ) :
    Measurable (fun w : RootVector C u l r=>coveredFlag C u l r w a) := by
  unfold coveredFlag
  split
  · rename_i h
    exact (measurable_of_finite (readRegister C _ _)).comp (measurable_pi_apply h.choose)
  · exact measurable_const

def conditionalPaint (a : ℤ) (M : ℕ) (w : RootVector C u l r×LeafField C) : Fin M→Option Bool :=
  view a M (paintZ C.width (bottomMark C u)
    (fun x=>coveredFlag C u l r w.1 x || (w.2 x).1)
    (fun x i=>valueAt (if coveredFlag C u l r w.1 x then (w.2 x).2.1 else (w.2 x).2.2) i))

theorem conditional_paint_measurable (a : ℤ) (M : ℕ) :
    Measurable (conditionalPaint C u l r a M) := by
  apply Measurable.of_eval
  intro i
  apply paintZ_measurable
  · intro j
    exact measurable_const
  · intro j
    exact (measurable_of_finite (fun z : Bool×LeafSample C.width=>z.1 || z.2.1)).comp
      (((covered_flag_measurable C u l r j).comp measurable_fst).prodMk
        ((measurable_pi_apply j).comp measurable_snd))
  · intro j k
    exact (measurable_of_finite (fun z : Bool×LeafSample C.width=>
      valueAt (if z.1 then z.2.2.1 else z.2.2.2) k)).comp
      (((covered_flag_measurable C u l r j).comp measurable_fst).prodMk
        ((measurable_pi_apply j).comp measurable_snd))

private theorem native_old_paint_exact {a : ℤ} {M : ℕ}
    (cover : ∀ i : Fin M,∀ x∈sleeve C.width (a+(i.val:ℤ)),∃ j,rootAt C u x=some (l j,r j))
    (t : RootField C) (w : LeafField C) :
    conditionalPaint C u l r a M ((fun j=>t (l j) (shapeOf C.rates u (l j) (r j))),w)=
      view a M (renderSparse C (u,(t,w))) := by
  funext i
  unfold conditionalPaint renderSparse view paintZ
  dsimp only
  cases e : latest C.width (bottomMark C u) (a+(i.val:ℤ)) with
  | none => rfl
  | some x =>
    have hs := (latest_spec e).1
    have h := cover i x hs
    have eq :
        coveredFlag C u l r (fun j=>t (l j) (shapeOf C.rates u (l j) (r j))) x=
          anchoredFlag C u t x := by
      unfold coveredFlag anchoredFlag
      rw [dite_eq_left h]
      conv_rhs => rw [h.choose_spec]
      rfl
    simp only [codeAt,payloadAt,eq]

/-- Actual finite marked observations, including transparent marks,
have the same fixed-geometry law when the common physically indexed
root source replaces the former wholesale root tape. The window
cover consists of true enclosing roots for the source sleeves. -/
theorem common_finite_marked_window_exact [Fintype I]
    (x : I→ℤ) (br : ∀ i,rootAt C u (x i)=some (l i,r i)) (distinct : Function.Injective l)
    (Q₁ Q₀ : Measure (Grain C.width)) [IsProbabilityMeasure Q₁] [IsProbabilityMeasure Q₀]
    (a : ℤ) (M : ℕ)
    (cover : ∀ i : Fin M,∀ z∈sleeve C.width (a+(i.val:ℤ)),∃ j,rootAt C u z=some (l j,r j)) :
    let F := leafFieldLaw C Q₁ Q₀
    ((physicalUpdateLaw C).prod F).map
      (fun p=>conditionalPaint C u l r a M (commonForestRegisters C u x l r br p.1,p.2))=
    ((tapedRoots C).prod F).map (fun p=>view a M (renderSparse C (u,p))) := by
  let F := leafFieldLaw C Q₁ Q₀
  let A := commonForestRegisters C u x l r br
  let B (t : RootField C) : RootVector C u l r := fun i=>t (l i) (shapeOf C.rates u (l i) (r i))
  let G := conditionalPaint C u l r a M
  have mG : Measurable G := conditional_paint_measurable C u l r a M
  have mA : Measurable A := common_forest_registers_measurable C u x l r br
  have mB : Measurable B := Measurable.of_eval fun i=>
    (measurable_pi_apply _).comp (measurable_pi_apply (l i))
  have eq : G ∘ Prod.map B id=(fun p : Innovations C=>view a M (renderSparse C (u,p))) :=
    funext (fun p=>native_old_paint_exact C u l r cover p.1 p.2)
  change ((physicalUpdateLaw C).prod F).map (G ∘ Prod.map A id)=_
  rw [←Measure.map_map mG (mA.prodMap measurable_id),
    ←Measure.map_prod_map _ _ mA measurable_id,
    common_forest_registers_exact C u x l r br distinct,
    Measure.map_prod_map _ _ mB measurable_id,Measure.map_map mG (mB.prodMap measurable_id),eq]

/-- These finite root covers are available on the real original
almost-sure geometry, not an injected spacing or terminal assumption. -/
theorem native_finite_window_has_root_cover (a : ℤ) (M : ℕ) :
    ∀ᵐ u ∂uniformLine,
      ∃ (n : ℕ) (L R : Fin n→ℤ),
        (∀ i,rootAt C u (L i)=some (L i,R i)) ∧ Function.Injective L ∧
        (∀ i : Fin M,∀ z∈sleeve C.width (a+(i.val:ℤ)),
          ∃ j,rootAt C u z=some (L j,R j)) := by
  filter_upwards [native_all_cells_finite (fun _ : Unit=>C.rates (Fin.last D))
    (fun _=>C.topPositive)] with u roots
  let active := Finset.univ.biUnion fun i : Fin M=>sleeve C.width (a+(i.val:ℤ))
  let cell (x : ℤ) := (rootAt C u x).getD (0,0)
  have read (x : ℤ) : rootAt C u x=some (cell x) := by
    obtain ⟨l,r,h⟩:=roots () x
    have e : rootAt C u x=some (l,r) := cellAt_some.mpr h
    simp [cell,e]
  let S := active.image cell
  let d := Fintype.card (↥S)
  let p : Fin d≃↥S := (Fintype.equivFin _).symm
  let L (i : Fin d) := (p i).val.1
  let R (i : Fin d) := (p i).val.2
  have br (i : Fin d) : rootAt C u (L i)=some (L i,R i) := by
    obtain ⟨x,_,h⟩ := Finset.mem_image.mp (p i).property
    have E := read x
    rw [h] at E
    have z := cellAt_some.mp E
    apply cellAt_some.mpr
    exact ⟨le_rfl,z.1.trans_lt z.2.1,z.2.2.1,z.2.2.2.1,z.2.2.2.2⟩
  refine ⟨d,L,R,br,?_,?_⟩
  · intro i j h
    have a := br i
    rw [h] at a
    have E := Option.some.inj (a.symm.trans (br j))
    have er := congrArg (Prod.snd : ℤ×ℤ→ℤ) E
    change R i=R j at er
    apply p.injective
    apply Subtype.ext
    change (L i,R i)=(L j,R j)
    rw [h,er]
  · intro i z hs
    have ha : z∈active := Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hs⟩
    have h : cell z∈S := Finset.mem_image.mpr ⟨z,ha,rfl⟩
    let j := p.symm ⟨cell z,h⟩
    refine ⟨j,?_⟩
    have e : (p j).val=cell z := congrArg Subtype.val (p.apply_symm_apply ⟨cell z,h⟩)
    change rootAt C u z=some ((p j).val.1,(p j).val.2)
    rw [e]
    exact read z


end
end C186BI
