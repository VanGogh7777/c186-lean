module
public import C186BJ.KeyReplay
public import C186BI.Paint

@[expose] public section


/-! One measurable marked line, with the native root selector and
unmodified leaf sleeves, built from one common indexed field. -/
namespace C186BJ
open Set MeasureTheory ProbabilityTheory C186AR C186AS C186BI C186BH
open scoped Classical ENNReal C186AR C186AS C186BF C186BG C186BH
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

def replayRootField (C : Config D) (w : PhysicalUpdateField C) : RootField C :=
  fun l c=>replayRoot C l c w

theorem replay_root_field_measurable (C : Config D) : Measurable (replayRootField C) :=
  Measurable.of_eval (fun l=>Measurable.of_eval (fun c=>replay_root_measurable C l c))

abbrev CommonWorld (C : Config D) := Geometry×(PhysicalUpdateField C×LeafField C)

def renderCommon (C : Config D) (w : CommonWorld C) : ℤ→Option Bool :=
  renderSparse C (w.1,(replayRootField C w.2.1,w.2.2))

theorem render_common_measurable (C : Config D) : Measurable (renderCommon C) := by
  have f := replay_root_field_measurable C
  exact (renderSparse_measurable C).comp
    (measurable_fst.prodMk ((f.comp (measurable_fst.comp measurable_snd)).prodMk
      (measurable_snd.comp measurable_snd)))

private theorem finite_replay_paint (C : Config D) {I : Type*} (u : Geometry) (x l r : I→ℤ)
    (br : ∀ i,rootAt C u (x i)=some (l i,r i)) (a : ℤ) (M : ℕ)
    (cover : ∀ i : Fin M,∀ z∈sleeve C.width (a+(i.val:ℤ)),∃ j,rootAt C u z=some (l j,r j))
    (w : PhysicalUpdateField C) (v : LeafField C) :
    conditionalPaint C u l r a M (commonForestRegisters C u x l r br w,v)=
      view a M (renderCommon C (u,(w,v))) := by
  let A := commonForestRegisters C u x l r br w
  let f (k : ℤ) :=
    if h : ∃ j,rootAt C u k=some (l j,r j) then
      readRegister C (shapeOf C.rates u (l h.choose) (r h.choose)) (offset k (l h.choose)) (A h.choose)
    else false
  change view a M (paintZ C.width (bottomMark C u) (fun k=>f k || (v k).1)
      (fun k i=>valueAt (if f k then (v k).2.1 else (v k).2.2) i))=
    view a M (renderSparse C (u,(replayRootField C w,v)))
  funext i
  unfold view renderSparse paintZ
  change (match latest C.width (bottomMark C u) (a+(i.val:ℤ)) with
    | none=>_ | some k=>_) = (match latest C.width (bottomMark C u) (a+(i.val:ℤ)) with
    | none=>_ | some k=>_)
  cases e : latest C.width (bottomMark C u) (a+(i.val:ℤ)) with
  | none=>rfl
  | some k=>
    have hc := cover i k (latest_spec e).1
    have ef : f k=anchoredFlag C u (replayRootField C w) k := by
      unfold f anchoredFlag
      rw [dite_eq_left hc]
      conv_rhs => rw [hc.choose_spec]
      change readRegister C _ _ (A hc.choose)=
        readRegister C _ _ (replayRoot C (l hc.choose) (shapeOf C.rates u (l hc.choose) (r hc.choose)) w)
      rw [replay_root_is_native_read C u x l r br w hc.choose]
    simp only [codeAt,payloadAt,ef]

/-- Actual conditional finite-window law with the varying-geometry
implementation, on the genuine native almost-sure root covers. -/
theorem ae_common_window_exact (C : Config D) (Q₁ Q₀ : Measure (Grain C.width))
    [IsProbabilityMeasure Q₁] [IsProbabilityMeasure Q₀] (a : ℤ) (M : ℕ) :
    let F := leafFieldLaw C Q₁ Q₀
    ∀ᵐ u ∂uniformLine,
      ((physicalUpdateLaw C).prod F).map (fun p=>view a M (renderCommon C (u,p)))=
        (innovationLaw C Q₁ Q₀).map (fun p=>view a M (renderSparse C (u,p))) := by
  dsimp only
  filter_upwards [native_finite_window_has_root_cover C a M] with u hu
  obtain ⟨n,l,r,br,distinct,cover⟩:=hu
  have h := common_finite_marked_window_exact C u l r l br distinct Q₁ Q₀ a M cover
  have e : (fun p : PhysicalUpdateField C×LeafField C=>
      conditionalPaint C u l r a M (commonForestRegisters C u l l r br p.1,p.2))=
    (fun p : PhysicalUpdateField C×LeafField C=>view a M (renderCommon C (u,p))) :=
    funext (fun p=>finite_replay_paint C u l l r br a M cover p.1 p.2)
  rw [e] at h
  exact h

end
end C186BJ
