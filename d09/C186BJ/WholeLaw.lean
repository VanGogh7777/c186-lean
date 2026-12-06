module
public import C186BJ.Render

@[expose] public section


/-! The native whole marked-line law, not just its separate fixed
geometry windows. Equality also retains the original geometry, so
geometry tests may subsequently be used without a new coupling. -/
namespace C186BJ
open Set MeasureTheory ProbabilityTheory C186AR C186AS C186BH
open scoped Classical ENNReal C186AR C186AS C186BF C186BG C186BH
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

private theorem ext_marked_windows {P Q : Measure (ℤ→Option Bool)}
    [IsFiniteMeasure P] (h : ∀ (a : ℤ) (M : ℕ),P.map (view a M)=Q.map (view a M)) : P=Q := by
  apply Measure.ext_of_generateFrom_of_cover_subset (T:={Set.univ})
    generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders
    (by simpa using (univ_mem_measurableCylinders (fun _ : ℤ=>Option Bool)))
    (Set.countable_singleton _) (by simp) (by intro s _;exact measure_ne_top P s)
  intro E hE
  obtain ⟨s,U,hU,rfl⟩ := (mem_measurableCylinders E).mp hE
  let K := s.sup Int.natAbs
  let a : ℤ := -(K:ℤ)
  let M : ℕ := 2*K+1
  have bounds (z : s) : -(K:ℤ)≤(z.val:ℤ) ∧ (z.val:ℤ)≤(K:ℤ) := by
    have H : z.val.natAbs≤K := Finset.le_sup (f:=Int.natAbs) z.property
    have J : (z.val.natAbs:ℤ)≤(K:ℤ) := by exact_mod_cast H
    omega
  let within (z : s) : Fin M :=
    ⟨(z.val-a).toNat,by have B:=bounds z;dsimp [a,M];omega⟩
  let restrict (w : Fin M→Option Bool) (z : s) := w (within z)
  have mr : Measurable restrict := Measurable.of_eval (fun _=>measurable_pi_apply _)
  have ef : restrict ∘ view a M=s.restrict := by
    funext w z
    change w (a+((within z).val:ℤ))=w z.val
    have B := (bounds z).1
    have J : 0≤z.val-a := by dsimp [a];omega
    rw [show a+((within z).val:ℤ)=z.val by
      change a+((z.val-a).toNat:ℤ)=z.val
      rw [Int.toNat_of_nonneg J];omega]
  have q := congrArg (fun μ : Measure (Fin M→Option Bool)=>μ.map restrict U) (h a M)
  have ms : Measurable (s.restrict : (ℤ→Option Bool)→((z : s)→Option Bool)) :=
    Measurable.of_eval (fun z=>measurable_pi_apply z.val)
  rw [Measure.map_map mr (view_measurable a M),Measure.map_map mr (view_measurable a M),ef,
    Measure.map_apply ms hU,Measure.map_apply ms hU] at q
  exact q

/-- For almost every original geometry the same entire conditional
marked-line law results, not merely one tested finite projection. -/
theorem ae_common_line_exact (C : Config D) (Q₁ Q₀ : Measure (Grain C.width))
    [IsProbabilityMeasure Q₁] [IsProbabilityMeasure Q₀] :
    let F := leafFieldLaw C Q₁ Q₀
    ∀ᵐ u ∂uniformLine,
      ((physicalUpdateLaw C).prod F).map (fun p=>renderCommon C (u,p))=
        (innovationLaw C Q₁ Q₀).map (fun p=>renderSparse C (u,p)) := by
  dsimp only
  have h : ∀ᵐ u ∂uniformLine, ∀ k : ℤ×ℕ,
    ((physicalUpdateLaw C).prod (leafFieldLaw C Q₁ Q₀)).map
      (fun p=>view k.1 k.2 (renderCommon C (u,p)))=
    (innovationLaw C Q₁ Q₀).map (fun p=>view k.1 k.2 (renderSparse C (u,p))) := by
    rw [ae_all_iff]
    intro k
    exact ae_common_window_exact C Q₁ Q₀ k.1 k.2
  filter_upwards [h] with u hu
  have mf : Measurable (fun p : PhysicalUpdateField C×LeafField C=>renderCommon C (u,p)) :=
    (render_common_measurable C).comp measurable_prodMk_left
  have mg : Measurable (fun p : Innovations C=>renderSparse C (u,p)) :=
    (renderSparse_measurable C).comp measurable_prodMk_left
  apply ext_marked_windows
  intro a M
  rw [Measure.map_map (view_measurable a M) mf,Measure.map_map (view_measurable a M) mg]
  exact hu (a,M)

def commonWorldLaw (C : Config D) (Q₁ Q₀ : Measure (Grain C.width))
    [IsProbabilityMeasure Q₁] [IsProbabilityMeasure Q₀] : Measure (CommonWorld C) :=
  uniformLine.prod ((physicalUpdateLaw C).prod (leafFieldLaw C Q₁ Q₀))

/-- One fully measurable common implementation yields exactly the
native joint distribution of original geometry and full marked
line under their real independent input laws. -/
theorem common_geometry_marked_line_exact (C : Config D) (Q₁ Q₀ : Measure (Grain C.width))
    [IsProbabilityMeasure Q₁] [IsProbabilityMeasure Q₀] :
    (commonWorldLaw C Q₁ Q₀).map (fun w=>(w.1,renderCommon C w))=
      (sparseWorldLaw C Q₁ Q₀).map (fun w=>(w.1,renderSparse C w)) := by
  let P := (physicalUpdateLaw C).prod (leafFieldLaw C Q₁ Q₀)
  let Q := innovationLaw C Q₁ Q₀
  let f (w : CommonWorld C) := (w.1,renderCommon C w)
  let g (w : SparseWorld C) := (w.1,renderSparse C w)
  have mf : Measurable f := measurable_fst.prodMk (render_common_measurable C)
  have mg : Measurable g := measurable_fst.prodMk (renderSparse_measurable C)
  apply Measure.ext
  intro E hE
  change ((uniformLine.prod P).map f) E=((uniformLine.prod Q).map g) E
  rw [Measure.map_apply mf hE,Measure.map_apply mg hE,
    Measure.prod_apply (mf hE),Measure.prod_apply (mg hE)]
  apply lintegral_congr_ae
  filter_upwards [ae_common_line_exact C Q₁ Q₀] with u H
  let R := Prod.mk u ⁻¹' E
  have hR : MeasurableSet R := measurable_prodMk_left hE
  have mp : Measurable (fun p : PhysicalUpdateField C×LeafField C=>renderCommon C (u,p)) :=
    (render_common_measurable C).comp measurable_prodMk_left
  have mq : Measurable (fun p : Innovations C=>renderSparse C (u,p)) :=
    (renderSparse_measurable C).comp measurable_prodMk_left
  have e := congrArg (fun μ : Measure (ℤ→Option Bool)=>μ R) H
  rw [Measure.map_apply mp hR,Measure.map_apply mq hR] at e
  exact e

/-- The entire common marked line has the exact original sparse law. -/
theorem common_marked_line_exact (C : Config D) (Q₁ Q₀ : Measure (Grain C.width))
    [IsProbabilityMeasure Q₁] [IsProbabilityMeasure Q₀] :
    (commonWorldLaw C Q₁ Q₀).map (renderCommon C)=sparseLaw C Q₁ Q₀ := by
  have h := congrArg (fun μ : Measure (Geometry×(ℤ→Option Bool))=>μ.map Prod.snd)
    (common_geometry_marked_line_exact C Q₁ Q₀)
  rw [Measure.map_map measurable_snd (measurable_fst.prodMk (render_common_measurable C)),
    Measure.map_map measurable_snd (measurable_fst.prodMk (renderSparse_measurable C))] at h
  exact h

end
end C186BJ
