module
public import C186Environment.Group

@[expose] public section

/-! On the *literal* rare long-contact event the auxiliary output is
exactly eight-wise fair, without conditioning any short masks. -/
noncomputable section
namespace C186Environment
open Set Finset MeasureTheory ProbabilityTheory Filter C186AR C186AS C186AT C186AV C186BB C186BD C186Mixed C186DenseCost
open scoped Classical ENNReal Topology C186AR C186AS
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

private theorem merge_support (u v : MarkedLine) (x : ℤ) :
    (mergeMark (u,v) x).isSome = ((v x).isSome || (u x).isSome) := by
  unfold mergeMark mergeMarkAt
  change ((v x).or (u x)).isSome = ((v x).isSome || (u x).isSome)
  cases v x <;> cases u x <;> rfl

private theorem grouped_support {n : ℕ} {d : MarkedLine} {s t : ℕ→MarkedLine} {x : ℤ}
    (H : ∀ j,(s j x).isSome=(t j x).isSome) :
    (scaleMerge n (d,s) x).isSome=(scaleMerge n (d,t) x).isSome := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [scaleMerge,merge_support,H,ih]

section Literal
variable {b₀ bstar ξ : ℝ} (b0 : 0<b₀) (b1 : b₀<1)
  (bs : bstar∈Icc (0:ℝ) 1) (hξ : 0≤ξ)

private theorem mixed_risk_finite :
    (∑' j,(mixedSchedule originalDepth (denseSchedule bs hξ originalDensePayload)
      (literalSparse b0 b1 ξ) j).risk 1)≠∞ := by
  apply mixed_literal_summable
  · exact dense_native_risks_summable bs hξ _
  · exact sparse_native_risks_summable (nativeConfigs b0 b1 (mixEta_nonneg ξ)) nativeDegree
      native_degree_pos (native_configs_width b0 b1 (mixEta_nonneg ξ))
      (fun j=>nativeBinaryRead (nativeDegree j) (native_degree_pos j))
      originalDepth b₀ b0.le 2 le_rfl
      (fun j R j2 _=>(native_configs_scales b0 b1 (mixEta_nonneg ξ) j2 R).1)
      (fun j R j2 _=>by
        rw [←native_packet_budget_eq]
        exact (native_configs_scales b0 b1 (mixEta_nonneg ξ) j2 R).2)

private theorem original_masks_stop_ae (D : ℕ) :
    ∀ᵐ w ∂cutWorldLaw b0 b1 bs hξ,∀ x : ℤ,∃ n : ℕ,∀ j≥n,
      (splitGroup originalDepth (cutCharts b0 b1 ξ D false w)).2 j x=none := by
  let L := mixedSchedule originalDepth (denseSchedule bs hξ originalDensePayload) (literalSparse b0 b1 ξ)
  have H : ∀ᵐ w ∂stackLaw L,∀ x : ℤ,∃ n : ℕ,∀ j≥n,w.2 j x=none := by
    rw [ae_all_iff]
    intro x
    have B : (∑' j,stackLaw L (layerHit j x 1))≠∞ := by
      apply ne_top_of_le_ne_top (mixed_risk_finite b0 b1 bs hξ)
      exact tsum_le_tsum (fun j=>by rw [layerHit_exact];exact (L j).touch x 1)
    filter_upwards [ae_eventually_notMem B] with w E
    obtain ⟨n,hn⟩:=eventually_atTop.mp E
    exact ⟨n,fun j jn=>by
      by_contra ne
      exact hn j jn ⟨0,by simpa using ne⟩⟩
  exact (native_cut_old_grouped_law b0 b1 bs hξ D).quasiMeasurePreserving.ae H

private theorem auxiliary_masks_stop_ae (D : ℕ) :
    ∀ᵐ w ∂cutWorldLaw b0 b1 bs hξ,∀ x : ℤ,∃ n : ℕ,∀ j≥n,
      (splitGroup originalDepth (cutCharts b0 b1 ξ D true w)).2 j x=none := by
  filter_upwards [original_masks_stop_ae b0 b1 bs hξ D] with w W
  intro x
  obtain ⟨n,H⟩ := W x
  refine ⟨n,fun j jn=>?_⟩
  have eq :
      ((splitGroup originalDepth (cutCharts b0 b1 ξ D true w)).2 j x).isSome =
      ((splitGroup originalDepth (cutCharts b0 b1 ξ D false w)).2 j x).isSome := by
    apply grouped_support
    intro R
    exact mark_cut_sparse_same_mask (sparseC b0 b1 ξ (j,R)) D (w.2.2 (j,R)) x
  rw [H j jn] at eq
  cases k : (splitGroup originalDepth (cutCharts b0 b1 ξ D true w)).2 j x with
  | none => rfl
  | some b => simp [k] at eq

theorem native_actual_rare_sections_fair (D : ℕ) :
    ∀ᵐ m ∂maskGridLaw b0 b1 bs hξ,
      C186AJ.FairK ((fullFillSampleLaw b0 b1 bs hξ).map
        (settled ∘ remixedStack b0 b1 D m)) 8 := by
  have p : IsProbabilityMeasure (fullFillSampleLaw b0 b1 bs hξ) := by
    unfold fullFillSampleLaw
    infer_instance
  have E := (native_long_remix_original_law b0 b1 bs hξ D).quasiMeasurePreserving.ae
    (auxiliary_masks_stop_ae b0 b1 bs hξ D)
  have F := Measure.ae_ae_of_ae_prod E
  filter_upwards [F] with m H
  let k := native_fixed_outer_chronology_law b0 b1 bs hξ D m
  rw [←Measure.map_map settled_measurable k.measurable,k.map_eq]
  apply native_section_stabilized_walsh _ (native_fixed_outer_layer_walsh b0 b1 bs hξ D m)
  rw [←k.map_eq]
  apply (ae_map_iff k.measurable.aemeasurable ?_).2
  · exact H
  · rw [show {w : StackWorld | ∀ x : ℤ,∃ n : ℕ,∀ j≥n,w.2 j x=none} =
      ⋂ x : ℤ,⋃ n : ℕ,⋂ j : ℕ,⋂ _ : n≤j,{w : StackWorld | w.2 j x=none} by ext w; simp]
    exact MeasurableSet.iInter fun x=>MeasurableSet.iUnion fun _=>
      MeasurableSet.iInter fun j=>MeasurableSet.iInter fun _=>by
        have f : Measurable (fun w : StackWorld=>w.2 j x) :=
          (measurable_pi_apply x).comp ((measurable_pi_apply j).comp measurable_snd)
        exact f (measurableSet_singleton none)

/-- Literal rare long contact and every ≤8-site auxiliary cylinder
factor in the original cut world. No assertion of independence between
the original unneutralized words and their word-dependent gate. -/
theorem native_long_contact_joint_cylinder (D : ℕ) (a : ℤ) (M : ℕ)
    (s : Finset ℤ) (v : BinaryLine) (small : s.card≤8) :
    let E := Attached.longContact (ξ:=ξ) b0 b1 D a M
    let T := Set.pi (s:Set ℤ) (fun i=>{v i})
    let μ := cutWorldLaw b0 b1 bs hξ
    μ (E∩(materialCut b0 b1 ξ D true) ⁻¹' T)=μ E*(1/2:ℝ≥0∞)^s.card := by
  let E := Attached.longContact (ξ:=ξ) b0 b1 D a M
  let T := Set.pi (s:Set ℤ) (fun i=>{v i})
  let μ := cutWorldLaw b0 b1 bs hξ
  let U := maskGridLaw b0 b1 bs hξ
  let V := fullFillSampleLaw b0 b1 bs hξ
  let G := nativeLongMaskEvent (b0:=b0) (b1:=b1) (ξ:=ξ) D a M
  have hV : IsProbabilityMeasure V := by unfold V fullFillSampleLaw; infer_instance
  have mG : MeasurableSet G := native_long_mask_event_measurable b0 b1 bs hξ D a M
  have mE : MeasurableSet E := raw_long_contact_measurable b0 b1 D a M
  have mT : MeasurableSet T := MeasurableSet.pi s.countable_toSet
    (fun _ _=>measurableSet_singleton _)
  have Q := native_long_remix_original_law b0 b1 bs hξ D
  have em : (longRemix b0 b1 (ξ:=ξ) D) ⁻¹' E=G×ˢ (Set.univ : Set (FullFillSample b0 b1 ξ)) := by
    ext w
    apply (native_long_remix_event b0 b1 D a M w).trans
    change w.1∈G ↔ (w.1∈G ∧ w.2∈Set.univ)
    simp
  have EqQ : (U.prod V).map (longRemix b0 b1 D)=μ := Q.map_eq
  have eqE : μ E=U G := by
    rw [←EqQ,Measure.map_apply Q.measurable mE,em,Measure.prod_prod,measure_univ,mul_one]
  let F := E∩(materialCut b0 b1 ξ D true) ⁻¹' T
  have mF : MeasurableSet F := mE.inter ((material_cut_measurable b0 b1 _ _ _) mT)
  change μ F=μ E*(1/2:ℝ≥0∞)^s.card
  rw [eqE,←EqQ,Measure.map_apply Q.measurable mF,
    Measure.prod_apply (Q.measurable mF),mul_comm (U G),←lintegral_indicator_const mG]
  apply lintegral_congr_ae
  filter_upwards [native_actual_rare_sections_fair b0 b1 bs hξ D] with m fair
  by_cases H : m∈G
  · rw [Set.indicator_of_mem H]
    have eq : Prod.mk m ⁻¹' (longRemix b0 b1 D ⁻¹' F) =
        (settled ∘ remixedStack b0 b1 D m) ⁻¹' T := by
      ext w
      have E0 := (native_long_remix_event b0 b1 D a M (m,w)).2 H
      change (longRemix b0 b1 D (m,w)∈E ∧
        settled (remixedStack b0 b1 D m w)∈T) ↔ settled (remixedStack b0 b1 D m w)∈T
      exact and_iff_right E0
    rw [eq,←Measure.map_apply
      (settled_measurable.comp (native_fixed_outer_chronology_law b0 b1 bs hξ D m).measurable) mT]
    exact fair s v small
  · rw [Set.indicator_of_notMem H]
    have eq : Prod.mk m ⁻¹' (longRemix b0 b1 D ⁻¹' F)=∅ := by
      ext w
      change (longRemix b0 b1 D (m,w)∈E ∧
        materialCut b0 b1 ξ D true (longRemix b0 b1 D (m,w))∈T) ↔ False
      exact ⟨fun hw=>H ((native_long_remix_event b0 b1 D a M (m,w)).1 hw.1),False.elim⟩
    rw [eq,measure_empty]

end Literal
end C186Environment
