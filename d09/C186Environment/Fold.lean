module
public import C186Environment.CutEvent

@[expose] public section

/-! On the long-mask section the frozen masks break stationarity. The
existing native chronological renderer still applies unchanged; only
its use of independent mark measures, not a stationarity premise, is
needed to pass Walsh tests through it. -/
noncomputable section
namespace C186Environment
open Set Finset MeasureTheory ProbabilityTheory Filter C186AR C186AT C186AV
open scoped Classical ENNReal Topology C186AR
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000

def finiteSectionWorld (layers : ℕ→Measure MarkedLine) : Measure StackWorld :=
  (iid ℤ fairCoin).prod (Measure.infinitePi layers)

instance section_world_prob (layers : ℕ→Measure MarkedLine)
    [∀ j,IsProbabilityMeasure (layers j)] : IsProbabilityMeasure (finiteSectionWorld layers) := by
  unfold finiteSectionWorld
  infer_instance

theorem frozen_stage_walsh (layers : ℕ→Measure MarkedLine)
    [∀ j,IsProbabilityMeasure (layers j)] (fair : ∀ j,MarkWalsh8 (layers j)) (n : ℕ) :
    FairWalsh8 ((finiteSectionWorld layers).map (stagePaint n)) := by
  induction n with
  | zero =>
    change FairWalsh8 ((finiteSectionWorld layers).map Prod.fst)
    unfold finiteSectionWorld
    rw [Measure.map_fst_prod,measure_univ,one_smul]
    exact fairK_walsh _ native_background_fair
  | succ n ih =>
    let U := iid ℤ fairCoin
    let L := Measure.infinitePi layers
    let A := layers n
    let upd : MarkedLine×(ℕ→MarkedLine)→(ℕ→MarkedLine) :=
      fun x=>Function.update x.2 n x.1
    let reset : StackWorld×MarkedLine→StackWorld :=
      fun x=>(x.1.1,Function.update x.1.2 n x.2)
    have mu : Measurable upd := measurable_update'.comp (measurable_snd.prodMk measurable_fst)
    have P : MeasurePreserving upd (A.prod L) L := by
      have i := independent_update_pi layers n A
      change (A.prod L).map upd=Measure.infinitePi (Function.update layers n A) at i
      have F : Function.update layers n A=layers := by funext j; by_cases h : j=n <;> simp [h,A]
      exact ⟨mu,i.trans (congrArg _ F)⟩
    have R : MeasurePreserving reset ((finiteSectionWorld layers).prod A) (finiteSectionWorld layers) :=
      ((MeasurePreserving.id U).prod P).comp (assoc_swap_inner U L A)
    have j : stagePaint (n+1) ∘ reset=overlay ∘ Prod.map (stagePaint n) id := by
      funext w x
      have same : stagePaint n (reset w)=stagePaint n w.1 := by
        refine stagePaint_eq_of_same_past (n:=n) (reset w) w.1 rfl ?_
        intro j hj
        exact Function.update_of_ne (Nat.ne_of_lt hj) _ _
      change (Function.update w.1.2 n w.2 n x).getD (stagePaint n (reset w) x) =
        (w.2 x).getD (stagePaint n w.1 x)
      rw [Function.update_self,same]
    have mf := stagePaint_field_measurable n
    have prob : IsProbabilityMeasure ((finiteSectionWorld layers).map (stagePaint n)) :=
      (Measure.isProbabilityMeasure_map_iff mf.aemeasurable).2 inferInstance
    rw [←R.map_eq,Measure.map_map (stagePaint_field_measurable _) R.measurable,j,
      ←Measure.map_map overlay_measurable (mf.prodMap measurable_id),
      ←Measure.map_prod_map _ _ mf measurable_id,Measure.map_id]
    exact independent_overlay_walsh _ _ ih (fair n)

/-- A fixed raw long-mask section is allowed to be nonstationary. Apply
the literal same overwrite order, with native finite-site settling. -/
theorem native_section_stabilized_walsh (layers : ℕ→Measure MarkedLine)
    [∀ j,IsProbabilityMeasure (layers j)] (fair : ∀ j,MarkWalsh8 (layers j))
    (stable : ∀ᵐ w ∂finiteSectionWorld layers,∀ x : ℤ,∃ n : ℕ,∀ j≥n,w.2 j x=none) :
    C186AJ.FairK ((finiteSectionWorld layers).map settled) 8 := by
  have prob : IsProbabilityMeasure ((finiteSectionWorld layers).map settled) :=
    (Measure.isProbabilityMeasure_map_iff settled_measurable.aemeasurable).2 inferInstance
  apply walsh_fairK
  intro s non small
  rw [integral_map settled_measurable.aemeasurable (ws_measurable s).aestronglyMeasurable]
  have zero (n : ℕ) : (∫ w,ws s (stagePaint n w) ∂finiteSectionWorld layers)=0 := by
    rw [←integral_map (stagePaint_field_measurable n).aemeasurable (ws_measurable s).aestronglyMeasurable]
    exact frozen_stage_walsh layers fair n s non small
  have H : Tendsto (fun n=>∫ w,ws s (stagePaint n w) ∂finiteSectionWorld layers) atTop
      (𝓝 (∫ w,ws s (settled w) ∂finiteSectionWorld layers)) := by
    apply tendsto_integral_of_dominated_convergence (fun _=>1)
    · exact fun n=>((ws_measurable s).comp (stagePaint_field_measurable n)).aestronglyMeasurable
    · exact integrable_const _
    · intro n
      exact ae_of_all _ (fun w=>by rw [Real.norm_eq_abs,ws_abs])
    · filter_upwards [stable] with w W
      have P (x : ℤ) : ∀ᶠ n : ℕ in atTop,stagePaint n w x=settled w x := by
        obtain ⟨n,h⟩:=W x
        exact eventually_atTop.mpr ⟨n,fun j jn=>
          (prefix_stable_after w x n h j jn).trans (settled_eq_prefix w x n h).symm⟩
      have T : ∀ᶠ n : ℕ in atTop,ws s (stagePaint n w)=ws s (settled w) :=
        ((s.eventually_all).2 (fun i _=>P i)).mono
          (fun n hn=>Finset.prod_congr rfl (fun i hi=>by rw [hn i hi]))
      exact tendsto_const_nhds.congr' (T.mono fun _ h=>h.symm)
  simp_rw [zero] at H
  exact tendsto_nhds_unique H tendsto_const_nhds

end C186Environment
