module
public import C186DenseCost.DenseChoice
public import C186AV.Observed

@[expose] public section

/-! Charged dense tiles survive on the original mixed stationary material.
The conditional lower bound uses actual completed min--max guards. -/
noncomputable section
namespace C186DenseCost
open Classical Finset Set MeasureTheory C186AR C186AT C186AS C186AU C186AZ C186BD C186BB C186AV C186AO
open scoped ENNReal C186AR C186AS
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000

def denseMixedMaterial {b₀ ξ : ℝ} (b0 : 0<b₀) (b1 : b₀<1) (ξ1 : 1≤ξ)
    {bstar : ℝ} (bs : bstar∈Icc (0:ℝ) 1) : Measure BinaryLine :=
  nativeMaterial b0 b1 (zero_le_one.trans ξ1) bs (zero_le_one.trans ξ1) originalDensePayload

instance denseMixedMaterial_prob {b₀ ξ : ℝ} (b0 : 0<b₀) (b1 : b₀<1) (ξ1 : 1≤ξ)
    {bstar : ℝ} (bs : bstar∈Icc (0:ℝ) 1) : IsProbabilityMeasure (denseMixedMaterial b0 b1 ξ1 bs) :=
  native_material_probability b0 b1 (zero_le_one.trans ξ1) bs (zero_le_one.trans ξ1) _

-- The j<2 convention for the original source is irrelevant: selected
-- scale J≥2 and every potentially later intersecting scale are ≥2.
private theorem late_bound {b₀ ξ : ℝ} (b0 : 0<b₀) (b1 : b₀<1) (ξ1 : 1≤ξ)
    {bstar : ℝ} (bs : bstar∈Icc (0:ℝ) 1) {J : ℕ} (j2 : 2≤J) (a : ℤ) :
    let ξ0 := zero_le_one.trans ξ1
    let C := nativeConfigs b0 b1 ξ0
    let hS := native_configs_width b0 b1 ξ0
    let bit := fun j=>nativeBinaryRead (nativeDegree j) (native_degree_pos j)
    let D := denseSchedule bs ξ0 originalDensePayload
    let S := originalSparseFamily C nativeDegree native_degree_pos hS bit
    ((stackLaw D).prod (sparseGridLaw S))
      (nativeTileLate (fun j=>positiveDepths (originalDepth j)) J (partialWidth J) a)≤
        ENNReal.ofReal (completePrefixCost b₀ bstar J) := by
  dsimp only
  let ξ0 := zero_le_one.trans ξ1
  let C := nativeConfigs b0 b1 ξ0
  let hS := native_configs_width b0 b1 ξ0
  let bit := fun j=>nativeBinaryRead (nativeDegree j) (native_degree_pos j)
  let q := fun j=>positiveDepths (originalDepth j)
  let q' := fun j=>if 2≤j then q j else ∅
  let c := 2*Real.log ((J:ℝ)+1)
  have cj : 1≤(J:ℝ)+1 := by linarith only [Nat.cast_nonneg (α:=ℝ) J]
  have c0 : 0≤c := mul_nonneg (by norm_num) (Real.log_nonneg cj)
  have widths (j R) (h : R∈q' j) : (C j R).width=sparseWidth j := by
    have j2 : 2≤j := by by_contra h2; simp [q',h2] at h
    exact (native_configs_scales b0 b1 ξ0 j2 R).1
  have caps (j R) (h : R∈q' j) : ((C j R).delta:ℝ)≤
      sparseBudget b₀ j R*(1+(sparseWidth j:ℝ))^(-(C j R).eta) := by
    have j2 : 2≤j := by by_contra h2; simp [q',h2] at h
    rw [←native_packet_budget_eq]
    exact (native_configs_scales b0 b1 ξ0 j2 R).2
  have Sfit : (partialWidth J:ℝ)≤c*(J:ℝ) := by
    calc (partialWidth J:ℝ) = (sparseWidth J:ℝ) := by rfl
         _≤_ := (literal_sparse_width_log_upper j2).trans_eq (by dsimp [c];ring)
  have M := native_mixed_late_tile_budget C nativeDegree native_degree_pos hS bit q'
    b0.le bs ξ0 c0 originalDensePayload j2 Sfit widths caps a
  have late : nativeTileLate q' J (partialWidth J) a=nativeTileLate q J (partialWidth J) a := by
    unfold nativeTileLate
    have eq (k : ℕ) : q' (J+k)=q (J+k) := ite_eq_left (by omega)
    simp_rw [eq]
  rw [late] at M
  exact M

/-- The lower probability of the actual observed rank event, on the same
fixed dense Q* and all original sparse layers. No scale update changes Q*. -/
theorem dense_physical_finite_lower {b₀ ξ : ℝ} (b0 : 0<b₀) (b1 : b₀<1) (ξ1 : 1≤ξ)
    {bstar : ℝ} (bs : bstar∈Icc (0:ℝ) 1) (a : ℤ)
    {J N B r m : ℕ} (fit : FitsDense J) (N0 : 0<N) (cover : 2*N≤denseWidth J)
    (startSmall : (((denseWidth J)+N:ℕ):ℝ)*(denseTheta bs (zero_le_one.trans ξ1) J:ℝ)≤1/2)
    (tiles : 4≤N/partialWidth J-1)
    (late : completePrefixCost b₀ bstar J≤1/2)
    (B0 : 0<B) (capacity : r*m≤(((N/partialWidth J-1)/4)/2)*(partialWidth J/B))
    {γ u v t s : ℝ} (γ0 : 0≤γ) (γ1 : γ≤1)
    (energy : 2*Real.exp (-s)^2≤Real.exp (-t)^2) :
    let θ := denseTheta bs (zero_le_one.trans ξ1) J
    let P := denseMixedMaterial b0 b1 ξ1 bs
    fittedTileMass (denseWidth J) (partialWidth J) N θ*
      (1-2*completePrefixCost b₀ bstar J)*
      (1-Real.exp (-(trialProb γ u v s B)*(m:ℝ)))^r≤
      (actualObservedWindow (P.map (view a N)) γ).real
        {x | r≤countLow u v (Real.exp (-t)) x} := by
  dsimp only
  let ξ0 := zero_le_one.trans ξ1
  let θ := denseTheta bs ξ0 J
  let n := ((N/partialWidth J-1)/4)/2
  let q := fun j=>positiveDepths (originalDepth j)
  let e := completePrefixCost b₀ bstar J
  let Q := originalDensePayload
  let D := denseSchedule bs ξ0 Q
  let S := originalSparseFamily (nativeConfigs b0 b1 ξ0) nativeDegree native_degree_pos
    (native_configs_width b0 b1 ξ0) (fun j=>nativeBinaryRead (nativeDegree j) (native_degree_pos j))
  let P := denseMixedMaterial b0 b1 ξ1 bs
  let P₀ := (D J).law.prod ((stackLaw D).prod (sparseGridLaw S))
  let F := protectedTiles (N:=N) a (partialWidth J) n (nativeTileLate q J (partialWidth J))
  have e0 : 0≤e := by
    unfold e completePrefixCost
    have hb := bs.1
    have hl : 0≤Real.log ((J:ℝ)+1) := Real.log_nonneg (by linarith only [Nat.cast_nonneg (α:=ℝ) J])
    positivity
  have lower := (originalDensePayload_spec J).lower fit N a θ N0 cover startSmall tiles
  have rel := retain_from_window (N:=N) (S:=partialWidth J) a (show 0<(N/partialWidth J-1)/4 by omega)
    (D J).law ((stackLaw D).prod (sparseGridLaw S)) (nativeTileLate q J (partialWidth J))
    (nativeTileLate_measurable q J (partialWidth J)) e e0 late (late_bound b0 b1 ξ1 bs fit.1)
  have fMass : fittedTileMass (denseWidth J) (partialWidth J) N θ*(1-2*e)≤P₀.real F :=
    (mul_le_mul_of_nonneg_right lower (by linarith)).trans rel
  let f := nativeTargetLine originalDepth J
  have mf : Measurable f := nativeTargetLine_measurable _ _
  have mpush : P₀.map f=P := by
    change ((D J).law.prod ((stackLaw D).prod (sparseGridLaw S))).map
      (nativeTargetLine originalDepth J)=_
    rw [split_target_stationary_push,Function.update_eq_self]
    rfl
  let g := view a N (Y:=Bool)
  have mg : Measurable g := view_measurable a N
  have Pmap : IsProbabilityMeasure (P.map g) :=
    (Measure.isProbabilityMeasure_map_iff mg.aemeasurable).mpr inferInstance
  let E : Set (Fin N→Bool) := {x | r≤countLow u v (Real.exp (-t)) x}
  let d := observedTail (N:=N) γ u v t r
  let v₀ := (1-Real.exp (-(trialProb γ u v s B)*(m:ℝ)))^r
  have mF : MeasurableSet F := protectedTiles_measurable _ _ _ _ (nativeTileLate_measurable q J _)
  have md : Measurable d := measurable_of_finite _
  have seen : (actualObservedWindow (P.map g) γ).real E=∫ w,d (g (f w)) ∂P₀ := by
    rw [actual_observed_event _ γ0 γ1,←mpush,Measure.map_map mg mf]
    exact integral_map (mg.comp mf).aemeasurable md.aestronglyMeasurable
  have I : Integrable (fun w=>d (g (f w))) P₀ := by
    apply Integrable.of_bound (C:=1) (md.comp (mg.comp mf)).aestronglyMeasurable
    apply ae_of_all
    intro w
    have h := observedTail_unit γ0 γ1 u v t r (g (f w))
    change ‖d (g (f w))‖≤1
    exact (Real.norm_of_nonneg h.1).trans_le h.2
  have v0 : 0≤v₀ := by
    have p := trial_probability_unit (a:=u) (b:=v) (s:=s) (B:=B) γ0 γ1
    unfold v₀
    apply pow_nonneg
    exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr p.1) (Nat.cast_nonneg m)))
  have I₀ : P₀.real F*v₀≤∫ w,d (g (f w)) ∂P₀ := by
    rw [←show (∫ w,F.indicator (fun _=>v₀) w ∂P₀)=P₀.real F*v₀ by rw [integral_indicator_const _ mF,smul_eq_mul]]
    apply integral_mono_ae ((integrable_const _).indicator mF) I
    apply ae_of_all
    intro w
    by_cases hw : w∈F
    · rw [Set.indicator_of_mem hw]
      exact observed_tail_after_native_tile (N:=N) (S:=partialWidth J) (n:=n) (J:=J)
        (B:=B) (r:=r) (m:=m) a originalDepth B0 capacity γ0 γ1 energy w hw
    · rw [Set.indicator_of_notMem hw]
      exact (observedTail_unit γ0 γ1 u v t r (g (f w))).1
  exact ((mul_le_mul_of_nonneg_right fMass v0).trans I₀).trans_eq seen.symm

end C186DenseCost
