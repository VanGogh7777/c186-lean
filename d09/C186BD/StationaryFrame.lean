module
public import C186BD.Calibration

@[expose] public section


/-! One physical sparse configuration family on the entire original
depth grid. Finite early scales use a harmless positive field degree;
at large scales these are precisely the native dyadic input parameters. -/
namespace C186BD
open Set Filter MeasureTheory Asymptotics C186AR C186AS C186AT C186AV C186AW C186AX C186AY C186AZ C186BA C186BB C186BC
open scoped Classical ENNReal Topology BigOperators C186AR C186AS
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

def sourceIndex (j : ℕ) : ℕ := max 2 j

def nativeDegree (j : ℕ) : ℕ :=
  ⌈Real.logb 2 ((sourceIndex j:ℝ)*Real.log ((sourceIndex j:ℝ)+1))⌉₊

theorem native_degree_pos (j : ℕ) : 0<nativeDegree j := by
  have h : (2:ℝ)≤sourceIndex j := by exact_mod_cast (le_max_left 2 j)
  have e : (1:ℝ)≤Real.log ((sourceIndex j:ℝ)+1) := by
    have q : Real.exp 1≤(sourceIndex j:ℝ)+1 := Real.exp_one_lt_d9.le.trans (by linarith)
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) q
  exact Nat.ceil_pos.mpr (Real.logb_pos (by norm_num) (by
    have m := mul_le_mul h e (by norm_num) (show (0:ℝ)≤sourceIndex j by positivity)
    linarith only [m]))

theorem erasureSpec {b₀ η : ℝ} (b0 : 0<b₀) (b1 : b₀<1) (η0 : 0≤η) (j R : ℕ) :
    ∃ (s : ℕ) (_s0 : 0<s) (δ : UnitRate),
      flagP s=(δ:ℝ)/(partialWidth j:ℝ)^3 ∧
      packetBudget b₀ R j*(1+(partialWidth j:ℝ))^(-η)/2≤(δ:ℝ) ∧
      (δ:ℝ)≤packetBudget b₀ R j*(1+(partialWidth j:ℝ))^(-η) :=
  native_erasure_exists b0 b1 η0 R j

def flagIndex {b₀ η : ℝ} (b0 : 0<b₀) (b1 : b₀<1) (η0 : 0≤η) (j R : ℕ) : ℕ :=
  (erasureSpec b0 b1 η0 j R).choose

theorem flagIndex_pos {b₀ η : ℝ} (b0 : 0<b₀) (b1 : b₀<1) (η0 : 0≤η) (j R : ℕ) :
    0<flagIndex b0 b1 η0 j R := (erasureSpec b0 b1 η0 j R).choose_spec.choose

def epsilonRate {b₀ η : ℝ} (b0 : 0<b₀) (b1 : b₀<1) (η0 : 0≤η) (j R : ℕ) : UnitRate :=
  (erasureSpec b0 b1 η0 j R).choose_spec.choose_spec.choose

theorem epsilon_spec {b₀ η : ℝ} (b0 : 0<b₀) (b1 : b₀<1) (η0 : 0≤η) (j R : ℕ) :
    let δ := epsilonRate b0 b1 η0 j R
    flagP (flagIndex b0 b1 η0 j R)=(δ:ℝ)/(partialWidth j:ℝ)^3 ∧
    packetBudget b₀ R j*(1+(partialWidth j:ℝ))^(-η)/2≤(δ:ℝ) ∧
    (δ:ℝ)≤packetBudget b₀ R j*(1+(partialWidth j:ℝ))^(-η) :=
  (erasureSpec b0 b1 η0 j R).choose_spec.choose_spec.choose_spec

def protoConfigs {b₀ η : ℝ} (b0 : 0<b₀) (b1 : b₀<1) (η0 : 0≤η) (j R : ℕ) : Config R :=
  originalConfig (max (horizonScale j) (partialWidth j)) (partialWidth j) R
    (flagIndex b0 b1 η0 j R) (partial_width_pos _) (le_max_right _ _) (flagIndex_pos b0 b1 η0 j R)
    (epsilonRate b0 b1 η0 j R) (epsilon_spec b0 b1 η0 j R).1 (packetBudget b₀ R j) η
    (packet_budget_pos b0 R _) (packet_budget_lt_one b0 b1 R _) η0

def nativeConfigs {b₀ η : ℝ} (b0 : 0<b₀) (b1 : b₀<1) (η0 : 0≤η) (j R : ℕ) : Config R :=
  protoConfigs b0 b1 η0 (sourceIndex j) R

theorem native_configs_width {b₀ η : ℝ} (b0 : 0<b₀) (b1 : b₀<1) (η0 : 0≤η) (j R : ℕ) :
    (nativeConfigs b0 b1 η0 j R).width=2^nativeDegree j := rfl

theorem native_configs_scales {b₀ η : ℝ} (b0 : 0<b₀) (b1 : b₀<1) (η0 : 0≤η) {j : ℕ} (j2 : 2≤j) (R : ℕ) :
    let A := nativeConfigs b0 b1 η0 j R
    A.width=partialWidth j ∧
      (A.delta:ℝ)≤packetBudget b₀ R j*(1+(partialWidth j:ℝ))^(-A.eta) := by
  unfold nativeConfigs sourceIndex
  rw [max_eq_right j2]
  exact ⟨rfl,(epsilon_spec b0 b1 η0 j R).2.2⟩

def nativeMaterial {b₀ η : ℝ} (b0 : 0<b₀) (b1 : b₀<1) (η0 : 0≤η)
    {bstar ξ : ℝ} (bs : bstar∈Icc (0:ℝ) 1) (hξ : 0≤ξ)
    (Q : (j : ℕ)→Measure (Grain (denseWidth j))) [∀ j,IsProbabilityMeasure (Q j)] :
    Measure BinaryLine :=
  stationaryStack (mixedSchedule originalDepth (denseSchedule bs hξ Q)
    (originalSparseFamily (nativeConfigs b0 b1 η0) nativeDegree native_degree_pos
      (native_configs_width b0 b1 η0) (fun j=>nativeBinaryRead (nativeDegree j) (native_degree_pos j))))

theorem native_material_probability {b₀ η : ℝ} (b0 : 0<b₀) (b1 : b₀<1) (η0 : 0≤η)
    {bstar ξ : ℝ} (bs : bstar∈Icc (0:ℝ) 1) (hξ : 0≤ξ)
    (Q : (j : ℕ)→Measure (Grain (denseWidth j))) [∀ j,IsProbabilityMeasure (Q j)] :
    IsProbabilityMeasure (nativeMaterial b0 b1 η0 bs hξ Q) := by
  unfold nativeMaterial stationaryStack
  exact (Measure.isProbabilityMeasure_map_iff settled_measurable.aemeasurable).mpr inferInstance

/-- The material is independent of the observation scale, r, γ, and
the hopping parameters; the exact original eight-site property is
preserved when the independent dense input has its original Walsh law. -/
theorem native_material_stationary_eight {b₀ η : ℝ} (b0 : 0<b₀) (b1 : b₀<1) (η0 : 0≤η)
    {bstar ξ : ℝ} (bs : bstar∈Icc (0:ℝ) 1) (hξ : 0≤ξ)
    (Q : (j : ℕ)→Measure (Grain (denseWidth j))) [∀ j,IsProbabilityMeasure (Q j)]
    (fair : ∀ j,FiniteWalsh8 (Q j)) :
    stationary (nativeMaterial b0 b1 η0 bs hξ Q) ∧ C186AJ.FairK (nativeMaterial b0 b1 η0 bs hξ Q) 8 := by
  unfold nativeMaterial
  refine ⟨stationaryStack_stationary _,?_⟩
  exact literal_mixed_stationary_eight (nativeConfigs b0 b1 η0) nativeDegree native_degree_pos
    (native_configs_width b0 b1 η0) _ (fun j=>nativeBinaryRead_nonzero _ _)
    (fun j R=>(epsilon_spec b0 b1 η0 (sourceIndex j) R).1) originalDepth b₀ b0.le 2 le_rfl
    (fun j R j2 _=>(native_configs_scales b0 b1 η0 j2 R).1)
    (fun j R j2 _=>by
      rw [←native_packet_budget_eq]
      exact (native_configs_scales b0 b1 η0 j2 R).2) bs hξ Q fair

private theorem eventual_depth (R : ℕ) : ∀ᶠ j : ℕ in atTop,R≤originalDepth j := by
  have g : Tendsto (fun j : ℕ=>Real.log ((j:ℝ)+1)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  filter_upwards [g.eventually_ge_atTop (R:ℝ)] with j v
  exact (Nat.le_floor v).trans (le_max_right _ _)

private theorem width_sq_relative :
    Tendsto (fun j : ℕ=>(partialWidth j:ℝ)^2/(horizonScale j:ℝ)) atTop (𝓝 0) := by
  let a := Real.log 2/2
  have ap : 0<a := div_pos (Real.log_pos (by norm_num)) (by norm_num)
  have y : Tendsto (fun j : ℕ=>(j:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have h := ((isLittleO_pow_exp_pos_mul_atTop 4 ap).const_mul_left (4:ℝ)).tendsto_div_nhds_zero.comp y
  have P : Tendsto (fun j : ℕ=>4*((j:ℝ)+1)^4/Real.exp (a*((j:ℝ)+1))) atTop (𝓝 0) := h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds P
  · exact Filter.Eventually.of_forall (fun _=>by positivity)
  · filter_upwards [eventually_ge_atTop (2:ℕ)] with j j2
    have N : (partialWidth j:ℝ)^2≤4*((j:ℝ)+1)^4 := by
      calc
        _≤(2*((j:ℝ)+1)^2)^2 := pow_le_pow_left₀ (Nat.cast_nonneg _) (literal_width_poly j2) _
        _=_ := by ring
    have H : Real.exp (a*((j:ℝ)+1))≤(horizonScale j:ℝ) := by
      have eq : (horizonScale j:ℝ)=Real.exp ((j:ℝ)*Real.log 2) := by
        unfold horizonScale
        rw [Nat.cast_pow,Nat.cast_ofNat,Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ)<2)]
      rw [eq]
      apply Real.exp_le_exp.mpr
      have j1 : (1:ℝ)≤j := by exact_mod_cast (show 1≤j by omega)
      have u := mul_le_mul_of_nonneg_right (show ((j:ℝ)+1)/2≤j by linarith)
        (Real.log_nonneg (by norm_num : (1:ℝ)≤2))
      unfold a
      nlinarith only [u]
    exact div_le_div₀ (by positivity) N (Real.exp_pos _) H

private theorem descendant_loss_tendsto (R : ℕ) :
    Tendsto (fun j : ℕ=>descendantLoss R (horizonScale j)) atTop (𝓝 0) := by
  have H : Tendsto (fun j : ℕ=>(horizonScale j:ℝ)) atTop atTop := by
    simpa only [horizonScale,Nat.cast_pow,Nat.cast_ofNat] using
      (tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ)<2 by norm_num))
  have inv := tendsto_inv_atTop_zero.comp H
  have h : Tendsto (fun j : ℕ=>ENNReal.ofReal ((3*(2*(R:ℝ)+1))*((horizonScale j:ℝ)⁻¹)^3)) atTop (𝓝 0) := by
    simpa only [zero_pow (by norm_num : 3≠0),mul_zero,ENNReal.ofReal_zero,Function.comp_def] using
      (ENNReal.continuous_ofReal.tendsto (3*(2*(R:ℝ)+1)*0^3)).comp ((inv.pow 3).const_mul (3*(2*(R:ℝ)+1)))
  apply h.congr
  intro j
  let x := (horizonScale j:ℝ)
  have xp : 0<x := by unfold x horizonScale;positivity
  have eq : Real.exp (-(4*Real.log x))=x⁻¹^4 := by
    rw [Real.exp_neg,show (4:ℝ)=(4:ℕ) by norm_num,Real.exp_nat_mul,Real.exp_log xp,inv_pow]
  unfold descendantLoss geometryTail
  change _=((R+1:ℕ):ℝ≥0∞)*(((3*horizonScale j:ℕ):ℝ≥0∞)*ENNReal.ofReal (Real.exp (-(4*Real.log x))))+
    (R:ℝ≥0∞)*(((3*horizonScale j:ℕ):ℝ≥0∞)*ENNReal.ofReal (Real.exp (-(4*Real.log x))))
  rw [eq]
  calc
    _=ENNReal.ofReal (((R:ℝ)+1)*(3*x*x⁻¹^4)+(R:ℝ)*(3*x*x⁻¹^4)) := by
      congr 1
      change 3*(2*(R:ℝ)+1)*x⁻¹^3=_
      field_simp
      ring
    _=_ := by
      rw [ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity : (0:ℝ)≤R),
        ENNReal.ofReal_mul (by positivity : 0≤3*x)]
      have r : ENNReal.ofReal ((R:ℝ)+1)=((R+1:ℕ):ℝ≥0∞) := by
        rw [←ENNReal.ofReal_natCast, Nat.cast_add,Nat.cast_one]
      have q : ENNReal.ofReal (3*x)=((3*horizonScale j:ℕ):ℝ≥0∞) := by
        rw [←ENNReal.ofReal_natCast,Nat.cast_mul,Nat.cast_ofNat]
      rw [r,q,ENNReal.ofReal_natCast]

private theorem singleton_losses {b₀ η : ℝ} (b0 : 0<b₀) (b1 : b₀<1) (η0 : 0≤η) (R : ℕ) :
    ∀ᶠ j : ℕ in atTop,
      let A := nativeConfigs b0 b1 η0 j R
      let H := horizonScale j
      ENNReal.ofReal (topCoverFloor/2)≤frameLower A H (fun _ : Unit=>H) ∧
      (1/2:ℝ≥0∞)≤1-∑ _i : Unit,pureWindowLoss A H := by
  let V := fun j : ℕ=>(partialWidth j:ℝ)^2/(horizonScale j:ℝ)
  have c := prefix_fraction_pos
  have g : Tendsto (fun j=>ENNReal.ofReal ((6/prefixFraction^2)*V j)) atTop (𝓝 0) := by
    simpa only [mul_zero,ENNReal.ofReal_zero,Function.comp_def] using
      (ENNReal.continuous_ofReal.tendsto ((6/prefixFraction^2)*0)).comp
        (width_sq_relative.const_mul (6/prefixFraction^2))
  have p : Tendsto (fun j=>ENNReal.ofReal ((96/prefixFraction)*V j)) atTop (𝓝 0) := by
    simpa only [mul_zero,ENNReal.ofReal_zero,Function.comp_def] using
      (ENNReal.continuous_ofReal.tendsto ((96/prefixFraction)*0)).comp
        (width_sq_relative.const_mul (96/prefixFraction))
  have F := top_cover_floor_pos
  have E : (0:ℝ≥0∞)<ENNReal.ofReal (topCoverFloor/4) := ENNReal.ofReal_pos.mpr (by positivity)
  have half : (0:ℝ≥0∞)<ENNReal.ofReal (1/2) := ENNReal.ofReal_pos.mpr (by norm_num)
  filter_upwards [eventually_ge_atTop (2:ℕ),dyadic_window_capacity_inputs,
    g.eventually (gt_mem_nhds E),(descendant_loss_tendsto R).eventually (gt_mem_nhds E),
    p.eventually (gt_mem_nhds half)] with j j2 inp geo desc pure
  dsimp only
  let A := nativeConfigs b0 b1 η0 j R
  let H := horizonScale j
  let S := (partialWidth j:ℝ)
  let n := H/(3*A.width)
  have sw : A.width=partialWidth j := (native_configs_scales b0 b1 η0 j2 R).1
  have runs : 0<n := by simpa only [n,sw,H] using inp.1
  have H0 : 0<H := by unfold H horizonScale;positivity
  have Hp : (0:ℝ)<H := by exact_mod_cast H0
  have Sp : 0<S := by change (0:ℝ)<(partialWidth j:ℝ);exact_mod_cast partial_width_pos j
  have Sn : (1:ℝ)≤S := by
    change (1:ℝ)≤(partialWidth j:ℝ)
    exact_mod_cast partial_width_pos j
  have np : (0:ℝ)<n := by exact_mod_cast runs
  have frac : (H:ℝ)≤6*S*(n:ℝ) := by
    have a : H<(3*A.width)*(n+1) := Nat.lt_mul_div_succ _ (by have := A.positiveWidth;omega)
    have r : (3*A.width)*(n+1)≤(3*A.width)*(2*n) := Nat.mul_le_mul_left _ (by omega)
    have h : H≤6*A.width*n := a.le.trans (by convert r using 1; ring)
    rw [sw] at h
    change (H:ℝ)≤6*(partialWidth j:ℝ)*(n:ℝ)
    exact_mod_cast h
  have ne : 1/(prefixFraction^2*(n:ℝ))≤(6/prefixFraction^2)*V j := by
    change _≤(6/prefixFraction^2)*(S^2/(H:ℝ))
    have q : (H:ℝ)≤6*S^2*(n:ℝ) := frac.trans (by
      have w := mul_le_mul_of_nonneg_left Sn Sp.le
      have v := mul_le_mul_of_nonneg_right w (show 0≤6*(n:ℝ) by positivity)
      nlinarith only [v])
    have m : 1/(n:ℝ)≤6*S^2/(H:ℝ) := (div_le_div_iff₀ np Hp).mpr (by simpa using q)
    calc
      _=(1/(n:ℝ))/prefixFraction^2 := by ring
      _≤_ := (div_le_div_of_nonneg_right m (sq_nonneg _)).trans_eq (by ring)
  have a : ENNReal.ofReal (1/(prefixFraction^2*(n:ℝ)))≤ENNReal.ofReal (topCoverFloor/4) :=
    (ENNReal.ofReal_le_ofReal ne).trans geo.le
  have b : pureWindowLoss A H≤ENNReal.ofReal (1/2) := by
    have h := (physical_window_rates A H runs).2
    rw [sw] at h
    change pureWindowLoss A H≤ENNReal.ofReal (96*S^2/(prefixFraction*(H:ℝ))) at h
    have eq : 96*S^2/(prefixFraction*(H:ℝ))=(96/prefixFraction)*V j := by change _=(96/prefixFraction)*(S^2/(H:ℝ));ring
    rw [eq] at h
    exact h.trans pure.le
  have se (x : ℝ≥0∞) : ∑ _i : Unit,x=x := by simp
  unfold frameLower
  simp only [se]
  constructor
  · have x := tsub_le_tsub_left a (ENNReal.ofReal topCoverFloor)
    have y := tsub_le_tsub x desc.le
    rw [←ENNReal.ofReal_sub _ (by positivity),←ENNReal.ofReal_sub _ (by positivity)] at y
    have eq : topCoverFloor-topCoverFloor/4-topCoverFloor/4=topCoverFloor/2 := by ring
    simpa only [eq] using y
  · have z := tsub_le_tsub_left b (1:ℝ≥0∞)
    rw [←ENNReal.ofReal_one,←ENNReal.ofReal_sub _ (by norm_num)] at z
    norm_num [ENNReal.ofReal_div_of_pos] at z ⊢
    exact z

/-- Integrated physical root, independent leaf-ready count on the
same geometry, and relative later contact all hold in the same fixed
stationary material. The limiting depth is not taken inside this proof. -/
theorem native_singleton_retained_power {b₀ η ζ : ℝ}
    (b0 : 0<b₀) (b1 : b₀<1) (η1 : 1≤η) (ζ0 : 0<ζ) {R : ℕ} (R0 : 0<R)
    {bstar ξ : ℝ} (bs : bstar∈Icc (0:ℝ) 1) (hξ : 0≤ξ)
    (Q : (j : ℕ)→Measure (Grain (denseWidth j))) [∀ j,IsProbabilityMeasure (Q j)] (a : ℤ) :
    let η0 : 0≤η := zero_le_one.trans η1
    ∀ᶠ j in atTop,
      let A := nativeConfigs b0 b1 η0 j R
      let H := horizonScale j
      topCoverFloor/8*(H:ℝ)^(-(η+2/(R:ℝ)+ζ))≤
        (nativeMaterial b0 b1 η0 bs hξ Q).real (settledPrefixes A (fun _ : Unit=>a) (fun _=>H)) := by
  dsimp only
  let η0 : 0≤η := zero_le_one.trans η1
  let Cfg := nativeConfigs b0 b1 η0
  let P := nativeMaterial b0 b1 η0 bs hξ Q
  have I : IsProbabilityMeasure P := native_material_probability b0 b1 η0 bs hξ Q
  have half : (1/2:ℝ≥0∞)<1 := by norm_num
  filter_upwards [eventually_ge_atTop (2:ℕ),native_eventual_width_fits,dyadic_window_capacity_inputs,
    eventual_depth R,singleton_losses b0 b1 η0 R,
    original_measured_ready_power b0 b1 η1 ζ0 R0 (J:=Unit),
    (complete_prefix_retention_tendsto (I:=Unit) b₀ bstar).eventually (lt_mem_nhds half)]
    with j j2 Hfit win depth losses ready later
  dsimp only at losses
  let H := horizonScale j
  let A := Cfg j R
  let s := flagIndex b0 b1 η0 j R
  let δ := epsilonRate b0 b1 η0 j R
  let w : Unit→ℤ := fun _=>a
  let W : Unit→ℕ := fun _=>H
  have S := (native_configs_scales b0 b1 η0 j2 R).1
  have runs : ∀ i,W i/(3*A.width)>0 := fun _=>by simpa only [W,H,A,Cfg,S] using win.1
  have hp : flagP s=(δ:ℝ)/(partialWidth j:ℝ)^3 := (epsilon_spec b0 b1 η0 j R).1
  have cap : packetBudget b₀ R j*(1+(partialWidth j:ℝ))^(-η)/2≤(δ:ℝ) :=
    (epsilon_spec b0 b1 η0 j R).2.1
  have hw : partialWidth j=2^nativeDegree j := S.symm.trans (native_configs_width b0 b1 η0 j R)
  let A' := originalConfig H (partialWidth j) R s (partial_width_pos j) Hfit (flagIndex_pos b0 b1 η0 j R)
    δ hp (packetBudget b₀ R j) η (packet_budget_pos b0 R j) (packet_budget_lt_one b0 b1 R j) η0
  have aeq : A=A' := by
    unfold A Cfg nativeConfigs sourceIndex
    rw [max_eq_right j2]
    let f (X : {n : ℕ // partialWidth j≤n}) :=
      originalConfig X.val (partialWidth j) R s (partial_width_pos j) X.property (flagIndex_pos b0 b1 η0 j R)
        δ hp (packetBudget b₀ R j) η (packet_budget_pos b0 R j) (packet_budget_lt_one b0 b1 R j) η0
    change f ⟨max (horizonScale j) (partialWidth j),le_max_right _ _⟩=f ⟨H,Hfit⟩
    exact congrArg f (Subtype.ext (max_eq_left Hfit))
  have lift (X : Config R) (hX : X.width=2^nativeDegree j) (e : X=A') :
      let F := actualFields (nativeDegree j) (native_degree_pos j) X.width hX
      let bit := nativeBinaryRead (nativeDegree j) (native_degree_pos j)
      ENNReal.ofReal ((H:ℝ)^(-(η+2/(R:ℝ)+ζ)))*(1-∑ i,pureWindowLoss X (W i))*frameLower X H W ≤
        (sparseWorldLaw X (flaggedWordLaw F bit) (unflaggedCodeLaw F bit)) (physicallyReadyWorld X H a w W) := by
    subst X
    have runs' : ∀ i,0<W i/(3*A'.width) := by rwa [←aeq]
    exact ready Hfit s (flagIndex_pos b0 b1 η0 j R) δ hp cap
      (nativeDegree j) (native_degree_pos j) hw a w W (fun _=>le_rfl) (fun _=>le_rfl) runs'
  have B := lift A (native_configs_width b0 b1 η0 j R) aeq
  dsimp only at B
  have M := original_grouped_selected_retention Cfg nativeDegree native_degree_pos
    (native_configs_width b0 b1 η0) originalDepth b0.le bs hξ Q j2 R0 depth H S
    (fun k R' jle _=>(native_configs_scales b0 b1 η0 (j2.trans jle) R').1)
    (fun k R' jle _=>(native_configs_scales b0 b1 η0 (j2.trans jle) R').2)
      a w W runs
  dsimp only at M
  apply (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top P _)).mp
  change ENNReal.ofReal (topCoverFloor/8*(H:ℝ)^(-(η+2/(R:ℝ)+ζ)))≤P (settledPrefixes A w W)
  have E := mul_le_mul' later.le ((mul_le_mul' (mul_le_mul' (le_refl (ENNReal.ofReal ((H:ℝ)^(-(η+2/(R:ℝ)+ζ))))) losses.2) losses.1).trans B)
  refine le_trans ?_ (E.trans M)
  have h : ENNReal.ofReal (1/2)=(1/2:ℝ≥0∞) := by norm_num [ENNReal.ofReal_div_of_pos]
  rw [←h,←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_mul (by positivity),
    ←ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  ring_nf
  exact le_rfl

end
end C186BD
