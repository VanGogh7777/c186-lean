module
public import C186BC.Refresh

@[expose] public section


/-! Literal original §03B guard length inside the logarithmic dyadic
sparse prefix, plus the same-schedule actual observed exposure. -/
namespace C186BC
open Set Filter MeasureTheory C186AR C186AS C186AT C186AV C186AO C186AP C186AX C186AZ
  C186BA C186BB C186AW C186AY
open scoped Classical ENNReal BigOperators Topology C186AR C186AS
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1300000

def literalGuardLength (C t v : ℝ) : ℕ := 4*⌈C*(t+1+v)⌉₊+1

theorem literal_width_log_lower {j : ℕ} (j2 : 2≤j) :
    (j:ℝ)*Real.log ((j:ℝ)+1)≤(partialWidth j:ℝ) := by
  have l : 0<Real.log ((j:ℝ)+1) := Real.log_pos (by
    have p : (2:ℝ)≤j := by exact_mod_cast j2
    linarith)
  have jp : (0:ℝ)<j := by exact_mod_cast (show 0<j by omega)
  let x := (j:ℝ)*Real.log ((j:ℝ)+1)
  have xp : 0<x := mul_pos jp l
  unfold partialWidth
  rw [Nat.cast_pow,Nat.cast_ofNat,←Real.rpow_natCast]
  change x≤(2:ℝ)^(⌈Real.logb 2 x⌉₊:ℝ)
  calc
    _=(2:ℝ)^Real.logb 2 x := (Real.rpow_logb (by norm_num) (by norm_num) xp).symm
    _≤_ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)

theorem guard_linear_upper {C Λ v t : ℝ} (Cp : 0<C) (v0 : 0≤v)
    {j : ℕ} (j1 : 1≤j) (t0 : 0≤t) (tt : t≤Λ*(j:ℝ)) :
    (literalGuardLength C t v:ℝ)≤(4*C*(Λ+1+v)+5)*(j:ℝ) := by
  have w : 0≤C*(t+1+v) := mul_nonneg Cp.le (by linarith)
  have h := (Nat.ceil_lt_add_one w).le
  have j1 : (1:ℝ)≤j := by exact_mod_cast j1
  have a := mul_le_mul_of_nonneg_left tt (show 0≤4*C by positivity)
  have b := mul_le_mul_of_nonneg_left j1 (show 0≤4*C*(1+v)+5 by positivity)
  unfold literalGuardLength
  push_cast
  nlinarith only [h,a,b]

private theorem guard_dyadic_upper {C β v : ℝ} (Cp : 0<C) (βp : 0<β) (v0 : 0≤v)
    {j N : ℕ} (j1 : 1≤j) (hl : horizonScale j≤N) (hr : N≤2*horizonScale j) :
    (literalGuardLength C (Real.log (N:ℝ)/β) v:ℝ)≤
      (4*C*(2*Real.log 2/β+1+v)+5)*(j:ℝ) := by
  have Hpos : 0<horizonScale j := by unfold horizonScale;positivity
  have Nj : 0<N := Hpos.trans_le hl
  have Np : (0:ℝ)<N := by exact_mod_cast Nj
  have N1 : (1:ℝ)≤N := by exact_mod_cast Nat.one_le_of_lt Nj
  have t0 : 0≤Real.log (N:ℝ)/β := div_nonneg (Real.log_nonneg N1) βp.le
  have u : Real.log (N:ℝ)≤2*(j:ℝ)*Real.log 2 := by
    have h : (N:ℝ)≤(2:ℝ)*(2:ℝ)^j := by
      unfold horizonScale at hr
      exact_mod_cast hr
    have L := Real.log_le_log Np h
    rw [Real.log_mul (by norm_num : (2:ℝ)≠0) (by positivity),Real.log_pow] at L
    have P := mul_le_mul_of_nonneg_right (show (1:ℝ)≤j from by exact_mod_cast j1)
      (Real.log_nonneg (by norm_num : (1:ℝ)≤2))
    linarith
  have ell : Real.log (N:ℝ)/β≤(2*Real.log 2/β)*(j:ℝ) :=
    (div_le_div_of_nonneg_right u βp.le).trans_eq (by ring)
  exact guard_linear_upper Cp v0 j1 t0 ell

/-- At the original physical log time, the true calibrated guard length
fits and each full sparse prefix contributes asymptotically at least a
logarithmic number of original guarded boxes. -/
theorem guarded_boxes_log_gain {C β v : ℝ} (Cp : 0<C) (βp : 0<β) (v0 : 0≤v) :
    ∀ᶠ j : ℕ in atTop,∀ N : ℕ,horizonScale j≤N → N≤2*horizonScale j →
      let t := Real.log (N:ℝ)/β
      let B := literalGuardLength C t v
      let D := 4*C*(2*Real.log 2/β+1+v)+5
      0<B ∧ B≤partialWidth j ∧
       Real.log ((j:ℝ)+1)/(2*D)≤((partialWidth j/B:ℕ):ℝ) := by
  let D := 4*C*(2*Real.log 2/β+1+v)+5
  have lb : 0<Real.log 2 := Real.log_pos (by norm_num)
  have D0 : 0<D := by dsimp [D];positivity
  have T : Tendsto (fun j : ℕ=>Real.log ((j:ℝ)+1)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_ge_atTop (2:ℕ),T.eventually_ge_atTop D] with j j2 lh
  intro N hl hr
  dsimp only
  let t := Real.log (N:ℝ)/β
  let B := literalGuardLength C t v
  have b : (B:ℝ)≤D*(j:ℝ) := guard_dyadic_upper Cp βp v0 (by omega) hl hr
  have ml := literal_width_log_lower j2
  have j0 : (0:ℝ)<j := by exact_mod_cast (show 0<j by omega)
  have h : (B:ℝ)≤partialWidth j :=
    b.trans ((mul_le_mul_of_nonneg_right lh j0.le).trans (by simpa [mul_comm] using ml))
  have B0 : 0<B := by unfold B literalGuardLength;omega
  have bfit : B≤partialWidth j := by exact_mod_cast h
  have Bp : (0:ℝ)<B := by exact_mod_cast B0
  refine ⟨B0,bfit,?_⟩
  have d : Real.log ((j:ℝ)+1)/(2*D)≤(partialWidth j:ℝ)/(2*(B:ℝ)) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have logp : 0≤Real.log ((j:ℝ)+1) := D0.le.trans lh
    have A := mul_le_mul_of_nonneg_left b (show 0≤2*Real.log ((j:ℝ)+1) by positivity)
    have G := mul_le_mul_of_nonneg_left ml (show 0≤2*D by positivity)
    nlinarith only [A,G]
  exact d.trans (natural_quotient_half B0 bfit)

private theorem polynomial_under_horizon {D : ℝ} (D0 : 0≤D) :
    ∀ᶠ j : ℕ in atTop,D*((j:ℝ)+1)^4≤(horizonScale j:ℝ) := by
  let u := Real.log 2/2
  have u0 : 0<u := div_pos (Real.log_pos (by norm_num)) (by norm_num)
  have t : Tendsto (fun j : ℕ=>(j:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have T := ((isLittleO_pow_exp_pos_mul_atTop 4 u0).const_mul_left D).comp_tendsto t
  have W := Asymptotics.isLittleO_iff.mp T (by norm_num : (0:ℝ)<1)
  filter_upwards [W,eventually_ge_atTop (1:ℕ)] with j h j1
  have p : (1:ℝ)≤j := by exact_mod_cast j1
  change ‖D*((j:ℝ)+1)^4‖≤(1:ℝ)*‖Real.exp (u*((j:ℝ)+1))‖ at h
  rw [one_mul,Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity)] at h
  apply h.trans
  have m := mul_le_mul_of_nonneg_left (show ((j:ℝ)+1)/2≤(j:ℝ) by linarith)
    (Real.log_nonneg (by norm_num : (1:ℝ)≤2))
  change Real.exp (Real.log 2/2*((j:ℝ)+1))≤(horizonScale j:ℝ)
  have E : (horizonScale j:ℝ)=Real.exp ((j:ℝ)*Real.log 2) := by
    unfold horizonScale
    rw [Nat.cast_pow,Nat.cast_ofNat,Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ)<2)]
  rw [E]
  exact Real.exp_le_exp.mpr (by nlinarith only [m])

/-- The original dyadic host has positive complete runs and enough
pure prefixes to take the integer count floor without losing scale. -/
theorem dyadic_window_capacity_inputs :
    ∀ᶠ j : ℕ in atTop,0<horizonScale j/(3*partialWidth j) ∧
      2≤prefixFraction*(horizonScale j:ℝ)/(96*(partialWidth j:ℝ)^2) := by
  have cp := prefix_fraction_pos
  filter_upwards [eventually_ge_atTop (2:ℕ),
    polynomial_under_horizon (D:=6) (by norm_num),
    polynomial_under_horizon (D:=768/prefixFraction) (by positivity)] with j j2 n p
  let S := partialWidth j
  let H := horizonScale j
  let t := (j:ℝ)+1
  have S0 : 0<S := partial_width_pos j
  have T : 1≤t := by dsimp [t];linarith [Nat.cast_nonneg (α:=ℝ) j]
  have s : (S:ℝ)≤2*t^2 := literal_width_poly j2
  have t4 : t^2≤t^4 := by
    have e : 1≤t^2 := one_le_pow₀ T
    nlinarith only [e,sq_nonneg (t^2-1)]
  have b : (3*S:ℕ)≤H := by
    have v : (3*S:ℝ)≤(H:ℝ) := by
      change 6*t^4≤(H:ℝ) at n
      linarith only [s,t4,n]
    exact_mod_cast v
  refine ⟨Nat.div_pos b (by omega),?_⟩
  have Sp : (0:ℝ)<S := by exact_mod_cast S0
  have q := pow_le_pow_left₀ Sp.le s 2
  change 2≤prefixFraction*(H:ℝ)/(96*(S:ℝ)^2)
  apply (le_div_iff₀ (by positivity)).mpr
  change (768/prefixFraction)*t^4≤(H:ℝ) at p
  have P := (div_le_iff₀ cp).mp (by
    calc
      768*t^4/prefixFraction=(768/prefixFraction)*t^4 := by ring
      _≤(H:ℝ) := p)
  nlinarith only [P,q]

/-- At the actual dyadic host, the guarded pool contains every rank
at most a fixed linear multiple of the scale index, eventually.
In particular the integer batching constraint is not a hidden
sparse-pool obstruction at logarithmic ranks. -/
theorem dyadic_linear_ranks_fit {C β v d : ℝ} (Cp : 0<C) (βp : 0<β) (v0 : 0≤v) (d0 : 0≤d)
    (R : ℕ) :
    ∀ᶠ j : ℕ in atTop,∀ (N r : ℕ),horizonScale j≤N → N≤2*horizonScale j →
      (r:ℝ)≤d*(j:ℝ) → ∀ A : Config R,A.width=partialWidth j →
      r≤packedCapacity A (horizonScale j) (literalGuardLength C (Real.log (N:ℝ)/β) v) := by
  let D := 4*C*(2*Real.log 2/β+1+v)+5
  have lg := Real.log_pos (show (1:ℝ)<2 by norm_num)
  have Dp : 0<D := by dsimp [D];positivity
  have cp := prefix_fraction_pos
  have ep : 0≤768*d*D/prefixFraction := by positivity
  filter_upwards [eventually_ge_atTop (2:ℕ),guarded_boxes_log_gain Cp βp v0,dyadic_window_capacity_inputs,
    polynomial_under_horizon ep] with j j2 gain inputs bound
  intro N r hl hr n A eq
  let B := literalGuardLength C (Real.log (N:ℝ)/β) v
  have ⟨B0,Bfit,_⟩ := gain N hl hr
  have p : B≤A.width := eq.symm ▸ Bfit
  have runs : 0<horizonScale j/(3*A.width) := eq.symm ▸ inputs.1
  have many : 2≤prefixFraction*(horizonScale j:ℝ)/(96*(A.width:ℝ)^2) := eq.symm ▸ inputs.2
  have P := packed_capacity_lower A B0 p runs many
  have s : (A.width:ℝ)≤2*((j:ℝ)+1)^2 := by rw [eq];exact literal_width_poly j2
  have b : (B:ℝ)≤D*(j:ℝ) := guard_dyadic_upper Cp βp v0 (by omega) hl hr
  have J0 : (0:ℝ)≤j := Nat.cast_nonneg _
  have w : 384*(A.width:ℝ)*(B:ℝ)*(r:ℝ)≤768*d*D*((j:ℝ)+1)^4 := by
    calc
      _≤384*(2*((j:ℝ)+1)^2)*(D*(j:ℝ))*(d*(j:ℝ)) := by gcongr
      _=(768*d*D)*(((j:ℝ)+1)^2*(j:ℝ)^2) := by ring
      _≤_ := by
        have e : (j:ℝ)^2≤((j:ℝ)+1)^2 := pow_le_pow_left₀ J0 (by linarith) 2
        have z := mul_le_mul_of_nonneg_left e (show 0≤(768*d*D)*((j:ℝ)+1)^2 by positivity)
        nlinarith only [z]
  have z := mul_le_mul_of_nonneg_right bound cp.le
  have h : (768*d*D/prefixFraction)*((j:ℝ)+1)^4*prefixFraction=768*d*D*((j:ℝ)+1)^4 := by
    field_simp
  rw [h] at z
  have S0 : (0:ℝ)<A.width := by exact_mod_cast A.positiveWidth
  have BP : (0:ℝ)<B := by exact_mod_cast B0
  have Q : (r:ℝ)≤prefixFraction*(horizonScale j:ℝ)/(384*(A.width:ℝ)*(B:ℝ)) := by
    apply (le_div_iff₀ (by positivity)).mpr
    have h := w.trans z
    nlinarith only [h]
  exact_mod_cast Q.trans P

private theorem stack_probability (L : ℕ→MarkLayer) : IsProbabilityMeasure (stationaryStack L) :=
  (Measure.isProbabilityMeasure_map_iff settled_measurable.aemeasurable).mpr inferInstance

/-- The exact retained sparse frame, literal original guard length
and independently refreshed observation all refer to the same mixed
stationary material. This is the genuine conditional-pool lower with
the sparse exposure U/S rather than a fully activated U. -/
theorem original_sparse_stationary_exposure {u v γmax : ℝ} (u0 : 0<u) (uv : u<v)
    (g0 : 0≤γmax) (g1 : γmax≤1) (drift : u<(1-γmax)*(u+v)/2) :
    ∃ c C t₀ : ℝ,0<c ∧ 0<C ∧
    ∀ γ,0≤γ→γ≤γmax→∀ t≥t₀,
    ∀ {I : Type} [Fintype I] (Cfg : (j R : ℕ)→Config R) (q : ℕ→ℕ)
      (hq : ∀ j,0<q j) (hS : ∀ j R,(Cfg j R).width=2^q j)
      (depth : ℕ→ℕ) {b₀ bstar ξ : ℝ} (_b0p : 0≤b₀) (bs : bstar∈Icc (0:ℝ) 1) (hξ : 0≤ξ)
      (Q : (j : ℕ)→Measure (Grain (denseWidth j))) [∀ j,IsProbabilityMeasure (Q j)]
      {J K : ℕ} (_J2 : 2≤J) (_K0 : 0<K) (_Kd : K≤depth J) {H : ℕ} (_H0 : 0<H)
      (_target : (Cfg J K).width=partialWidth J)
      (_widths : ∀ j R,J≤j → R∈sparseLaterDepths depth J K j → (Cfg j R).width=partialWidth j)
      (_caps : ∀ j R,J≤j → R∈sparseLaterDepths depth J K j → ((Cfg j R).delta:ℝ)≤
        packetBudget b₀ R j*(1+(partialWidth j:ℝ))^(-(Cfg j R).eta))
      (a : ℤ) (win : I→ℤ) (W : I→ℕ)
      (_wL : ∀ j,a≤win j) (_wR : ∀ j,win j+(W j:ℤ)≤a+(H:ℤ))
      (_runs : ∀ j,0<W j/(3*(Cfg J K).width)) (j : I) (N r : ℕ)
      (_Wfit : W j≤N) (_NW : N≤2*W j) (_r0 : 0<r)
      (_Bfit : literalGuardLength C t v≤(Cfg J K).width)
      (_many : 2≤prefixFraction*(W j:ℝ)/(96*((Cfg J K).width:ℝ)^2))
      (_rfit : r≤packedCapacity (Cfg J K) (W j) (literalGuardLength C t v)),
      let A := Cfg J K
      let L := originalSparseFamily Cfg q hq hS (fun j=>nativeBinaryRead (q j) (hq j))
      let P := stationaryStack (mixedSchedule depth (denseSchedule bs hξ Q) L)
      let f := protectedFloor A.b A.eta A.s (physicalLengthBudget A.rates H)
        (physicalArityBudget A.rates H) K
      let env := (1-∑ _i : I,2*ENNReal.ofReal (completePrefixCost b₀ bstar J))*
        ((ENNReal.ofReal (f*flagP A.s)*(1-∑ i,pureWindowLoss A (W i)))*uniformLine (goodFrame A H a win W))
      let U := (N:ℝ)*Real.exp (-(C186AJ.kappa γ u v)*t)
      env.toReal*(1-Real.exp (-(c*prefixFraction*U/(1536*(A.width:ℝ)*(r:ℝ)))))^r ≤
        (actualObservedWindow (P.map (view (win j) N)) γ).real
          {x | r≤countLow u v (Real.exp (-t)) x} := by
  obtain ⟨c,C,t₀,cp,Cp,sharp⟩ := original_guarded_sharp_completed u0 uv g0 g1 drift
  refine ⟨c,C,t₀,cp,Cp,?_⟩
  intro γ γ0 γm t small I _ Cfg q hq hS depth b₀ bstar ξ bp bs hξ Q _ J K J2 K0 Kd H H0
    target widths caps a win W wL wR runs j N r Wfit NW r0 Bfit many rfit
  dsimp only
  let A := Cfg J K
  let L := originalSparseFamily Cfg q hq hS (fun j=>nativeBinaryRead (q j) (hq j))
  let P := stationaryStack (mixedSchedule depth (denseSchedule bs hξ Q) L)
  let B := literalGuardLength C t v
  have B0 : 0<B := by unfold B literalGuardLength;omega
  let _ : IsProbabilityMeasure P := stack_probability _
  have S := sharp γ γ0 γm t small
  have ht := native_observed_exposure A win W j P Wfit NW B0 Bfit r0 (runs j) many rfit γ0
    (γm.trans g1) cp.le S.1 S.2
  have env := original_stationary_frame_lower Cfg q hq hS depth bp bs hξ Q J2 K0 Kd H0
    target widths caps a win W wL wR runs
  have env' := ENNReal.toReal_mono (measure_ne_top P (settledPrefixes A win W)) env
  have f : 0≤(1-Real.exp (-(c*prefixFraction*((N:ℝ)*Real.exp (-(C186AJ.kappa γ u v)*t))/
      (1536*(A.width:ℝ)*(r:ℝ)))))^r := by
    apply pow_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr _)))
    have := prefix_fraction_pos
    positivity
  exact (mul_le_mul_of_nonneg_right env' f).trans ht

end
end C186BC
