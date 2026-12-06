module
public import C186Tail.RateWitness
public import C186Tail.UpperBand
public import C186Tail.LowerBand

@[expose] public section

/-! Evaluate the already-checked finite native bands at the exact
normalized clock. Powers below are in N, not the middle scale t. -/
noncomputable section
namespace C186Tail
open Classical Finset Filter Asymptotics MeasureTheory C186DenseCost C186AT
open scoped Topology ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000

private theorem sub_le_pow {t : ℝ} (t1 : 1≤t) (j : ℕ) {e : ℝ} (e0 : 0≤e) :
    (1:ℝ)/t^j≤level t j e := by
  rw [level_exact (zero_lt_one.trans_le t1)]
  exact div_le_div_of_nonneg_right (Real.one_le_rpow t1 e0) (by positivity)

private theorem cutoff_mul {N : ℝ} (N0 : 0<N) (η : ℝ) :
    N^(1-η)*N^η=N := by
  rw [←Real.rpow_add N0,show 1-η+η=1 by ring,Real.rpow_one]

private theorem cut_block_bounds {N D m : ℕ} {η : ℝ} (N0 : (0:ℝ)<N)
    (Dp : (0:ℝ)<D)
    (dLo : (N:ℝ)^(1-η)≤(D:ℝ)) (dHi : (D:ℝ)≤2*(N:ℝ)^(1-η))
    (mLo : (N:ℝ)/(8*(D:ℝ))≤m) (mHi : (m:ℝ)≤2*(N:ℝ)/(D:ℝ)) :
    (N:ℝ)^η/16≤(m:ℝ) ∧ (m:ℝ)≤2*(N:ℝ)^η := by
  have q := cutoff_mul N0 η
  have s0 : 0≤(N:ℝ)^η := Real.rpow_nonneg N0.le _
  constructor
  · apply le_trans _ mLo
    apply (le_div_iff₀ (by positivity : 0<8*(D:ℝ))).2
    nlinarith only [mul_le_mul_of_nonneg_left dHi s0,q]
  · apply mHi.trans
    apply (div_le_iff₀ Dp).2
    nlinarith only [mul_le_mul_of_nonneg_left dLo s0,q]

private theorem bound_contact_power {N D : ℕ} {η ζ : ℝ} (N1 : (1:ℝ)≤N)
    (η0 : 0≤η) (ζ0 : 0≤ζ)
    (dLo : (N:ℝ)^(1-η)≤D) :
    contactEnvelope D (4*N) ζ≤5*(N:ℝ)^(-ζ+η*(ζ+1)) := by
  let x : ℝ := N
  have x0 : 0<x := zero_lt_one.trans_le N1
  let d := x^(1-η)
  have d0 := Real.rpow_pos_of_pos x0 (1-η)
  have D0 : (0:ℝ)<D := d0.trans_le dLo
  let p := x^η
  have p1 : 1≤p := Real.one_le_rpow N1 η0
  have dp : d*p=x := cutoff_mul x0 η
  have scale : 1+(4*x)/(D:ℝ)≤5*p := by
    calc
      _ ≤ 1+(4*x)/d := add_le_add le_rfl (div_le_div_of_nonneg_left (by positivity) d0 dLo)
      _ = 1+4*p := by
        rw [←dp,show 4*(d*p)=(4*p)*d by ring,mul_div_cancel_right₀ _ d0.ne']
      _ ≤ _ := by linarith only [p1]
  have powR : (D:ℝ)^(-ζ)≤d^(-ζ) := Real.rpow_le_rpow_of_nonpos d0 dLo (neg_nonpos.mpr ζ0)
  unfold contactEnvelope
  push_cast
  change (1+4*x/(D:ℝ))*(D:ℝ)^(-ζ)≤_
  calc
    _ ≤ (5*p)*d^(-ζ) := mul_le_mul scale powR (by positivity) (by positivity)
    _ = _ := by
      unfold p d x
      rw [←Real.rpow_mul x0.le,mul_assoc,←Real.rpow_add x0]
      congr 2
      ring

private theorem mix_power {N D : ℕ} {η ξ b₀ bstar : ℝ} (N0 : (0:ℝ)<N)
    (ξ0 : 0≤ξ) (b0 : 0≤b₀) (bs : 0≤bstar)
    (dLo : (N:ℝ)^(1-η)≤D) :
    mixCharge b₀ bstar ξ D≤(4*(4:ℝ)^ξ*bstar+32*(4:ℝ)^ξ*b₀)*(N:ℝ)^(-ξ+η*ξ) := by
  let d := (N:ℝ)^(1-η)
  have d0 : 0<d := Real.rpow_pos_of_pos N0 _
  have S : d≤1+(D:ℝ) := dLo.trans (by linarith)
  unfold mixCharge C186Mixed.gain
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ d^(-ξ) := Real.rpow_le_rpow_of_nonpos d0 S (neg_nonpos.mpr ξ0)
    _ = _ := by unfold d; rw [←Real.rpow_mul N0.le]; congr 1; ring

private theorem rare_power {N D k q g K : ℕ} {t e hi : ℝ}
    (N0 : (0:ℝ)<N) (ti : 1≤t) (hi0 : 0<hi) (e0 : 0≤e)
    (Lh : (labelWidth k:ℝ)≤hi*t)
    (W : NativeRateWitness N k D q g t e K) :
    (meshColors k q).card *
      (3*(labelCount N k:ℝ)^2 * 12^4 / ((labelCount N k:ℝ)*level t 1 (e/2))^4)≤
      (40000*3*12^4*hi^2)*t^8/(N:ℝ)^2 := by
  let n := (labelCount N k:ℝ)
  let S := Real.log t
  have tp : 0<t := zero_lt_one.trans_le ti
  have n0 : 0<n := by
    by_contra! h
    have Q : n=0 := le_antisymm h (by unfold n; positivity)
    have H := W.widthCount
    change (N:ℝ)≤n*(labelWidth k:ℝ) at H
    rw [Q,zero_mul] at H
    exact (not_le_of_gt N0) H
  have sN : (N:ℝ)≤n*(hi*t) := W.widthCount.trans (mul_le_mul_of_nonneg_left Lh n0.le)
  have le1 : (1:ℝ)/t≤level t 1 (e/2) := by
    simpa using sub_le_pow ti 1 (by positivity : 0≤e/2)
  have r0 : 0<n/t := div_pos n0 tp
  have numer : ((meshColors k q).card:ℝ)≤40000*t^2 := by
    apply W.meshCount.trans
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact pow_le_pow_left₀ (zero_le_one.trans W.log1) (Real.log_le_self tp.le) 2
  have denom : (n/t)^4≤(n*level t 1 (e/2))^4 := by
    apply pow_le_pow_left₀ r0.le
    rw [div_eq_mul_inv]
    simpa only [one_div] using mul_le_mul_of_nonneg_left le1 n0.le
  calc
    _ ≤ (40000*t^2)*(3*n^2*12^4/(n/t)^4) := by gcongr
    _ = (40000*3*12^4)*t^6/n^2 := by field_simp
    _ ≤ (40000*3*12^4)*t^6/((N:ℝ)/(hi*t))^2 := by
      have nL : (N:ℝ)/(hi*t)≤n := (div_le_iff₀ (mul_pos hi0 tp)).2 sN
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_left₀ (by positivity) nL 2)
    _ = _ := by field_simp

private theorem partial_power {N D k q g K : ℕ} {t e hi η : ℝ}
    (N0 : (0:ℝ)<N) (ti : 1≤t) (hi0 : 0<hi) (e0 : 0≤e)
    (Lh : (labelWidth k:ℝ)≤hi*t) (dLo : (N:ℝ)^(1-η)≤D)
    (W : NativeRateWitness N k D q g t e K) :
    (meshColors k q).card *
      ((g:ℝ)*108^2 / ((g:ℝ)*level t 2 (e/2))^2) ≤
      (40000*108^2*hi)*t^7/(N:ℝ)^(1-η) := by
  let S := Real.log t
  let u := (N:ℝ)^(1-η)
  have tp : 0<t := zero_lt_one.trans_le ti
  have gp : (0:ℝ)<g := by exact_mod_cast (zero_lt_two.trans_le W.g2)
  have up := Real.rpow_pos_of_pos N0 (1-η)
  have lp : 0<(labelWidth k:ℝ) := by exact_mod_cast pow_pos (by decide : 0<(2:ℕ)) k
  have lower : u/(hi*t)≤g := by
    calc
      _ ≤ (D:ℝ)/(hi*t) := div_le_div_of_nonneg_right dLo (by positivity)
      _ ≤ (D:ℝ)/(labelWidth k:ℝ) := div_le_div_of_nonneg_left (by positivity) lp Lh
      _ ≤ _ := W.blockSize
  have norm : (1:ℝ)/t^2≤level t 2 (e/2) := sub_le_pow ti 2 (by positivity)
  have denom : ((g:ℝ)/t^2)^2≤((g:ℝ)*level t 2 (e/2))^2 := by
    apply pow_le_pow_left₀ (by positivity)
    rw [div_eq_mul_inv]
    simpa only [one_div] using mul_le_mul_of_nonneg_left norm gp.le
  have num : ((meshColors k q).card:ℝ)≤40000*t^2 :=
    W.meshCount.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (zero_le_one.trans W.log1) (Real.log_le_self tp.le) 2) (by norm_num))
  calc
    _ ≤ (40000*t^2)*((g:ℝ)*108^2/((g:ℝ)/t^2)^2) := by gcongr
    _ = (40000*108^2)*t^6/(g:ℝ) := by field_simp
    _ ≤ (40000*108^2)*t^6/(u/(hi*t)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) lower
    _ = _ := by unfold u; field_simp

private theorem off_power {N k g : ℕ} {t e η β A : ℝ}
    (N0 : (0:ℝ)<N) (ti : 1≤t) (β0 : 0<β) (e0 : 0≤e) (_A0 : 0≤A)
    (clock : t=rateClock β N)
    (mLo : (N:ℝ)^η/16≤(labelCount N k/g:ℕ))
    (rate : (2048*A*β)*t^4≤(N:ℝ)^η) :
    Real.exp (-(level t 1 e^3*(labelCount N k/g:ℕ)/128))≤(N:ℝ)^(-A) := by
  have tp : 0<t := zero_lt_one.trans_le ti
  have tNorm : 1/t≤level t 1 e := by simpa using sub_le_pow ti 1 e0
  have Qt : (1/t)^3≤level t 1 e^3 := pow_le_pow_left₀ (by positivity) tNorm _
  have m : (0:ℝ)≤(N:ℝ)^η/16 := by positivity
  have E := mul_le_mul Qt mLo m (by have := positive_level tp 1 e; positivity)
  have logEq : Real.log (N:ℝ)=β*t := by rw [clock,rateClock]; field_simp
  rw [Real.rpow_def_of_pos N0]
  apply Real.exp_le_exp.mpr
  have r : A*Real.log (N:ℝ)≤(1/t)^3*((N:ℝ)^η/16)/128 := by
    rw [logEq,one_div,inv_pow,←div_eq_inv_mul,div_div,div_div]
    apply (le_div_iff₀ (by positivity)).2
    nlinarith only [rate]
  nlinarith only [r,E]

private theorem all_scale_count {N : ℕ} {lo hi t : ℝ} (hi0 : 0≤hi) (t1 : 1≤t) :
    ((middleScales N lo hi t).card:ℝ)≤(hi+1)*t := by
  have p (k : ℕ) : k+1≤labelWidth k := by
    induction k with
    | zero => decide
    | succ k ih =>
      have h : 0<labelWidth k := pow_pos (by decide : 0<(2:ℕ)) _
      change (k+1)+1≤(2:ℕ)^(k+1)
      rw [pow_succ]
      change k+1≤(2:ℕ)^k at ih
      change 0<(2:ℕ)^k at h
      omega
  have includes : middleScales N lo hi t⊆Finset.range ⌈hi*t⌉₊ := by
    intro k hk
    have b := (Finset.mem_filter.mp hk).2.2
    have e : ((k+1:ℕ):ℝ)≤hi*t := (by exact_mod_cast p k : ((k+1:ℕ):ℝ)≤(labelWidth k:ℝ)).trans b
    have l : k+1≤⌈hi*t⌉₊ := by exact_mod_cast (e.trans (Nat.le_ceil (hi*t)))
    exact Finset.mem_range.mpr l
  have e : ((middleScales N lo hi t).card:ℝ)≤(⌈hi*t⌉₊:ℕ) := by
    have d := Finset.card_le_card includes
    rw [Finset.card_range] at d
    exact_mod_cast d
  have F := Nat.ceil_lt_add_one (mul_nonneg hi0 (zero_le_one.trans t1))
  linarith only [e,F,t1,mul_add t hi 1]

private theorem power_div_nat {x : ℝ} (xp : 0<x) (a : ℝ) (n : ℕ) :
    x^a/x^n=x^(a-(n:ℝ)) := by
  rw [sub_eq_add_neg,Real.rpow_add xp,Real.rpow_neg xp.le,Real.rpow_natCast,div_eq_mul_inv]

private theorem one_scale_to_B {μ : Measure BinaryLine} [IsProbabilityMeasure μ]
    {a : ℤ} {N : ℕ} {lo hi t s A : ℝ} (s0 : 0≤s)
    (bound : ∀ k∈middleScales N lo hi t,μ.real {y | s<badFraction a N k t y}≤A) :
    μ.real {y | s<nativeB a N lo hi t y}≤(middleScales N lo hi t).card*A := by
  let C := middleScales N lo hi t
  let P := fun k=>{y | s<badFraction a N k t y}
  have E : {y | s<nativeB a N lo hi t y}=⋃ k∈C,P k := by
    ext y
    simp only [Set.mem_ofPred_eq,Set.mem_iUnion,nativeB_excess s0]
    refine exists_congr (fun k=>?_ )
    exact ⟨fun h=>⟨h.1,h.2⟩,fun ⟨h1,h2⟩=>⟨h1,h2⟩⟩
  rw [E]
  calc
    _ ≤ ∑ k∈C,μ.real (P k) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _k∈C,A := Finset.sum_le_sum bound
    _ = _ := by simp [C,Finset.sum_const,nsmul_eq_mul]

/-- The two environmentally rare bands of the original §09 material:
the actual complete three-bin statistic under the same frozen Q-star,
at the exact normalized clock. There are no analytically postulated
moment or mixing inputs. This theorem concerns only the environment;
the original spectral exposure ranges independently over h=1 through h=2. -/
theorem original_native_environment_two_thresholds
    {b₀ bstar ξ β lo hi : ℝ} (b0 : 0<b₀) (b1 : b₀<1) (bs : bstar∈Set.Icc (0:ℝ) 1)
    (ξ1 : 1≤ξ) (β0 : 0<β) (lo0 : 0<lo) (lhi : lo≤hi) (a : ℤ)
    {e d : ℝ} (e0 : 0<e) (d0 : 0<d) :
    let μ := denseMixedMaterial b0 b1 ξ1 bs
    ∀ᶠ N : ℕ in atTop,
      let t := rateClock β N
      μ.real {y | level t 1 e<nativeB a N lo hi t y}≤(N:ℝ)^(-ξ-2+d) ∧
      μ.real {y | level t 2 e<nativeB a N lo hi t y}≤(N:ℝ)^(-ξ+d) := by
  let μ := denseMixedMaterial b0 b1 ξ1 bs
  let K : ℕ := ⌈ξ⌉₊+2
  have Kx : ξ≤(K:ℝ) := (Nat.le_ceil ξ).trans (by unfold K; push_cast; linarith)
  have K0 : (0:ℝ)≤K := by positivity
  let A := 16*(ξ+(K:ℝ)+5)
  have A0 : 0<A := by unfold A; linarith only [ξ1,K0]
  let η := min (1/8:ℝ) (d/A)
  have hη : 0<η := lt_min (by norm_num) (div_pos d0 A0)
  have hη8 : η≤1/8 := min_le_left _ _
  have hη1 : η<1 := hη8.trans_lt (by norm_num)
  have ηd : η*A≤d := (le_div_iff₀ A0).1 (min_le_right _ _)
  have sumA : 4*η*(ξ+(K:ℝ)+5)≤d/4 := by unfold A at ηd; nlinarith only [ηd]
  have hI : η*(ξ+4)≤d/4 := by nlinarith only [sumA, mul_nonneg hη.le (show 0≤3*ξ+4*(K:ℝ)+16 by linarith)]
  have hII : η*(ξ+2)≤d/4 := by nlinarith only [sumA, mul_nonneg hη.le (show 0≤3*ξ+4*(K:ℝ)+18 by linarith)]
  have hIII : 3*η*(K:ℝ)≤d/4 := by nlinarith only [sumA, mul_nonneg hη.le (show 0≤4*ξ+(K:ℝ)+20 by linarith)]
  have hIV : η*(ξ+(K:ℝ))≤d/4 := by nlinarith only [sumA,mul_nonneg hη.le (show 0≤3*ξ+3*(K:ℝ)+20 by linarith)]
  have hi0 : 0<hi := lo0.trans_le lhi
  let Cξ := 4*(4:ℝ)^ξ*bstar+32*(4:ℝ)^ξ*b₀
  have Cξ0 : 0≤Cξ := by have hb := bs.1; unfold Cξ; positivity
  let C_L := 2*(2:ℝ)^K*(1+(K:ℝ)*Cξ)
  have CL0 : 0<C_L := by unfold C_L; positivity
  have tInf := rate_clock_infty β0
  have geom := original_rate_witness_eventually β0 lo0 lhi hη hη1 e0 K
  have rare := clock_pow_subpower β0 hη 8 (show 0<40000*3*12^4*hi^2 by positivity)
  have part := clock_pow_subpower β0 hη 7 (show 0<40000*108^2*hi by positivity)
  have off0 : 0<2048*(ξ+2)*β := mul_pos (mul_pos (by norm_num) (by linarith only [ξ1])) β0
  have off := clock_pow_subpower β0 hη 4 off0
  have coeff0 : 0<(72+C_L)*(hi+1) := by positivity
  have count := clock_pow_subpower β0 (by positivity : 0<d/2) 1 coeff0
  dsimp only
  filter_upwards [geom,tInf.eventually_ge_atTop 1,rare,part,off,count]
    with N G T rar par off coe
  let t := rateClock β N
  let D := cutLength η N
  have t1 : 1≤t := T
  have tp := zero_lt_one.trans_le t1
  have N1 : (1:ℝ)≤N := by exact_mod_cast G.1
  have Np := zero_lt_one.trans_le N1
  have dLo : (N:ℝ)^(1-η)≤D := G.2.1.1
  have dHi : (D:ℝ)≤2*(N:ℝ)^(1-η) := G.2.1.2
  have nup (r s : ℝ) (h : r≤s) : (N:ℝ)^r≤(N:ℝ)^s := Real.rpow_le_rpow_of_exponent_le N1 h
  have μt : μ=denseMixedMaterial b0 b1 ξ1 bs := rfl
  let R := (N:ℝ)^(-ξ-2+d/4)
  let S := (N:ℝ)^(-ξ+d/4)
  have R0 : 0≤R := by positivity
  have S0 : 0≤S := by positivity
  have per (k : ℕ) (km : k∈middleScales N lo hi t) :
      μ.real {y | level t 1 e<badFraction a N k t y}≤72*R ∧
      μ.real {y | level t 2 e<badFraction a N k t y}≤C_L*S := by
    let g := cutGroup D k
    let q := testMesh k t
    let n := (labelCount N k:ℝ)
    let m := labelCount N k/g
    have W : NativeRateWitness N k D q g t e K := G.2.2 k km
    have hk := (Finset.mem_filter.mp km).1
    have hiK := (Finset.mem_filter.mp km).2.2
    have mb := cut_block_bounds Np (by exact_mod_cast W.posD) dLo dHi W.blocksLow W.blocksHigh
    have qpos : 0<n := by
      have nz : n≠0 := by
        intro no
        have x := W.widthCount
        change (N:ℝ)≤n*(labelWidth k:ℝ) at x
        rw [no,zero_mul] at x
        exact (not_le_of_gt Np) x
      exact lt_of_le_of_ne (Nat.cast_nonneg _) nz.symm
    have gp : (0:ℝ)<g := by exact_mod_cast (zero_lt_two.trans_le W.g2)
    have highRem : ((labelCount N k%g:ℕ):ℝ)≤level t 1 e*(labelCount N k:ℝ)/2 := by
      have norm : level t 2 e≤level t 1 e := by
        unfold level
        exact Real.rpow_le_rpow_of_exponent_le t1 (by norm_num; linarith)
      exact W.rem.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right norm (by positivity)) (by norm_num))
    let lowP := (meshColors k q).card*((g:ℝ)*108^2/((g:ℝ)*level t 2 (e/2))^2)
    have volP : lowP≤(N:ℝ)^(-1+2*η) := by
      apply (partial_power Np t1 hi0 e0.le hiK dLo W).trans
      have a : (40000*108^2*hi)*t^7≤(N:ℝ)^η := par
      apply (div_le_div_of_nonneg_right a (by positivity : 0≤(N:ℝ)^(1-η))).trans_eq
      rw [div_eq_mul_inv,←Real.rpow_neg Np.le,←Real.rpow_add Np]
      congr 1
      ring
    have p1 : lowP≤1 := volP.trans ((nup _ 0 (by linarith only [hη8])).trans_eq (Real.rpow_zero _))
    have upper := original_one_scale_upper_band b0 b1 bs ξ1 (a:=a)
      W.posD W.g2 W.dist hk W.qp (zero_lt_one.trans_le W.log1) W.gap
      (positive_level tp 1 e) W.mean highRem (mul_pos qpos (positive_level tp 1 (e/2))) W.qbase W.qfit
    have lower := original_one_scale_lower_band b0 b1 bs ξ1 (a:=a)
      W.posD W.g2 W.dist hk W.qp (zero_lt_one.trans_le W.log1) W.gap
      (positive_level tp 2 e) W.rem W.pack (mul_pos gp (positive_level tp 2 (e/2))) W.rbase W.rfit p1
    have u1 : (8*b₀)*contactEnvelope D (4*N) (ξ+3)≤40*R := by
      have h := bound_contact_power N1 hη.le (show 0≤ξ+3 by linarith) dLo
      calc
        _ ≤ (8*b₀)*(5*(N:ℝ)^(-(ξ+3)+η*((ξ+3)+1))) := mul_le_mul_of_nonneg_left h (by positivity)
        _ ≤ 40*R := by
          unfold R
          have er := nup (-ξ-3+η*(ξ+4)) (-ξ-2+d/4) (by nlinarith only [hI])
          have k := mul_le_mul (show b₀≤1 from b1.le) er (by positivity) (by norm_num)
          rw [show -(ξ+3)+η*((ξ+3)+1)=-ξ-3+η*(ξ+4) by ring]
          nlinarith only [k]
    have u2 : ((2*bstar+4*b₀)*contactEnvelope D (4*N) ξ)*
        ((meshColors k q).card*(3*n^2*12^4/(n*level t 1 (e/2))^4))≤30*R := by
      have hb := bs.1
      have coeff : 0≤2*bstar+4*b₀ := by positivity
      have cv := bound_contact_power N1 hη.le (zero_le_one.trans ξ1) dLo
      have P := (rare_power Np t1 hi0 e0.le hiK W).trans
        ((div_le_div_of_nonneg_right (show (40000*3*12^4*hi^2)*t^8≤(N:ℝ)^η from rar) (sq_nonneg _)).trans_eq
            (power_div_nat Np η 2))
      have cp : (2*bstar+4*b₀)*contactEnvelope D (4*N) ξ≤30*(N:ℝ)^(-ξ+η*(ξ+1)) := by
        have cc : 2*bstar+4*b₀≤6 := by linarith only [bs.2,b1]
        exact (mul_le_mul_of_nonneg_left cv coeff).trans (by
          have h := mul_le_mul_of_nonneg_right cc (show 0≤5*(N:ℝ)^(-ξ+η*(ξ+1)) by positivity)
          nlinarith only [h])
      calc
        _ ≤ (30*(N:ℝ)^(-ξ+η*(ξ+1)))*(N:ℝ)^(η-2) := mul_le_mul cp P (by positivity) (by positivity)
        _ = 30*(N:ℝ)^(-ξ-2+η*(ξ+2)) := by rw [mul_assoc,←Real.rpow_add Np]; congr 2; ring
        _ ≤ 30*R := mul_le_mul_of_nonneg_left (nup _ _ (by nlinarith only [hII])) (by norm_num)
    have u3 : 2*Real.exp (-(level t 1 e^3*(m:ℝ)/128))≤2*R := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact (off_power Np t1 β0 e0.le (by linarith : 0≤ξ+2) rfl mb.1 off).trans
        (nup _ _ (by linarith only [d0]))
    have l1 : ((m:ℝ)^K)*lowP^K≤(2:ℝ)^K*S := by
      calc
        _ ≤ (2*(N:ℝ)^η)^K*((N:ℝ)^(-1+2*η))^K := mul_le_mul
          (pow_le_pow_left₀ (by positivity) mb.2 _) (pow_le_pow_left₀ (by unfold lowP; positivity) volP _)
          (by unfold lowP; positivity) (by positivity)
        _ = (2:ℝ)^K*(N:ℝ)^(-(K:ℝ)+3*η*(K:ℝ)) := by
          rw [mul_pow,←Real.rpow_natCast ((N:ℝ)^η),←Real.rpow_natCast ((N:ℝ)^(-1+2*η)),
            ←Real.rpow_mul Np.le,←Real.rpow_mul Np.le,mul_assoc,←Real.rpow_add Np]
          congr 2
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (nup _ _ (by nlinarith only [hIII,Kx])) (by positivity)
    have l2 : ((m:ℝ)^K)*((K:ℝ)*mixCharge b₀ bstar ξ D)≤(2:ℝ)^K*((K:ℝ)*Cξ*S) := by
      have co := mix_power Np (zero_le_one.trans ξ1) b0.le bs.1 dLo
      have ch : 0≤mixCharge b₀ bstar ξ D := by
        have hb := bs.1
        unfold mixCharge C186Mixed.gain
        positivity
      calc
        _ ≤ (2*(N:ℝ)^η)^K*((K:ℝ)*(Cξ*(N:ℝ)^(-ξ+η*ξ))) := mul_le_mul
          (pow_le_pow_left₀ (by positivity) mb.2 _) (mul_le_mul_of_nonneg_left co K0) (by positivity) (by positivity)
        _ = (2:ℝ)^K*((K:ℝ)*Cξ*(N:ℝ)^(-ξ+η*(ξ+(K:ℝ)))) := by
          rw [mul_pow,←Real.rpow_natCast ((N:ℝ)^η),←Real.rpow_mul Np.le]
          have l : (N:ℝ)^(η*(K:ℝ))*(N:ℝ)^(-ξ+η*ξ)=(N:ℝ)^(-ξ+η*(ξ+(K:ℝ))) := by
            rw [←Real.rpow_add Np]
            congr 1
            ring
          rw [←l]
          ring
        _ ≤ _ := by
          have r := nup (-ξ+η*(ξ+(K:ℝ))) (-ξ+d/4) (by linarith only [hIV])
          gcongr
    refine ⟨?_,?_⟩
    · apply upper.trans
      nlinarith only [u1,u2,u3]
    · change μ.real {y | level t 2 e<badFraction a N k t y} ≤
        2*(m:ℝ)^K*(lowP^K+(K:ℝ)*mixCharge b₀ bstar ξ D) at lower
      apply lower.trans
      unfold C_L
      nlinarith only [l1,l2]
  have wCnt := all_scale_count hi0.le t1 (lo:=lo) (N:=N)
  have cUp : (middleScales N lo hi t).card*72≤(N:ℝ)^(d/2) := by
    have p := mul_le_mul_of_nonneg_right wCnt (show (0:ℝ)≤72 by norm_num)
    have z := mul_le_mul_of_nonneg_right (show (72:ℝ)≤72+C_L by linarith only [CL0])
      (show 0≤(hi+1)*t by positivity)
    rw [pow_one] at coe
    nlinarith only [p,z,coe]
  have cLow : (middleScales N lo hi t).card*C_L≤(N:ℝ)^(d/2) := by
    have p := mul_le_mul_of_nonneg_right wCnt CL0.le
    have z := mul_le_mul_of_nonneg_right (show C_L≤72+C_L by linarith)
      (show 0≤(hi+1)*t by positivity)
    rw [pow_one] at coe
    nlinarith only [p,z,coe]
  constructor
  · have p := one_scale_to_B (a:=a) (μ:=μ) (positive_level tp 1 e).le (fun k hk=>(per k hk).1)
    refine p.trans ?_
    calc
      _ = ((middleScales N lo hi t).card*72)*R := by ring
      _ ≤ (N:ℝ)^(d/2)*R := mul_le_mul_of_nonneg_right cUp R0
      _ = (N:ℝ)^(-ξ-2+3*d/4) := by unfold R; rw [←Real.rpow_add Np]; congr 1; ring
      _ ≤ _ := nup _ _ (by linarith only [d0])
  · have p := one_scale_to_B (a:=a) (μ:=μ) (positive_level tp 2 e).le (fun k hk=>(per k hk).2)
    refine p.trans ?_
    calc
      _ = ((middleScales N lo hi t).card*C_L)*S := by ring
      _ ≤ (N:ℝ)^(d/2)*S := mul_le_mul_of_nonneg_right cLow S0
      _ = (N:ℝ)^(-ξ+3*d/4) := by unfold S; rw [←Real.rpow_add Np]; congr 1; ring
      _ ≤ _ := nup _ _ (by linarith only [d0])

end C186Tail
