module
public import C186DenseCost.DenseScale
public import C186SparseExp.Batch

@[expose] public section

/-! §9, the original dense branch only. At every length sufficiently large
the same physical material gives the actual ξ+2 upper on log cost. -/
noncomputable section
namespace C186DenseCost
open Classical Set Filter MeasureTheory C186AR C186AS C186AT C186AZ C186BB C186BC C186BD C186AV C186AO C186AP
open scoped Topology ENNReal C186AR C186AS
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

private theorem weight_identity {bstar ξ : ℝ} (bs : bstar∈Icc (0:ℝ) 1) (ξ0 : 0≤ξ)
    (J N : ℕ) :
    let T := (denseWidth J:ℝ)
    let S := (partialWidth J:ℝ)
    fittedTileMass (denseWidth J) (partialWidth J) N (denseTheta bs ξ0 J)=
      ((bstar*Real.exp (-128)/512)*T^(-(ξ+2))/(((J:ℝ)+1)^2*S^6))*
        (1-4/((N/partialWidth J-1:ℕ):ℝ)) := by
  dsimp only
  let T := (denseWidth J:ℝ)
  let S := (partialWidth J:ℝ)
  have Tp : 0<T := by unfold T denseWidth;positivity
  have Sp : 0<S := by change (0:ℝ)<(partialWidth J:ℝ); exact_mod_cast partial_width_pos J
  have eq : T^(-1-ξ)=T^(-(ξ+2))*T := by
    calc
      _=T^(-(ξ+2)+1) := by congr 1; ring
      _=_ := by rw [Real.rpow_add Tp,Real.rpow_one]
  apply congrArg (fun z=>z*(1-4/((N/partialWidth J-1:ℕ):ℝ)))
  change T*(bstar*(1/((J:ℝ)+1)^2)*T^(-1-ξ))/4*
    (Real.exp (-128)/128/(T^2*S^6)) =
      bstar*Real.exp (-128)/512*T^(-(ξ+2))/(((J:ℝ)+1)^2*S^6)
  rw [eq]
  field_simp [Tp.ne',Sp.ne']
  ring

private theorem late_quarter {b₀ bstar : ℝ} :
    ∀ᶠ J : ℕ in atTop,completePrefixCost b₀ bstar J≤1/4 := by
  have h := (complete_prefix_cost_tendsto b₀ bstar).eventually
    (gt_mem_nhds (ENNReal.ofReal_pos.mpr (show 0<(1/4:ℝ) by norm_num)))
  filter_upwards [h] with J hJ
  exact (ENNReal.ofReal_le_ofReal_iff (by norm_num : 0≤(1/4:ℝ))).mp hJ.le

private theorem dyadic_dense_charge {b₀ bstar ξ ζ : ℝ} (bs : bstar∈Icc (0:ℝ) 1)
    (star : 0<bstar) (ξ0 : 0≤ξ) (zp : 0<ζ) :
    ∀ᶠ J : ℕ in atTop,∀ N : ℕ,horizonScale J≤N → N≤2*horizonScale J →
      (N:ℝ)^(-(ξ+2+ζ)) ≤
        fittedTileMass (denseWidth J) (partialWidth J) N (denseTheta bs ξ0 J)*
          (1-2*completePrefixCost b₀ bstar J) := by
  let c := bstar*Real.exp (-128)/2048*(4:ℝ)^(-(ξ+2))
  have cp : 0<c := by unfold c; positivity
  have p := (poly_dyadic_small zp 14).eventually (gt_mem_nhds (show 0<c/64 by positivity))
  filter_upwards [p,size_eventually,late_quarter (b₀:=b₀) (bstar:=bstar),
    eventually_ge_atTop (2:ℕ)] with J pp sz late j2
  intro N hN _hN
  let S := (partialWidth J:ℝ)
  let T := (denseWidth J:ℝ)
  let D := ((J:ℝ)+1)^2*S^6
  let v := 1-4/((N/partialWidth J-1:ℕ):ℝ)
  let e := completePrefixCost b₀ bstar J
  have Hp : 0<(horizonScale J:ℝ) := by unfold horizonScale;positivity
  have Tp : 0<T := by unfold T denseWidth;positivity
  have Np : 0<(N:ℝ) := Hp.trans_le (by exact_mod_cast hN)
  have Sp : 0<S := by change (0:ℝ)<(partialWidth J:ℝ); exact_mod_cast partial_width_pos J
  have Dp : 0<D := by unfold D;positivity
  have dj : (partialWidth J:ℝ)^6≤64*((J:ℝ)+1)^12 := by
    have p' := pow_le_pow_left₀ (Nat.cast_nonneg _) (width_poly j2) 6
    rw [mul_pow,←pow_mul] at p'
    norm_num at p'
    exact p'
  have Dj : D≤64*((J:ℝ)+1)^14 := by
    have hh := mul_le_mul_of_nonneg_left dj (sq_nonneg ((J:ℝ)+1))
    change ((J:ℝ)+1)^2*(partialWidth J:ℝ)^6≤_
    have eq : ((J:ℝ)+1)^2*(64*((J:ℝ)+1)^12)=64*((J:ℝ)+1)^14 := by ring
    exact hh.trans_eq eq
  have pq : ((J:ℝ)+1)^14<c/64*(horizonScale J:ℝ)^ζ :=
    (div_lt_iff₀ (Real.rpow_pos_of_pos Hp _)).mp pp
  have Npow : (horizonScale J:ℝ)^ζ≤(N:ℝ)^ζ :=
    Real.rpow_le_rpow Hp.le (by exact_mod_cast hN) zp.le
  have DN : D≤c*(N:ℝ)^ζ := Dj.trans (by
    have q := mul_lt_mul_of_pos_left pq (show 0<(64:ℝ) by norm_num)
    have r := mul_le_mul_of_nonneg_left Npow cp.le
    linarith only [q,r])
  have Tfit : T≤4*(N:ℝ) := by
    change (denseWidth J:ℝ)≤4*(N:ℝ)
    unfold denseWidth
    push_cast
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact_mod_cast hN
  have powT := Real.rpow_le_rpow_of_nonpos Tp Tfit (show -(ξ+2)≤0 by linarith)
  rw [Real.mul_rpow (by norm_num : 0≤(4:ℝ)) Np.le] at powT
  have n64 : 64*partialWidth J≤N := sz.trans hN
  have nt : 64≤N/partialWidth J := (Nat.le_div_iff_mul_le (partial_width_pos J)).mpr n64
  have nt' : (8:ℝ)≤((N/partialWidth J-1:ℕ):ℝ) := by exact_mod_cast (by omega : 8≤N/partialWidth J-1)
  have hv : 1/2≤v := by
    unfold v
    have l : (4:ℝ)/((N/partialWidth J-1:ℕ):ℝ)≤1/2 :=
      (div_le_iff₀ (by linarith only [nt'])).mpr (by linarith only [nt'])
    linarith only [l]
  have he : 1/2≤1-2*e := by change completePrefixCost b₀ bstar J≤1/4 at late; dsimp [e]; linarith only [late]
  have half : (1/4:ℝ)≤v*(1-2*e) := by
    have q := mul_le_mul hv he (by norm_num : 0≤(1/2:ℝ)) (by linarith only [hv])
    norm_num at q
    exact q
  have bare : 0≤(bstar*Real.exp (-128)/512)*T^(-(ξ+2))/D := by positivity
  have simple : c*(N:ℝ)^(-(ξ+2))/D ≤
      ((bstar*Real.exp (-128)/512)*T^(-(ξ+2))/D)*(1/4) := by
    apply (div_le_iff₀ Dp).mpr
    rw [show ((bstar*Real.exp (-128)/512)*T^(-(ξ+2))/D)*(1/4)*D =
      (bstar*Real.exp (-128)/2048)*T^(-(ξ+2)) by field_simp; ring]
    unfold c
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left powT (by positivity)
  have front : (N:ℝ)^(-(ξ+2+ζ))≤c*(N:ℝ)^(-(ξ+2))/D := by
    have h : c*(N:ℝ)^(-(ξ+2))/(c*(N:ℝ)^ζ)≤c*(N:ℝ)^(-(ξ+2))/D :=
      (div_le_div_iff_of_pos_left (mul_pos cp (Real.rpow_pos_of_pos Np _))
        (mul_pos cp (Real.rpow_pos_of_pos Np _)) Dp).mpr DN
    apply le_trans _ h
    have ee : -(ξ+2+ζ)=-(ξ+2)-ζ := by ring
    rw [ee,Real.rpow_sub Np]
    field_simp
    exact le_rfl
  rw [weight_identity bs ξ0]
  change (N:ℝ)^(-(ξ+2+ζ))≤
    ((bstar*Real.exp (-128)/512)*T^(-(ξ+2))/D)*v*(1-2*e)
  rw [mul_assoc]
  exact (front.trans simple).trans (mul_le_mul_of_nonneg_left half bare)

private theorem guard_mono {C v t T : ℝ} (Cp : 0≤C) (h : t≤T) :
    literalGuardLength C t v≤literalGuardLength C T v := by
  unfold literalGuardLength
  have l : C*(t+1+v)≤C*(T+1+v) := mul_le_mul_of_nonneg_left (by linarith) Cp
  gcongr

private theorem dense_zero_batch {U ell : ℕ→ℝ} {N r : ℕ→ℕ} {a d h ζ : ℝ}
    (ap : 0<a) (dp : 0<d) (h1 : 1≤h) (zp : 0<ζ)
    (e : Tendsto ell atTop atTop) (defell : ∀ k,ell k=Real.log (N k:ℝ))
    (Up : ∀ᶠ k in atTop,0<U k)
    (u : Tendsto (fun k=>Real.log (U k)/Real.log (ell k)) atTop (𝓝 h))
    (rk : Tendsto (fun k=>(r k:ℝ)*Real.log (ell k)/ell k) atTop (𝓝 d)) :
    ∀ᶠ k in atTop,(N k:ℝ)^(-ζ)≤(1-Real.exp (-(a*U k/(r k:ℝ))))^r k := by
  let W := fun k=>min (U k) (ell k)*ell k
  have ep : ∀ᶠ k in atTop,0<ell k := e.eventually_gt_atTop 0
  have wp : ∀ᶠ k in atTop,0<W k := by
    filter_upwards [Up,ep] with k uk ek
    exact mul_pos (lt_min uk ek) ek
  have self : Tendsto (fun k=>Real.log (ell k)/Real.log (ell k)) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [e.eventually_gt_atTop 1] with k pk
    rw [div_self (Real.log_pos pk).ne']
  have m : Tendsto (fun k=>min (Real.log (U k)/Real.log (ell k)) (Real.log (ell k)/Real.log (ell k)))
      atTop (𝓝 1) := by
    simpa only [min_eq_right h1] using u.min self
  have wl : Tendsto (fun k=>Real.log (W k)/Real.log (ell k)) atTop (𝓝 2) := by
    refine (show Tendsto _ atTop (𝓝 (2:ℝ)) from by
      simpa only [show (1:ℝ)+1=2 by norm_num] using m.add self).congr' ?_
    filter_upwards [Up,e.eventually_gt_atTop 1] with k uk ek
    have epos : 0<ell k := zero_lt_one.trans ek
    have eq : Real.log (min (U k) (ell k))=min (Real.log (U k)) (Real.log (ell k)) := by
      rcases le_total (U k) (ell k) with a|a
      · rw [min_eq_left a,min_eq_left (Real.log_le_log uk a)]
      · rw [min_eq_right a,min_eq_right (Real.log_le_log epos a)]
    unfold W
    rw [Real.log_mul (lt_min uk epos).ne' epos.ne',eq,add_div,min_div_div_right (Real.log_pos ek).le]
  obtain ⟨xp,bl⟩ := C186SparseExp.calibrated_batch_all_exposure (S:=ell) (U:=W) ap dp
    (by norm_num : (2:ℝ)≤2) e ep wp self wl rk
  rw [show -(d*(2-2))=0 by ring] at bl
  filter_upwards [xp,e.eventually_gt_atTop 0,Up,bl.eventually (lt_mem_nhds (neg_lt_zero.mpr zp))]
    with k xk ek uk lim
  have Np : (0:ℝ)<N k := by
    rw [defell] at ek
    by_contra! h; have z : (N k:ℝ)=0 := le_antisymm h (Nat.cast_nonneg _); simp [z] at ek
  have rp : 0<(r k:ℝ) := by
    by_contra! h
    have rzero : (r k:ℝ)=0 := le_antisymm h (Nat.cast_nonneg _)
    simp [rzero] at xk
  have bx : 0<1-Real.exp (-(a*W k/(ell k*(r k:ℝ)))) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos xk))
  have A : (N k:ℝ)^(-ζ)≤(1-Real.exp (-(a*W k/(ell k*(r k:ℝ)))))^r k := by
    apply (Real.log_le_log_iff (Real.rpow_pos_of_pos Np _) (pow_pos bx _)).mp
    rw [Real.log_rpow Np,←defell]
    exact ((lt_div_iff₀ ek).mp lim).le
  have xx : a*W k/(ell k*(r k:ℝ))≤a*U k/(r k:ℝ) := by
    unfold W
    have m := mul_le_mul_of_nonneg_left (min_le_left (U k) (ell k)) ap.le
    apply (div_le_div_iff₀ (mul_pos ek rp) rp).mpr
    have z := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right m ek.le) rp.le
    nlinarith only [z]
  exact A.trans (pow_le_pow_left₀ bx.le (sub_le_sub_left (Real.exp_le_exp.mpr (neg_le_neg xx)) _) _)

/-- True native dense environmental arm, for every length of every
tending-to-infinity sequence (not only fitted horizons), with the
original calibrated physical count and for 1≤h≤2 including h=1.
This is one attainable log-cost upper, not a matching converse. -/
theorem native_dense_log_cost_all_exposure {b₀ ξ : ℝ} (b0 : 0<b₀) (b1 : b₀<1) (ξ1 : 1≤ξ)
    {bstar : ℝ} (bs : bstar∈Icc (0:ℝ) 1) (star : 0<bstar) (a : ℤ)
    {u v γmax d h : ℝ} (u0 : 0<u) (uv : u<v)
    (g0 : 0≤γmax) (g1 : γmax≤1) (drift : u<(1-γmax)*(u+v)/2) (dp : 0<d)
    (exposure : h∈Icc (1:ℝ) 2)
    {N r : ℕ→ℕ} {t γ : ℕ→ℝ} (Ninf : Tendsto N atTop atTop)
    (noise : ∀ᶠ k in atTop,0≤γ k ∧ γ k≤γmax)
    (time : Tendsto (fun k=>t k/Real.log (N k:ℝ)) atTop (𝓝 (C186AJ.kappa 0 u v)⁻¹))
    (expo : Tendsto (fun k=>Real.log ((N k:ℝ)*Real.exp (-(C186AJ.kappa (γ k) u v)*t k))/Real.log (t k))
      atTop (𝓝 h))
    (rank : Tendsto (fun k=>(r k:ℝ)*Real.log (Real.log (N k:ℝ))/Real.log (N k:ℝ)) atTop (𝓝 d)) :
    let P := denseMixedMaterial b0 b1 ξ1 bs
    let p := fun k=>(actualObservedWindow (P.map (view a (N k))) (γ k)).real
      {x | r k≤countLow u v (Real.exp (-t k)) x}
    ∀ ε>0,∀ᶠ k in atTop,(N k:ℝ)^(-(ξ+2+ε))≤p k ∧
      -Real.log (p k)/Real.log (N k:ℝ)≤ξ+2+ε := by
  dsimp only
  intro ε ep
  let ξ0 := zero_le_one.trans ξ1
  let β := C186AJ.kappa 0 u v
  let J := fun k=>Nat.log 2 (N k)
  let ell := fun k=>Real.log (N k:ℝ)
  let U := fun k=>(N k:ℝ)*Real.exp (-(C186AJ.kappa (γ k) u v)*t k)
  have βp : 0<β := (C186AJ.root_spec (γ:=0) le_rfl (by norm_num) u0 (by linarith)).1
  have vp : 0≤v := (u0.trans uv).le
  have Jinf : Tendsto J atTop atTop := by
    refine tendsto_atTop.2 fun j=>?_ 
    filter_upwards [Ninf.eventually_ge_atTop ((2:ℕ)^j)] with k h
    exact Nat.le_log_of_pow_le (by norm_num) h
  have br : ∀ᶠ k in atTop,horizonScale (J k)≤N k ∧ N k≤2*horizonScale (J k) := by
    filter_upwards [Ninf.eventually_ge_atTop 1] with k n
    refine ⟨Nat.pow_log_le_self 2 (by omega),?_⟩
    have p := (Nat.lt_pow_succ_log_self (b:=2) (by norm_num) (N k)).le
    simpa only [J,horizonScale,Nat.pow_succ,mul_comm] using p
  have ellinf := (dyadic_physical_log_scales Jinf br).1
  have ⟨tinf,bounds⟩ := calibrated_time_and_rank_bounds βp dp Jinf br time rank
  have Up : ∀ᶠ k in atTop,0<U k := by
    filter_upwards [Ninf.eventually_ge_atTop 1] with k n
    unfold U
    exact mul_pos (by exact_mod_cast (show 0<N k by omega)) (Real.exp_pos _)
  have Ulog := calibrated_exposure_time ellinf (inv_pos.mpr βp) time expo
  obtain ⟨c,C,t₀,cp,Cp,sharp⟩ := original_guarded_sharp_completed u0 uv g0 g1 drift
  have batch := dense_zero_batch (N:=N) (a:=c/128) (ζ:=ε/2) (by positivity) dp exposure.1
    (by positivity) ellinf (fun _=>rfl) Up Ulog rank
  have charge := Jinf.eventually (dyadic_dense_charge (b₀:=b₀) bs star ξ0 (ζ:=ε/2) (by positivity))
  have fit := Jinf.eventually fits_eventually
  have enoughS := Jinf.eventually size_eventually
  have enoughR := Jinf.eventually rank_room_eventually
  have start := Jinf.eventually (start_eventually bs ξ0)
  have late := Jinf.eventually (late_quarter (b₀:=b₀) (bstar:=bstar))
  have fitB := Jinf.eventually (guarded_boxes_log_gain Cp (show 0<β/2 by positivity) vp)
  filter_upwards [br,noise,tinf.eventually_ge_atTop t₀,bounds,batch,charge,fit,enoughS,enoughR,start,late,
    fitB,ellinf.eventually_gt_atTop 0] with k brk ng tt tb bat ch fitj sJ rJ sj lj gj lg
  let j := J k
  let S := partialWidth j
  let B := literalGuardLength C (t k) v
  let R := r k
  let n := ((N k/S-1)/4)/2
  let m := (n*(S/B))/R
  let s := t k+2+max u v
  let z := (N k:ℝ)
  have N0 : 0<N k := (show 0<horizonScale j by unfold horizonScale;positivity).trans_le brk.1
  have zp : 0<z := by change (0:ℝ)<(N k:ℝ); exact_mod_cast N0
  have sp : 0<S := partial_width_pos j
  have B0 : 0<B := by unfold B literalGuardLength; omega
  have Bs : B≤S := (guard_mono Cp.le tb.1).trans (gj (N k) brk.1 brk.2).2.1
  have rp : 0<R := tb.2.1
  have rle : R≤j := by exact_mod_cast tb.2.2
  have sz : 64*S≤N k := sJ.trans brk.1
  have large : 128*R*B≤N k :=
    (Nat.mul_le_mul (Nat.mul_le_mul_left 128 rle) Bs).trans (rJ.trans brk.1)
  obtain ⟨pack,full⟩ := dense_batches sp B0 rp Bs sz large
  have full' : z≤(128:ℝ)*(B:ℝ)*(R:ℝ)*(m:ℝ) := by
    change (N k:ℝ)≤(128:ℝ)*(B:ℝ)*(R:ℝ)*(m:ℝ)
    exact_mod_cast (show N k≤128*B*R*m from full)
  have cover : 2*N k≤denseWidth j := by
    have cap : N k≤2*horizonScale j := brk.2
    change 2*N k≤4*horizonScale j
    omega
  have tile : 4≤N k/S-1 := by have h := (Nat.le_div_iff_mul_le sp).mpr sz; omega
  have sharp' := sharp (γ k) ng.1 ng.2 (t k) tt
  have slope : c/128*U k/(R:ℝ)≤trialProb (γ k) u v s B*(m:ℝ) := by
    have rr : (0:ℝ)<R := by exact_mod_cast rp
    have coeff : 0≤c*Real.exp (-(C186AJ.kappa (γ k) u v)*t k) := by positivity
    have a := mul_le_mul_of_nonneg_left full' coeff
    have b : c/128*U k/(R:ℝ)≤
        (c*(B:ℝ)*Real.exp (-(C186AJ.kappa (γ k) u v)*t k))*(m:ℝ) := by
      apply (div_le_iff₀ rr).mpr
      unfold U
      linarith only [show c/128*((N k:ℝ)*Real.exp (-(C186AJ.kappa (γ k) u v)*t k))*(128:ℝ)≤
        c*(B:ℝ)*Real.exp (-(C186AJ.kappa (γ k) u v)*t k)*(m:ℝ)*(R:ℝ)*128 by
          have e : c*Real.exp (-(C186AJ.kappa (γ k) u v)*t k)*z=
              c/128*((N k:ℝ)*Real.exp (-(C186AJ.kappa (γ k) u v)*t k))*128 := by unfold z;ring
          rw [←e]
          convert a using 1; ring]
    exact b.trans (mul_le_mul_of_nonneg_right sharp'.1 (Nat.cast_nonneg _))
  have x0 : 0≤c/128*U k/(R:ℝ) := by unfold U; positivity
  have batle : z^(- (ε/2))≤(1-Real.exp (-(trialProb (γ k) u v s B*(m:ℝ))))^R :=
    bat.trans (pow_le_pow_left₀ (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr x0)))
      (sub_le_sub_left (Real.exp_le_exp.mpr (neg_le_neg slope)) _) _)
  have charge' := ch (N k) brk.1 brk.2
  have p := dense_physical_finite_lower b0 b1 ξ1 bs a (J:=j) (N:=N k) (B:=B) (r:=R) (m:=m)
    (γ:=γ k) (u:=u) (v:=v) (t:=t k) (s:=s) fitj N0 cover
    (sj (N k) brk.2) tile (lj.trans (by norm_num)) B0 pack ng.1 (ng.2.trans g1) sharp'.2
  have pp := mul_le_mul charge' batle (Real.rpow_nonneg zp.le _) (le_trans (Real.rpow_nonneg zp.le _) charge')
  rw [←Real.rpow_add zp,show -(ξ+2+ε/2) + -(ε/2)= -(ξ+2+ε) by ring] at pp
  rw [←neg_mul] at pp
  have result := pp.trans p
  refine ⟨result,?_⟩
  have h := Real.log_le_log (Real.rpow_pos_of_pos zp _) result
  rw [Real.log_rpow zp] at h
  apply (div_le_iff₀ lg).mpr
  change -Real.log _≤(ξ+2+ε)*Real.log z
  linarith only [h]

end C186DenseCost
