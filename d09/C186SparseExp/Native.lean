module
public import C186BD.StationaryFrame
public import C186SparseExp.Batch

@[expose] public section


/-! Original §06A sparse partial tier: actual stationary observation
probability at arbitrary true dyadic bracketing, then fixed depth
followed by optimization across depths of the same material. -/
namespace C186SparseExp
open Set Filter MeasureTheory C186BD C186AR C186AS C186AT C186AV C186AO C186AP C186AX C186AZ
  C186BA C186BB C186BC
open scoped Classical ENNReal Topology BigOperators C186AR C186AS
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

private theorem guard_mono {C v t T : ℝ} (Cp : 0≤C) (h : t≤T) :
    literalGuardLength C t v≤literalGuardLength C T v := by
  unfold literalGuardLength
  have l : C*(t+1+v)≤C*(T+1+v) := mul_le_mul_of_nonneg_left (by linarith) Cp
  gcongr

private theorem capacity_anti {R : ℕ} (A : Config R) (W : ℕ) {B B' : ℕ}
    (B0 : 0<B) (h : B≤B') : packedCapacity A W B'≤packedCapacity A W B := by
  unfold packedCapacity
  exact Nat.mul_le_mul_left _ (Nat.div_le_div_left h B0)

private theorem horizon_exponent_transfer {H N : ℕ} (H0 : 0<H) (HN : H≤N) {e : ℝ} (en : e≤0) :
    (N:ℝ)^e≤(H:ℝ)^e :=
  Real.rpow_le_rpow_of_nonpos (by exact_mod_cast H0) (by exact_mod_cast HN) en

/-- Fixed positive depth: genuine current likelihood for the original
measured stationary binary material at E=exp(-t). The actual loss is
η+2/R+d*(2-h) up to the prescribed arbitrary slack, not a new law
selected along a subsequence. -/
private theorem native_sparse_fixed_depth_all_exposure {b₀ η : ℝ} (b0 : 0<b₀) (b1 : b₀<1) (η1 : 1≤η)
    {bstar ξ : ℝ} (bs : bstar∈Icc (0:ℝ) 1) (hξ : 0≤ξ)
    (Q : (j : ℕ)→Measure (Grain (denseWidth j))) [∀ j,IsProbabilityMeasure (Q j)]
    (a : ℤ) {u v γmax d h ζ : ℝ} (u0 : 0<u) (uv : u<v)
    (g0 : 0≤γmax) (g1 : γmax≤1) (drift : u<(1-γmax)*(u+v)/2) (dp : 0<d) (exposure : h∈Icc (1:ℝ) 2) (ζp : 0<ζ)
    {R : ℕ} (R0 : 0<R) {J N r : ℕ→ℕ} {t γ : ℕ→ℝ}
    (Jinf : Tendsto J atTop atTop)
    (bracket : ∀ᶠ k in atTop,horizonScale (J k)≤N k ∧ N k≤2*horizonScale (J k))
    (noise : ∀ᶠ k in atTop,0≤γ k ∧ γ k≤γmax)
    (time : Tendsto (fun k=>t k/Real.log (N k:ℝ)) atTop (𝓝 (C186AJ.kappa 0 u v)⁻¹))
    (expo : Tendsto (fun k=>Real.log ((N k:ℝ)*Real.exp (-(C186AJ.kappa (γ k) u v)*t k))/Real.log (t k))
      atTop (𝓝 h))
    (rank : Tendsto (fun k=>(r k:ℝ)*Real.log (Real.log (N k:ℝ))/Real.log (N k:ℝ)) atTop (𝓝 d)) :
    let P := nativeMaterial b0 b1 (zero_le_one.trans η1) bs hξ Q
    ∀ᶠ k in atTop,topCoverFloor/8*(N k:ℝ)^(-(η+2/(R:ℝ)+d*(2-h)+2*ζ))≤
      (actualObservedWindow (P.map (view a (N k))) (γ k)).real {x | r k≤countLow u v (Real.exp (-t k)) x} := by
  dsimp only
  let η0 : 0≤η := zero_le_one.trans η1
  let P := nativeMaterial b0 b1 η0 bs hξ Q
  let β := C186AJ.kappa 0 u v
  let ell := fun k=>Real.log (N k:ℝ)
  let S := fun k=>(partialWidth (J k):ℝ)
  let U := fun k=>(N k:ℝ)*Real.exp (-(C186AJ.kappa (γ k) u v)*t k)
  have βp : 0<β := (C186AJ.root_spec (γ:=0) le_rfl (by norm_num) u0 (by linarith)).1
  have vp : 0≤v := (u0.trans uv).le
  let _ : IsProbabilityMeasure P := native_material_probability b0 b1 η0 bs hξ Q
  have ⟨ellinf,Slog⟩ := dyadic_physical_log_scales Jinf bracket
  have ⟨tinf,bounds⟩ := calibrated_time_and_rank_bounds βp dp Jinf bracket time rank
  obtain ⟨c,C,t₀,cp,Cp,sharp⟩ := original_guarded_sharp_completed u0 uv g0 g1 drift
  let b := c*prefixFraction/1536
  have bp : 0<b := div_pos (mul_pos cp prefix_fraction_pos) (by norm_num)
  have Sp : ∀ᶠ k in atTop,0<S k := Filter.Eventually.of_forall fun _=>by
    change (0:ℝ)<(partialWidth (J _):ℝ)
    exact_mod_cast partial_width_pos _
  have Up : ∀ᶠ k in atTop,0<U k := by
    filter_upwards [bracket] with k h
    have N0 := (show 0<horizonScale (J k) by unfold horizonScale;positivity).trans_le h.1
    exact mul_pos (by exact_mod_cast N0) (Real.exp_pos _)
  have Ulog := calibrated_exposure_time ellinf (inv_pos.mpr βp) time expo
  let x := fun k=>b*U k/(S k*(r k:ℝ))
  have ⟨xp,Blim⟩ := calibrated_batch_all_exposure bp dp exposure.2 ellinf Sp Up Slog Ulog rank
  have batch : ∀ᶠ k in atTop,(N k:ℝ)^(-(d*(2-h)+ζ))≤(1-Real.exp (-x k))^r k := by
    filter_upwards [xp,ellinf.eventually_gt_atTop 0,Blim.eventually
      (lt_mem_nhds (show -(d*(2-h)+ζ)< -(d*(2-h)) by linarith)),bracket] with k xk e h B
    have en := (lt_div_iff₀ e).mp h
    have N0 : (0:ℝ)<N k := by
      exact_mod_cast ((show 0<horizonScale (J k) by unfold horizonScale;positivity).trans_le B.1)
    have p : 0<1-Real.exp (-x k) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos xk))
    apply Real.log_le_log_iff (Real.rpow_pos_of_pos N0 _) (pow_pos p _) |>.mp
    rw [Real.log_rpow N0]
    exact en.le
  have frame := Jinf.eventually (native_singleton_retained_power b0 b1 η1 ζp R0 bs hξ Q a)
  have cap := Jinf.eventually dyadic_window_capacity_inputs
  have gain := Jinf.eventually (guarded_boxes_log_gain Cp (show 0<β/2 by positivity) vp)
  have size := Jinf.eventually (dyadic_linear_ranks_fit Cp (show 0<β/2 by positivity) vp
    (by norm_num : (0:ℝ)≤1) R)
  filter_upwards [Jinf.eventually_ge_atTop 2,bracket,noise,tinf.eventually_ge_atTop t₀,
    bounds,batch,frame,cap,gain,size] with k j2 hn ng tt bd bat fr ca ga sz
  let H := horizonScale (J k)
  let A := nativeConfigs b0 b1 η0 (J k) R
  let B := literalGuardLength C (t k) v
  let B' := literalGuardLength C (Real.log (N k:ℝ)/(β/2)) v
  let W : Unit→ℕ := fun _=>H
  let w : Unit→ℤ := fun _=>a
  have B0 : 0<B := by unfold B literalGuardLength;omega
  have sw : A.width=partialWidth (J k) := (native_configs_scales b0 b1 η0 j2 R).1
  have aa : B'≤A.width := by
    rw [sw]
    exact (ga (N k) hn.1 hn.2).2.1
  have qq : B≤B' := guard_mono Cp.le bd.1
  have sz' : r k≤packedCapacity A H B' := sz (N k) (r k) hn.1 hn.2 (by simpa using bd.2.2) A sw
  have run : 0<H/(3*A.width) := by simpa only [H,sw] using ca.1
  have many : 2≤prefixFraction*(H:ℝ)/(96*(A.width:ℝ)^2) := by simpa only [H,sw] using ca.2
  have trial := sharp (γ k) ng.1 ng.2 (t k) tt
  have prob := native_observed_exposure A w W () P hn.1 hn.2 B0 (qq.trans aa) bd.2.1 run many
    (sz'.trans (capacity_anti A H B0 qq)) ng.1 (ng.2.trans g1) cp.le trial.1 trial.2
  have xeq : c*prefixFraction*U k/(1536*(A.width:ℝ)*(r k:ℝ))=x k := by
    unfold x b S
    rw [sw]
    ring
  dsimp only at prob
  change P.real (settledPrefixes A w W)*(1-Real.exp (-(c*prefixFraction*U k/
    (1536*(A.width:ℝ)*(r k:ℝ)))))^r k≤_ at prob
  rw [xeq] at prob
  have fr' : topCoverFloor/8*(N k:ℝ)^(-(η+2/(R:ℝ)+ζ))≤P.real (settledPrefixes A w W) := by
    apply (mul_le_mul_of_nonneg_left (horizon_exponent_transfer (H:=H) (N:=N k) ?_ hn.1 ?_) (by
      have := top_cover_floor_pos;positivity)).trans fr
    · unfold H horizonScale
      positivity
    · have pp : 0≤2/(R:ℝ) := by positivity
      linarith
  have Np : (0:ℝ)<N k := by
    exact_mod_cast ((show 0<H by unfold H horizonScale;positivity).trans_le hn.1)
  have mul := mul_le_mul fr' bat (Real.rpow_nonneg Np.le _) ENNReal.toReal_nonneg
  apply le_trans ?_ (mul.trans prob)
  rw [mul_assoc,←Real.rpow_add Np]
  have eq : -(η+2/(R:ℝ)+ζ)+ -(d*(2-h)+ζ)= -(η+2/(R:ℝ)+d*(2-h)+2*ζ) := by ring
  rw [eq]

/-- The original material contains all fixed depths eventually. Taking
the limit in size at a fixed depth, then choosing that depth large,
gives the authentic calibrated sparse log-cost upper η+d*(2-h) for the
whole sequence of lengths and every original exposure 1≤h≤2. At h=2
the auxiliary batch argument may oscillate. No fair/dense tier, mixing,
or converse is used or asserted. -/
theorem native_sparse_log_cost_all_exposure {b₀ ξ : ℝ} (b0 : 0<b₀) (b1 : b₀<1) (hξ : 0≤ξ)
    {bstar : ℝ} (bs : bstar∈Icc (0:ℝ) 1)
    (Q : (j : ℕ)→Measure (Grain (denseWidth j))) [∀ j,IsProbabilityMeasure (Q j)]
    (a : ℤ) {u v γmax d h : ℝ} (u0 : 0<u) (uv : u<v)
    (g0 : 0≤γmax) (g1 : γmax≤1) (drift : u<(1-γmax)*(u+v)/2) (dp : 0<d) (exposure : h∈Icc (1:ℝ) 2)
    {N r : ℕ→ℕ} {t γ : ℕ→ℝ} (Ninf : Tendsto N atTop atTop)
    (noise : ∀ᶠ k in atTop,0≤γ k ∧ γ k≤γmax)
    (time : Tendsto (fun k=>t k/Real.log (N k:ℝ)) atTop (𝓝 (C186AJ.kappa 0 u v)⁻¹))
    (expo : Tendsto (fun k=>Real.log ((N k:ℝ)*Real.exp (-(C186AJ.kappa (γ k) u v)*t k))/Real.log (t k))
      atTop (𝓝 h))
    (rank : Tendsto (fun k=>(r k:ℝ)*Real.log (Real.log (N k:ℝ))/Real.log (N k:ℝ)) atTop (𝓝 d)) :
    let η := max 1 ξ
    let P := nativeMaterial b0 b1 (zero_le_one.trans (le_max_left 1 ξ)) bs hξ Q
    let p := fun k=>(actualObservedWindow (P.map (view a (N k))) (γ k)).real
      {x | r k≤countLow u v (Real.exp (-t k)) x}
    ∀ ε>0,∀ᶠ k in atTop,(N k:ℝ)^(-(η+d*(2-h)+ε))≤p k ∧
      -Real.log (p k)/Real.log (N k:ℝ)≤η+d*(2-h)+ε := by
  dsimp only
  intro ε ep
  let η := max 1 ξ
  have η1 : 1≤η := le_max_left _ _
  let J := fun k=>Nat.log 2 (N k)
  have Jinf : Tendsto J atTop atTop := by
    refine tendsto_atTop.2 fun j=>?_ 
    filter_upwards [Ninf.eventually_ge_atTop ((2:ℕ)^j)] with k h
    exact Nat.le_log_of_pow_le (by norm_num) h
  have br : ∀ᶠ k in atTop,horizonScale (J k)≤N k ∧ N k≤2*horizonScale (J k) := by
    filter_upwards [Ninf.eventually_ge_atTop 1] with k n
    refine ⟨Nat.pow_log_le_self 2 (by omega),?_⟩
    have p := (Nat.lt_pow_succ_log_self (b:=2) (by norm_num) (N k)).le
    simpa only [J,horizonScale,Nat.pow_succ,mul_comm] using p
  obtain ⟨R,hR⟩ := exists_nat_gt (8/ε)
  have Rp : (0:ℝ)<R := (by positivity : 0<8/ε).trans hR
  have R0 : 0<R := by exact_mod_cast Rp
  have rd : 2/(R:ℝ)<ε/4 := by
    apply (div_lt_iff₀ Rp).mpr
    have p := (div_lt_iff₀ ep).mp hR
    nlinarith only [p]
  let ζ := ε/8
  have zp : 0<ζ := by unfold ζ;positivity
  have fixed := native_sparse_fixed_depth_all_exposure b0 b1 η1 bs hξ Q a u0 uv g0 g1 drift dp exposure zp R0 Jinf br
    noise time expo rank
  have Nreal : Tendsto (fun k=>(N k:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp Ninf
  have cp : 0<topCoverFloor/8 := div_pos top_cover_floor_pos (by norm_num)
  have scale := (tendsto_rpow_atTop (show 0<ε/2 by positivity)).comp Nreal
  filter_upwards [fixed,Nreal.eventually_gt_atTop 1,scale.eventually_ge_atTop (topCoverFloor/8)⁻¹] with k poss n grow
  let z := (N k:ℝ)
  let e := η+d*(2-h)+ε
  let q := η+2/(R:ℝ)+d*(2-h)+2*ζ
  have z1 : 1<z := n
  have z0 := zero_lt_one.trans z1
  have p : z^(-e)≤topCoverFloor/8*z^(-q) := by
    have le : -e≤-q-ε/2 := by dsimp [e,q,ζ];linarith
    calc
      _≤z^(-q-ε/2) := Real.rpow_le_rpow_of_exponent_le z1.le le
      _=z^(-q)*((z^(ε/2))⁻¹) := by rw [sub_eq_add_neg,Real.rpow_add z0,Real.rpow_neg z0.le (ε/2)]
      _≤_ := by
        rw [mul_comm]
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg z0.le _)
        change (topCoverFloor/8)⁻¹≤z^(ε/2) at grow
        have h := inv_anti₀ (inv_pos.mpr cp) grow
        simpa only [inv_inv] using h
  have lower := p.trans poss
  refine ⟨lower,?_⟩
  have log := Real.log_le_log (Real.rpow_pos_of_pos z0 _) lower
  rw [Real.log_rpow z0] at log
  apply (div_le_iff₀ (Real.log_pos z1)).mpr
  change -Real.log _≤e*Real.log z
  linarith only [log]

end
end C186SparseExp
