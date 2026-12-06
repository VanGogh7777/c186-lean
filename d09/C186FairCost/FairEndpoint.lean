module
public import C186FairCost.FairPhysical
public import C186FairCost.Clock
public import C186DenseCost.DenseEndpoint
public import C186SparseExp.Native

@[expose] public section

/-! Fixed-material all-length fair arm, and the three attainable
log-cost uppers combined on that same literal mixed material. -/
noncomputable section
namespace C186FairCost
open Classical Set Filter MeasureTheory C186AR C186AS C186AT C186AZ C186BC C186BD C186AV C186AO C186AP C186DenseCost
open scoped Topology ENNReal C186AR C186AS
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3400000

private theorem guard_monotone {C b t T : ℝ} (Cp : 0≤C) (h : t≤T) :
    literalGuardLength C t b≤literalGuardLength C T b := by
  unfold literalGuardLength
  have l : C*(t+1+b)≤C*(T+1+b) := mul_le_mul_of_nonneg_left (by linarith) Cp
  gcongr

private theorem adequate_square_room :
    ∀ᶠ j : ℕ in atTop,2*(j*partialWidth j)^2≤horizonScale j := by
  have small := (poly_dyadic_small (e:=1) (by norm_num) 6).eventually
    (gt_mem_nhds (show (0:ℝ)<1/8 by norm_num))
  filter_upwards [small,eventually_ge_atTop (2:ℕ)] with j h j2
  have hp : 0<(horizonScale j:ℝ) := by unfold horizonScale;positivity
  rw [Real.rpow_one] at h
  have q := (div_lt_iff₀ hp).mp h
  have p : (j:ℝ)*(partialWidth j:ℝ)≤2*((j:ℝ)+1)^3 := by
    have l := mul_le_mul_of_nonneg_left (width_poly j2) (Nat.cast_nonneg j)
    have w := mul_le_mul_of_nonneg_right (show (j:ℝ)≤(j:ℝ)+1 by linarith) (sq_nonneg ((j:ℝ)+1))
    linarith only [l,show (j:ℝ)*(2*((j:ℝ)+1)^2)≤2*((j:ℝ)+1)^3 by nlinarith only [w]]
  have z := pow_le_pow_left₀ (show 0≤(j:ℝ)*(partialWidth j:ℝ) by positivity) p 2
  have h' : (2:ℝ)*((j:ℝ)*(partialWidth j:ℝ))^2≤horizonScale j := by
    have p' : (2*((j:ℝ)+1)^3)^2=4*((j:ℝ)+1)^6 := by ring
    rw [p'] at z
    linarith only [z,q]
  exact_mod_cast h'

private def consecutiveGuards {N B r m : ℕ} (fit : (r*m)*B≤N) :
    GuardedBoxes (Fin r×Fin m) N B where
  start := fun i=>((finProdFinEquiv : Fin r×Fin m ≃ Fin (r*m)) i).val*B
  fit := by
    intro i
    let e : Fin r×Fin m ≃Fin (r*m) := finProdFinEquiv
    change (e i).val*B+B≤N
    rw [←Nat.succ_mul]
    exact (Nat.mul_le_mul_right B (Nat.succ_le_of_lt (e i).isLt)).trans fit
  apart := by
    intro i j ne
    let e : Fin r×Fin m ≃Fin (r*m) := finProdFinEquiv
    have ds : (e i).val≠(e j).val := fun eq=>ne (e.injective (Fin.ext eq))
    rcases lt_or_gt_of_ne ds with ij|ji
    · left
      change (e i).val*B+B≤(e j).val*B
      rw [←Nat.succ_mul]
      exact Nat.mul_le_mul_right B (Nat.succ_le_of_lt ij)
    · right
      change (e j).val*B+B≤(e i).val*B
      rw [←Nat.succ_mul]
      exact Nat.mul_le_mul_right B (Nat.succ_le_of_lt ji)

private theorem fair_pack {N B r : ℕ} (B0 : 0<B) (r0 : 0<r) (room : 2*(r*B)^2≤N) :
    let m := N/(r*B)
    0<m ∧ (r*m)*B≤N ∧ 2*r*B≤m ∧ N≤2*B*r*m := by
  dsimp only
  let Q := r*B
  let m := N/Q
  have Q0 : 0<Q := Nat.mul_pos r0 B0
  have e : 2*Q≤m := by
    apply (Nat.le_div_iff_mul_le Q0).mpr
    have p : (2*Q)*Q=2*Q^2 := by ring
    rw [p]
    exact room
  have p : 0<m := by omega
  have f : m*Q≤N := Nat.div_mul_le_self _ _
  have g : N<Q*(m+1) := Nat.lt_mul_div_succ N Q0
  have k : m+1≤2*m := by omega
  refine ⟨p,?_,?_,?_⟩
  · rwa [show r*m*B=m*Q by unfold Q;ring]
  · rwa [mul_assoc]
  · calc N≤Q*(m+1) := g.le
         _≤Q*(2*m) := Nat.mul_le_mul_left _ k
         _=_ := by unfold Q;ring

private theorem fair_batch_rate {ell : ℕ→ℝ} {N r : ℕ→ℕ} {d c ζ : ℝ}
    (dp : 0<d) (cp : 0<c) (zp : 0<ζ) (e : Tendsto ell atTop atTop)
    (defell : ∀ k,ell k=Real.log (N k:ℝ))
    (rk : Tendsto (fun k=>(r k:ℝ)*Real.log (ell k)/ell k) atTop (𝓝 d)) :
    ∀ᶠ k in atTop,(N k:ℝ)^(-(d+ζ))≤(1-Real.exp (-(c/(r k:ℝ))))^r k := by
  have ep : ∀ᶠ k in atTop,0<ell k := e.eventually_gt_atTop 0
  have self : Tendsto (fun k=>Real.log (ell k)/Real.log (ell k)) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [e.eventually_gt_atTop 1] with k e1
    rw [div_self (Real.log_pos e1).ne']
  obtain ⟨xp,bl⟩ := C186SparseExp.calibrated_batch_all_exposure (S:=ell) (U:=ell) cp dp
    (by norm_num : (1:ℝ)≤2) e ep ep self self rk
  rw [show -(d*(2-1))= -d by ring] at bl
  filter_upwards [xp,ep,bl.eventually (lt_mem_nhds (show -(d+ζ)< -d by linarith))] with k xk ek est
  have Np : (0:ℝ)<N k := by
    rw [defell] at ek
    by_contra! h
    have z : (N k:ℝ)=0 := le_antisymm h (Nat.cast_nonneg _)
    simp [z] at ek
  have xeq : c*ell k/(ell k*(r k:ℝ))=c/(r k:ℝ) := by
    by_cases h : (r k:ℝ)=0
    · simp [h]
    · field_simp
  simp_rw [xeq] at xk est
  have px : 0<1-Real.exp (-(c/(r k:ℝ))) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos xk))
  apply (Real.log_le_log_iff (Real.rpow_pos_of_pos Np _) (pow_pos px _)).mp
  rw [Real.log_rpow Np,←defell]
  exact ((lt_div_iff₀ ek).mp est).le

private theorem normal_clock_ratio {u v : ℝ} {N : ℕ→ℕ} {t : ℕ→ℝ}
    (βp : 0<C186AJ.kappa 0 u v) (Ninf : Tendsto N atTop atTop)
    (clock : ∀ᶠ k in atTop,t k=Real.log (N k:ℝ)/(C186AJ.kappa 0 u v)) :
    Tendsto (fun k=>t k/Real.log (N k:ℝ)) atTop (𝓝 (C186AJ.kappa 0 u v)⁻¹) := by
  refine tendsto_const_nhds.congr' ?_
  have e := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp Ninf)
  filter_upwards [clock,e.eventually_gt_atTop 0] with k eq ep
  change 0<Real.log (N k:ℝ) at ep
  rw [eq]
  field_simp [ep.ne']

/-- The original normalized fair arm (F=1) on the already fixed Q*
physical mixed material, at every sufficiently large N, with actual
readout and actual min--max rank, independent of both rare-material arms. -/
theorem native_fair_log_cost_all_lengths {b₀ ξ : ℝ} (b0 : 0<b₀) (b1 : b₀<1) (ξ1 : 1≤ξ)
    {bstar : ℝ} (bs : bstar∈Icc (0:ℝ) 1) (a : ℤ)
    {u v γmax d h : ℝ} (u0 : 0<u) (uv : u<v)
    (g0 : 0≤γmax) (g1 : γmax≤1) (drift : u<(1-γmax)*(u+v)/2) (dp : 0<d)
    (exposure : h∈Icc (1:ℝ) 2)
    {N r : ℕ→ℕ} {t γ : ℕ→ℝ} (Ninf : Tendsto N atTop atTop)
    (noise : ∀ᶠ k in atTop,0≤γ k ∧ γ k≤γmax)
    (clock : ∀ᶠ k in atTop,t k=Real.log (N k:ℝ)/(C186AJ.kappa 0 u v))
    (expo : Tendsto (fun k=>Real.log ((N k:ℝ)*Real.exp (-(C186AJ.kappa (γ k) u v)*t k))/Real.log (t k))
      atTop (𝓝 h))
    (rank : Tendsto (fun k=>(r k:ℝ)*Real.log (Real.log (N k:ℝ))/Real.log (N k:ℝ)) atTop (𝓝 d)) :
    let P := denseMixedMaterial b0 b1 ξ1 bs
    let p := fun k=>(actualObservedWindow (P.map (view a (N k))) (γ k)).real
      {x | r k≤countLow u v (Real.exp (-t k)) x}
    ∀ ε>0,∀ᶠ k in atTop,(N k:ℝ)^(-(d+ε))≤p k ∧
      -Real.log (p k)/Real.log (N k:ℝ)≤d+ε := by
  dsimp only
  intro ε ep
  let ξ0 := zero_le_one.trans ξ1
  let P := denseMixedMaterial b0 b1 ξ1 bs
  have fair : C186AJ.FairK P 8 :=
    (native_material_stationary_eight b0 b1 ξ0 bs ξ0 originalDensePayload originalDensePayload_eight).2
  let β := C186AJ.kappa 0 u v
  let J := fun k=>Nat.log 2 (N k)
  let ell := fun k=>Real.log (N k:ℝ)
  have βp : 0<β := (C186AJ.root_spec (γ:=0) le_rfl (by norm_num) u0 (by linarith)).1
  have vp : 0≤v := (u0.trans uv).le
  have time := normal_clock_ratio βp Ninf clock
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
  obtain ⟨c,C,t₀,cp,Cp,sharp⟩ := original_guarded_sharp_completed u0 uv g0 g1 drift
  let z0 := c*Real.exp (-2)/2
  have z0p : 0<z0 := by unfold z0;positivity
  have bat := fair_batch_rate (N:=N) (c:=z0) (ζ:=ε/2) dp z0p (by positivity)
    ellinf (fun _=>rfl) rank
  have growth := (tendsto_rpow_atTop (show 0<ε/2 by positivity)).comp
    (tendsto_natCast_atTop_atTop.comp Ninf)
  have noiseSmall := normalized_near_erasure_box u0 uv g1 drift exposure.1 Cp Ninf clock noise expo
  have fitB := Jinf.eventually (guarded_boxes_log_gain Cp (show 0<β/2 by positivity) vp)
  have packing := Jinf.eventually adequate_square_room
  filter_upwards [br,noise,clock,noiseSmall,tinf.eventually_ge_atTop t₀,bounds,bat,
    growth.eventually_ge_atTop 2,fitB,packing,ellinf.eventually_gt_atTop 0]
    with k brk ng ct small tt tb batk gw gj pk logp
  let j := J k
  let S := partialWidth j
  let B := literalGuardLength C (t k) v
  let R := r k
  let m := N k/(R*B)
  let s := t k+2+max u v
  let z := (N k:ℝ)
  have N0 : 0<N k := (show 0<horizonScale j by unfold horizonScale;positivity).trans_le brk.1
  have zp : 0<z := by change (0:ℝ)<(N k:ℝ);exact_mod_cast N0
  have B0 : 0<B := by unfold B literalGuardLength; omega
  have Bs : B≤S := (guard_monotone Cp.le tb.1).trans (gj (N k) brk.1 brk.2).2.1
  have rp : 0<R := tb.2.1
  have rle : R≤j := by exact_mod_cast tb.2.2
  have cap : 2*(R*B)^2≤N k :=
    (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (Nat.mul_le_mul rle Bs) 2)).trans (pk.trans brk.1)
  obtain ⟨mp,pack,mr,hr⟩ := fair_pack B0 rp cap
  let Q : GuardedBoxes (Fin R×Fin m) (N k) B := consecutiveGuards pack
  have realmp : (0:ℝ)<m := by exact_mod_cast (show 0<m from mp)
  have realrp : (0:ℝ)<R := by exact_mod_cast rp
  have ratio : (R:ℝ)*(B:ℝ)/(m:ℝ)≤1/2 := by
    apply (div_le_iff₀ realmp).mpr
    have M : (2:ℝ)*(R:ℝ)*(B:ℝ)≤m := by exact_mod_cast (show 2*R*B≤m from mr)
    linarith only [M]
  have tnorm : β*t k=Real.log z := by
    change _=Real.log (N k:ℝ)
    have t := (eq_div_iff βp.ne').mp ct
    linarith only [t]
  have expnorm : Real.exp (-β*t k)=1/z := by
    rw [neg_mul,tnorm,Real.exp_neg,Real.exp_log zp,one_div]
  have sh := sharp 0 le_rfl g0 (t k) tt
  have sh0 : 0<trialProb 0 u v s B := (show 0<c*(B:ℝ)*Real.exp (-β*t k) from by positivity).trans_le sh.1
  have attain := native_fair_finite_lower fair a (N:=N k) (B:=B) (r:=R) (m:=m)
    (u:=u) (v:=v) (s:=s) (t:=t k) mp Q ratio ng.1 small.1 small.2 sh.2 sh0
  have cap' : z≤(2:ℝ)*(B:ℝ)*(R:ℝ)*(m:ℝ) := by
    change (N k:ℝ)≤_
    exact_mod_cast (show N k≤2*B*R*m from hr)
  have exple : z0/(R:ℝ)≤(m:ℝ)*trialProb 0 u v s B*Real.exp (-2) := by
    have sh' : c*(B:ℝ)*(1/z)≤trialProb 0 u v s B := by
      have sh := sh.1
      change c*(B:ℝ)*Real.exp (-β*t k)≤trialProb 0 u v s B at sh
      rwa [expnorm] at sh
    calc
      _≤(m:ℝ)*(c*(B:ℝ)*(1/z))*Real.exp (-2) := by
        apply (div_le_iff₀ realrp).mpr
        have K : (1:ℝ)≤((2:ℝ)*(B:ℝ)*(R:ℝ)*(m:ℝ))/z :=
          (le_div_iff₀ zp).mpr (by simpa only [one_mul] using cap')
        calc
          z0≤z0*((2:ℝ)*(B:ℝ)*(R:ℝ)*(m:ℝ)/z) := le_mul_of_one_le_right z0p.le K
          _=_ := by unfold z0;ring
      _≤_ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left sh' realmp.le) (Real.exp_pos _).le
  have q0 : 0≤z0/(R:ℝ) := (div_pos z0p realrp).le
  have L := batk.trans (pow_le_pow_left₀ (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr q0)))
    (sub_le_sub_left (Real.exp_le_exp.mpr (neg_le_neg exple)) _) R)
  have H := (mul_le_mul_of_nonneg_left L (by norm_num : (0:ℝ)≤1/2)).trans attain
  have absorber : z^(-(ε/2))≤1/2 := by
    rw [Real.rpow_neg zp.le]
    exact (inv_anti₀ (show (0:ℝ)<2 by norm_num) gw).trans_eq (by norm_num)
  have H' : z^(-(d+ε))≤(1/2)*z^(-(d+ε/2)) := by
    rw [show -(d+ε)= -(ε/2)+ -(d+ε/2) by ring,Real.rpow_add zp]
    exact mul_le_mul_of_nonneg_right absorber (Real.rpow_nonneg zp.le _)
  have lower := H'.trans H
  refine ⟨lower,?_⟩
  have q := Real.log_le_log (Real.rpow_pos_of_pos zp _) lower
  rw [Real.log_rpow zp] at q
  apply (div_le_iff₀ logp).mpr
  change -Real.log _≤(d+ε)*Real.log z
  linarith only [q]

/-- All three *achievable* upper bounds on the same fixed measured
material. The sharp spectral converse is not assumed or asserted. -/
theorem native_three_attainable_log_cost_uppers {b₀ ξ : ℝ} (b0 : 0<b₀) (b1 : b₀<1) (ξ1 : 1≤ξ)
    {bstar : ℝ} (bs : bstar∈Icc (0:ℝ) 1) (star : 0<bstar) (a : ℤ)
    {u v γmax d h : ℝ} (u0 : 0<u) (uv : u<v)
    (g0 : 0≤γmax) (g1 : γmax≤1) (drift : u<(1-γmax)*(u+v)/2) (dp : 0<d)
    (exposure : h∈Icc (1:ℝ) 2)
    {N r : ℕ→ℕ} {t γ : ℕ→ℝ} (Ninf : Tendsto N atTop atTop)
    (noise : ∀ᶠ k in atTop,0≤γ k ∧ γ k≤γmax)
    (clock : ∀ᶠ k in atTop,t k=Real.log (N k:ℝ)/(C186AJ.kappa 0 u v))
    (expo : Tendsto (fun k=>Real.log ((N k:ℝ)*Real.exp (-(C186AJ.kappa (γ k) u v)*t k))/Real.log (t k))
      atTop (𝓝 h))
    (rank : Tendsto (fun k=>(r k:ℝ)*Real.log (Real.log (N k:ℝ))/Real.log (N k:ℝ)) atTop (𝓝 d)) :
    let P := denseMixedMaterial b0 b1 ξ1 bs
    let p := fun k=>(actualObservedWindow (P.map (view a (N k))) (γ k)).real
      {x | r k≤countLow u v (Real.exp (-t k)) x}
    let cost := min d (min (ξ+d*(2-h)) (ξ+2))
    ∀ ε>0,∀ᶠ k in atTop,(N k:ℝ)^(-(cost+ε))≤p k ∧
      -Real.log (p k)/Real.log (N k:ℝ)≤cost+ε := by
  dsimp only
  intro ε ep
  have βp : 0<C186AJ.kappa 0 u v :=
    (C186AJ.root_spec (γ:=0) le_rfl (by norm_num) u0 (by linarith)).1
  have time := normal_clock_ratio βp Ninf clock
  have fair := native_fair_log_cost_all_lengths b0 b1 ξ1 bs a u0 uv g0 g1 drift dp exposure
    Ninf noise clock expo rank ε ep
  have dense := native_dense_log_cost_all_exposure b0 b1 ξ1 bs star a u0 uv g0 g1 drift dp exposure
    Ninf noise time expo rank ε ep
  have sparse := C186SparseExp.native_sparse_log_cost_all_exposure b0 b1 (zero_le_one.trans ξ1)
    bs originalDensePayload a u0 uv g0 g1 drift dp exposure Ninf noise time expo rank ε ep
  dsimp only at sparse
  simp only [max_eq_right ξ1] at sparse
  rcases le_total d (min (ξ+d*(2-h)) (ξ+2)) with A|A
  · rw [min_eq_left A]
    exact fair
  · rw [min_eq_right A]
    rcases le_total (ξ+d*(2-h)) (ξ+2) with B|B
    · rw [min_eq_left B]
      exact sparse
    · rw [min_eq_right B]
      exact dense

end C186FairCost
