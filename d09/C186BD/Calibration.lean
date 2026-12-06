module
public import LeanPool.C186Review.SparseBracket
public import C186BC.BoxScale

@[expose] public section


/-! Native dyadic scales and the logarithm of the actual sparse trial
bracket. The exponent is obtained from the physical exposure U/S/r,
not from a fully activated surrogate. -/
namespace C186BD
open Filter Asymptotics
open scoped Topology
noncomputable section
set_option maxHeartbeats 300000

private theorem log_horizon (j : ℕ) : Real.log (C186AZ.horizonScale j:ℝ)=(j:ℝ)*Real.log 2 := by
  unfold C186AZ.horizonScale
  rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]

theorem dyadic_log_ratio {J N : ℕ→ℕ} (Jinf : Tendsto J atTop atTop)
    (bracket : ∀ᶠ k in atTop,C186AZ.horizonScale (J k)≤N k ∧ N k≤2*C186AZ.horizonScale (J k)) :
    Tendsto (fun k=>Real.log (N k:ℝ)/(J k:ℝ)) atTop (𝓝 (Real.log 2)) := by
  let j := fun k=>(J k:ℝ)
  have jinf : Tendsto j atTop atTop := tendsto_natCast_atTop_atTop.comp Jinf
  have z : Tendsto (fun k=>Real.log 2+Real.log 2/j k) atTop (𝓝 (Real.log 2)) := by
    simpa only [add_zero] using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop jinf) (a:=Real.log 2)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds z
  · filter_upwards [bracket,Jinf.eventually_ge_atTop 1] with k b j1
    have jp : (0:ℝ)<J k := by exact_mod_cast (show 0<J k by omega)
    have hp : (0:ℝ)<C186AZ.horizonScale (J k) := by unfold C186AZ.horizonScale;positivity
    have hd := Real.log_le_log hp (show (C186AZ.horizonScale (J k):ℝ)≤N k by exact_mod_cast b.1)
    rw [log_horizon] at hd
    exact (le_div_iff₀ jp).mpr (by linarith only [hd])
  · filter_upwards [bracket,Jinf.eventually_ge_atTop 1] with k b j1
    have jp : (0:ℝ)<J k := by exact_mod_cast (show 0<J k by omega)
    have np : (0:ℝ)<N k := by
      exact_mod_cast ((show 0<C186AZ.horizonScale (J k) by unfold C186AZ.horizonScale;positivity).trans_le b.1)
    have hu := Real.log_le_log np (show (N k:ℝ)≤(2:ℝ)*(C186AZ.horizonScale (J k):ℝ) by
      exact_mod_cast b.2)
    rw [Real.log_mul (by norm_num : (2:ℝ)≠0) (by unfold C186AZ.horizonScale;positivity),log_horizon] at hu
    change _≤Real.log 2+Real.log 2/(J k:ℝ)
    apply (div_le_iff₀ jp).mpr
    calc
      _≤Real.log 2+(J k:ℝ)*Real.log 2 := hu
      _=_ := by field_simp; ring

private theorem log_ratio_eq_one {a b : ℕ→ℝ} {p : ℝ}
    (binf : Tendsto b atTop atTop) (hp : 0<p)
    (ab : Tendsto (fun k=>a k/b k) atTop (𝓝 p)) :
    Tendsto (fun k=>Real.log (a k)/Real.log (b k)) atTop (𝓝 1) := by
  have lg := ab.log hp.ne'
  have bLog := Real.tendsto_log_atTop.comp binf
  have E := (lg.div_atTop bLog).add tendsto_const_nhds (b:=1)
  rw [zero_add] at E
  refine E.congr' ?_
  filter_upwards [binf.eventually_gt_atTop 1,ab.eventually (lt_mem_nhds hp)] with k bk rk
  have b0 : 0<b k := zero_lt_one.trans bk
  have a0 : 0<a k := (div_pos_iff_of_pos_right b0).mp rk
  rw [Function.comp_apply,Real.log_div a0.ne' b0.ne',sub_div,div_self (Real.log_pos bk).ne',sub_add_cancel]

private theorem shift_log_ratio {J : ℕ→ℕ} (Jinf : Tendsto J atTop atTop) :
    Tendsto (fun k=>Real.log ((J k:ℝ)+1)/Real.log (J k:ℝ)) atTop (𝓝 1) := by
  have jinf : Tendsto (fun k=>(J k:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp Jinf
  apply log_ratio_eq_one jinf (show (0:ℝ)<1 by norm_num)
  have h := tendsto_const_nhds.add ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop jinf) (a:=(1:ℝ))
  rw [add_zero] at h
  refine h.congr' ?_
  filter_upwards [jinf.eventually_gt_atTop (0:ℝ)] with k j0
  field_simp

theorem dyadic_physical_log_scales {J N : ℕ→ℕ} (Jinf : Tendsto J atTop atTop)
    (bracket : ∀ᶠ k in atTop,C186AZ.horizonScale (J k)≤N k ∧ N k≤2*C186AZ.horizonScale (J k)) :
    Tendsto (fun k=>Real.log (N k:ℝ)) atTop atTop ∧
    Tendsto (fun k=>Real.log (C186AZ.partialWidth (J k):ℝ)/Real.log (Real.log (N k:ℝ))) atTop (𝓝 1) := by
  let j := fun k=>(J k:ℝ)
  let ell := fun k=>Real.log (N k:ℝ)
  let S := fun k=>(C186AZ.partialWidth (J k):ℝ)
  have jinf : Tendsto j atTop atTop := tendsto_natCast_atTop_atTop.comp Jinf
  have r := dyadic_log_ratio Jinf bracket
  have l2p : 0<Real.log 2 := Real.log_pos (by norm_num)
  have einf : Tendsto ell atTop atTop := by
    apply tendsto_atTop_mono' (f₁:=fun k=>j k*Real.log 2) _ ?_ (jinf.atTop_mul_const l2p)
    filter_upwards [bracket] with k b
    have h := Real.log_le_log (show (0:ℝ)<C186AZ.horizonScale (J k) by unfold C186AZ.horizonScale;positivity)
      (show (C186AZ.horizonScale (J k):ℝ)≤N k by exact_mod_cast b.1)
    rwa [log_horizon] at h
  refine ⟨einf,?_⟩
  have D := log_ratio_eq_one jinf l2p r
  have sj : Tendsto (fun k=>Real.log ((J k:ℝ)+1)) atTop atTop := Real.tendsto_log_atTop.comp
    (tendsto_atTop_add_const_right _ _ jinf)
  have z := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp sj
  have z' := z.mul (shift_log_ratio Jinf)
  rw [zero_mul] at z'
  have z₁ : Tendsto (fun k=>1+Real.log (Real.log ((J k:ℝ)+1))/Real.log (j k)) atTop (𝓝 1) := by
    have h := tendsto_const_nhds.add z' (a:=(1:ℝ))
    rw [add_zero] at h
    refine h.congr' ?_
    filter_upwards [sj.eventually_gt_atTop 0] with k h0
    dsimp only [Function.comp_def,id_eq]
    field_simp
    rfl
  have z₂ : Tendsto (fun k=>1+Real.log (Real.log ((J k:ℝ)+1))/Real.log (j k)+
      Real.log 2/Real.log (j k)) atTop (𝓝 1) := by
    simpa only [add_zero,Function.comp_def] using z₁.add (tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp jinf))
  have sL : Tendsto (fun k=>Real.log (S k)/Real.log (j k)) atTop (𝓝 1) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' z₁ z₂
    · filter_upwards [Jinf.eventually_ge_atTop 2,sj.eventually_gt_atTop 0] with k hk t0
      have j1 : 1<j k := by change (1:ℝ)<(J k:ℝ); exact_mod_cast (show 1<J k by omega)
      have lg := Real.log_le_log (mul_pos (zero_lt_one.trans j1) t0) (C186BC.literal_width_log_lower hk)
      rw [Real.log_mul (zero_lt_one.trans j1).ne' t0.ne'] at lg
      apply (le_div_iff₀ (Real.log_pos j1)).mpr
      rw [add_mul,one_mul,div_mul_cancel₀ _ (Real.log_pos j1).ne']
      exact lg
    · filter_upwards [Jinf.eventually_ge_atTop 2,sj.eventually_gt_atTop 0] with k hk t0
      have j1 : 1<j k := by change (1:ℝ)<(J k:ℝ); exact_mod_cast (show 1<J k by omega)
      have lg := Real.log_le_log (show 0<S k by change (0:ℝ)<(C186AZ.partialWidth (J k):ℝ); exact_mod_cast C186AZ.partial_width_pos (J k))
        (C186BB.literal_sparse_width_log_upper hk)
      rw [mul_assoc,Real.log_mul (by norm_num : (2:ℝ)≠0) (mul_pos (zero_lt_one.trans j1) t0).ne',
        Real.log_mul (zero_lt_one.trans j1).ne' t0.ne'] at lg
      apply (div_le_iff₀ (Real.log_pos j1)).mpr
      rw [add_mul,add_mul,one_mul,div_mul_cancel₀ _ (Real.log_pos j1).ne',
        div_mul_cancel₀ _ (Real.log_pos j1).ne']
      linarith only [lg]
  have x := sL.div D (by norm_num : (1:ℝ)≠0)
  rw [div_one] at x
  refine x.congr' ?_
  filter_upwards [jinf.eventually_gt_atTop 1] with k h
  change (Real.log (S k)/Real.log (j k))/(Real.log (ell k)/Real.log (j k))=_
  rw [div_div_div_cancel_right₀ (Real.log_pos h).ne']

theorem calibrated_exposure_time {t ell U : ℕ→ℝ} {b h : ℝ}
    (hE : Tendsto ell atTop atTop) (b0 : 0<b)
    (ht : Tendsto (fun k=>t k/ell k) atTop (𝓝 b))
    (hU : Tendsto (fun k=>Real.log (U k)/Real.log (t k)) atTop (𝓝 h)) :
    Tendsto (fun k=>Real.log (U k)/Real.log (ell k)) atTop (𝓝 h) := by
  have L := hU.mul (log_ratio_eq_one hE b0 ht)
  rw [mul_one] at L
  have tinf : Tendsto t atTop atTop := by
    refine tendsto_atTop_mono' (f₁:=fun k=>ell k*(b/2)) _ ?_ (hE.atTop_mul_const (by positivity))
    filter_upwards [hE.eventually_gt_atTop 0,ht.eventually (lt_mem_nhds (show b/2<b by linarith))] with k e p
    have q := (lt_div_iff₀ e).mp p
    linarith only [q]
  refine L.congr' ?_
  filter_upwards [tinf.eventually_gt_atTop 1] with k p
  rw [div_mul_div_cancel₀ (Real.log_pos p).ne']

theorem calibrated_time_and_rank_bounds {J N r : ℕ→ℕ} {t : ℕ→ℝ} {β d : ℝ}
    (βp : 0<β) (dp : 0<d) (Jinf : Tendsto J atTop atTop)
    (bracket : ∀ᶠ k in atTop,C186AZ.horizonScale (J k)≤N k ∧ N k≤2*C186AZ.horizonScale (J k))
    (ht : Tendsto (fun k=>t k/Real.log (N k:ℝ)) atTop (𝓝 β⁻¹))
    (hr : Tendsto (fun k=>(r k:ℝ)*Real.log (Real.log (N k:ℝ))/Real.log (N k:ℝ)) atTop (𝓝 d)) :
    Tendsto t atTop atTop ∧
    (∀ᶠ k in atTop,t k≤Real.log (N k:ℝ)/(β/2) ∧ 0<r k ∧ (r k:ℝ)≤J k) := by
  let ell := fun k=>Real.log (N k:ℝ)
  let L := fun k=>Real.log (ell k)
  have e : Tendsto ell atTop atTop := (dyadic_physical_log_scales Jinf bracket).1
  have Linf : Tendsto L atTop atTop := Real.tendsto_log_atTop.comp e
  have bp : 0<β⁻¹ := inv_pos.mpr βp
  have tm : Tendsto t atTop atTop := by
    refine tendsto_atTop_mono' (f₁:=fun k=>ell k*(β⁻¹/2)) _ ?_ (e.atTop_mul_const (by positivity))
    filter_upwards [e.eventually_gt_atTop 0,ht.eventually (lt_mem_nhds (show β⁻¹/2<β⁻¹ by linarith))] with k h q
    simpa only [mul_comm] using ((lt_div_iff₀ h).mp q).le
  have V := (hr.mul (dyadic_log_ratio Jinf bracket)).div_atTop Linf
  have W : Tendsto (fun k=>(r k:ℝ)/(J k:ℝ)) atTop (𝓝 0) := by
    refine V.congr' ?_
    filter_upwards [e.eventually_gt_atTop 0,Linf.eventually_gt_atTop 0] with k h l
    change (r k:ℝ)*L k/ell k*(ell k/(J k:ℝ))/L k=_
    field_simp
  refine ⟨tm,?_⟩
  filter_upwards [e.eventually_gt_atTop 0,Linf.eventually_gt_atTop 0,hr.eventually (lt_mem_nhds dp),
    ht.eventually (gt_mem_nhds (show β⁻¹<2*β⁻¹ by linarith)),W.eventually (gt_mem_nhds (show (0:ℝ)<1 by norm_num)),
    Jinf.eventually_gt_atTop 0] with k h l rp t2 r1 j0
  have a := ((div_lt_iff₀ h).mp t2).le
  have jp : (0:ℝ)<J k := by exact_mod_cast j0
  have rr : (0:ℝ)<r k := pos_of_mul_pos_left ((div_pos_iff_of_pos_right h).mp rp) l.le
  refine ⟨?_,by exact_mod_cast rr,?_⟩
  · change t k≤ell k/(β/2)
    calc
      _≤2*β⁻¹*ell k := a
      _=_ := by field_simp
  · simpa only [one_mul] using ((div_lt_iff₀ jp).mp r1).le

end
end C186BD
