module
public import C186AP.Compact
public import C186BD.Calibration

@[expose] public section

/-! Convert the original exactly normalized F=1 clock and finite
exposure to a vanishing quadratic readout cost on a physical box. -/
noncomputable section
namespace C186FairCost
open Classical Filter C186AJ C186AP C186BC
open scoped Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

theorem diagonal_root_slow {u v γmax : ℝ} (u0 : 0<u) (uv : u<v)
    (g1 : γmax≤1) (drift : u<(1-γmax)*(u+v)/2) :
    let β := kappa 0 u v
    ∃ C>0, ∀ γ,0≤γ→γ≤γmax→γ≤C*(β-kappa γ u v) := by
  dsimp only
  let β := kappa 0 u v
  have q0 : u<(1-(0:ℝ))*(u+v)/2 := by linarith only [uv]
  have bspec := root_spec (γ:=0) le_rfl (by norm_num) u0 q0
  have bp : 0<β := bspec.1
  have vp : 0<v := u0.trans uv
  let eu := Real.exp (u*β)
  let ev := Real.exp (-v*β)
  have ep : 0<eu-ev :=
    sub_pos.mpr (Real.exp_lt_exp.mpr (by nlinarith only [mul_pos (add_pos u0 vp) bp]))
  refine ⟨2*eu*u/(eu-ev),by dsimp [eu]; positivity,?_⟩
  intro γ hn hγ
  let a := kappa γ u v
  have γ1 := hγ.trans g1
  have dv : u<(1-γ)*(u+v)/2 := drift.trans_le (by
    have p := mul_le_mul_of_nonneg_right hγ (show 0≤u+v by linarith)
    linarith only [p])
  have ha := root_spec hn γ1 u0 dv
  have le : a≤β := root_antitone le_rfl hn γ1 u0 uv dv
  have ee : eu-Real.exp (u*a)≤eu*(u*(β-a)) := by
    have e : Real.exp (u*a)=eu*Real.exp (-(u*(β-a))) := by
      unfold eu
      rw [←Real.exp_add]
      congr 1
      ring
    have p := Real.add_one_le_exp (-(u*(β-a)))
    have m := mul_le_mul_of_nonneg_left p (Real.exp_pos (u*β)).le
    rw [e]
    change eu-eu*Real.exp (-(u*(β-a)))≤_
    change eu*(-(u*(β-a))+1)≤eu*Real.exp (-(u*(β-a))) at m
    linarith only [m]
  have er : ev≤Real.exp (-v*a) := Real.exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left le (neg_nonpos.mpr vp.le))
  have eab : γ*(eu-ev)/2=worst γ u v β-worst γ u v a := by
    rw [show worst γ u v a=1 from ha.2.1, ← show worst 0 u v β=1 from bspec.2.1]
    rw [worst_formula,worst_formula]
    unfold eu ev
    ring
  have bd : worst γ u v β-worst γ u v a≤eu*(u*(β-a)) := by
    rw [worst_formula,worst_formula]
    change ((1+γ)*eu+(1-γ)*ev)/2-
      ((1+γ)*Real.exp (u*a)+(1-γ)*Real.exp (-v*a))/2≤_
    have hi : 0≤eu*(u*(β-a)) := by
      exact mul_nonneg (Real.exp_pos _).le (mul_nonneg u0.le (sub_nonneg.mpr le))
    have s := mul_le_mul_of_nonneg_left ee (show 0≤1+γ by linarith)
    have t := mul_le_mul_of_nonneg_right er (show 0≤1-γ by linarith)
    have w := mul_le_mul_of_nonneg_right (show 1+γ≤2 by linarith) hi
    linarith only [s,t,w]
  have result := eab.le.trans bd
  change γ≤2*eu*u/(eu-ev)*(β-a)
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ ep).mpr
  linarith only [result]

theorem normalized_near_erasure_box {u v γmax h C : ℝ} (u0 : 0<u) (uv : u<v)
    (g1 : γmax≤1) (drift : u<(1-γmax)*(u+v)/2)
    (h1 : 1≤h) (Cp : 0<C)
    {N : ℕ→ℕ} {t γ : ℕ→ℝ}
    (Ninf : Tendsto N atTop atTop)
    (clock : ∀ᶠ k in atTop,t k=Real.log (N k:ℝ)/(kappa 0 u v))
    (noise : ∀ᶠ k in atTop,0≤γ k ∧ γ k≤γmax)
    (expo : Tendsto (fun k=>Real.log ((N k:ℝ)*Real.exp (-(kappa (γ k) u v)*t k))/Real.log (t k))
      atTop (𝓝 h)) :
    ∀ᶠ k in atTop,γ k≤1/2 ∧ 2*(literalGuardLength C (t k) v:ℝ)*(γ k)^2≤1 := by
  let β := kappa 0 u v
  have βp : 0<β := (root_spec (γ:=0) le_rfl (by norm_num) u0 (by linarith)).1
  obtain ⟨D,Dp,slow⟩ := diagonal_root_slow u0 uv g1 drift
  let M := D*(h+1)
  have Mp : 0<M := mul_pos Dp (by linarith only [h1])
  have logN := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp Ninf)
  have tinf : Tendsto t atTop atTop := (logN.atTop_div_const βp).congr' (clock.mono fun _ p=>p.symm)
  have lg := Real.tendsto_log_atTop.comp tinf
  have rate : ∀ᶠ k in atTop,γ k≤M*Real.log (t k)/t k := by
    filter_upwards [noise,clock,tinf.eventually_gt_atTop 1,Ninf.eventually_ge_atTop 1,
      expo.eventually (gt_mem_nhds (show h<h+1 by linarith))] with k gn ct tt Nk ex
    have N0 : 0<(N k:ℝ) := by exact_mod_cast (show 0<N k by omega)
    have tp : 0<t k := zero_lt_one.trans tt
    have n : Real.log (N k:ℝ)=β*t k := by
      have h := (eq_div_iff βp.ne').mp ct
      change t k*β=Real.log (N k:ℝ) at h
      linarith only [h]
    rw [Real.log_mul N0.ne' (Real.exp_pos _).ne',Real.log_exp,n] at ex
    have E := (div_lt_iff₀ (Real.log_pos tt)).mp ex
    have s := mul_le_mul_of_nonneg_right (slow (γ k) gn.1 gn.2) tp.le
    apply (le_div_iff₀ tp).mpr
    have e := mul_le_mul_of_nonneg_left E.le Dp.le
    dsimp [M,β] at *
    linarith only [s,e]
  have small : Tendsto (fun k=>M*Real.log (t k)/t k) atTop (𝓝 0) := by
    have h := ((Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp tinf).const_mul M
    simpa only [Function.comp_def,id_eq,mul_zero,mul_div_assoc] using h
  have pow_small : Tendsto (fun k=>Real.log (t k)^2/t k) atTop (𝓝 0) := by
    refine ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp lg).congr' ?_
    filter_upwards [tinf.eventually_gt_atTop 0] with k hp
    change Real.log (t k)^2*Real.exp (-Real.log (t k))=_
    rw [Real.exp_neg,Real.exp_log hp,div_eq_mul_inv]
  let K := 4*C*(2+v)+5
  have Kp : 0<K := by unfold K; have : 0<v := u0.trans uv; positivity
  have psmall : Tendsto (fun k=>(2*K*M^2)*(Real.log (t k)^2/t k)) atTop (𝓝 0) := by
    simpa only [mul_zero] using pow_small.const_mul (2*K*M^2)
  filter_upwards [rate,noise,tinf.eventually_ge_atTop 1,
    small.eventually (gt_mem_nhds (show (0:ℝ)<1/2 by norm_num)),
    psmall.eventually (gt_mem_nhds (show (0:ℝ)<1 by norm_num))] with k rt ng t1 sm psm
  have tp : 0<t k := zero_lt_one.trans_le t1
  refine ⟨rt.trans sm.le,?_⟩
  have hg : (literalGuardLength C (t k) v:ℝ)≤K*t k := by
    have vp : 0≤v := (u0.trans uv).le
    have l := (Nat.ceil_lt_add_one (show 0≤C*(t k+1+v) by positivity)).le
    have lm := mul_le_mul_of_nonneg_left t1 (show 0≤4*C*(1+v)+5 by positivity)
    unfold literalGuardLength
    push_cast
    dsimp [K]
    linarith only [l,lm]
  have qs := pow_le_pow_left₀ ng.1 rt 2
  have L := mul_le_mul (mul_le_mul_of_nonneg_left hg (show (0:ℝ)≤2 by norm_num))
    qs (sq_nonneg _) (by positivity : 0≤2*(K*t k))
  apply L.trans
  rw [show (2*(K*t k))*(M*Real.log (t k)/t k)^2=
    (2*K*M^2)*(Real.log (t k)^2/t k) by field_simp]
  exact psm.le

end C186FairCost
