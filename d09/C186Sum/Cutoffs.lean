module
public import C186Sum.Bands
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

/-! Cutoffs for the literal published weights. Short bands cannot fire;
long physical bands pay a uniform actual refreshed excursion cost. -/
namespace C186Sum
open Classical Filter Finset Topology C186Pivot C186Intensity C186Factorial C186F C186AO C186AL
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

def weightConstant (δ : ℝ) := (1-(2:ℝ)^(-δ))/4

theorem weightConstant_pos {δ : ℝ} (δp : 0<δ) : 0<weightConstant δ := by
  have h := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1:ℝ)<2) (neg_lt_zero.mpr δp)
  unfold weightConstant
  linarith

private theorem weight_eq (δ t : ℝ) (k : ℕ) :
    originalWeights δ t k =
      weightConstant δ*(min (((2:ℕ)^k:ℝ)/t) (t/((2:ℕ)^k:ℝ)))^δ := by
  simp [originalWeights,weightConstant]

theorem actual_width_le {N k : ℕ} (N0 : 0<N) (hk : k∈scales N) : (2:ℕ)^k≤N := by
  apply (Nat.pow_le_pow_right (by decide) ?_).trans (Nat.pow_log_le_self 2 N0.ne')
  simpa [scales] using hk

theorem short_cutoff {u δ : ℝ} (u0 : 0<u) (δp : 0<δ) :
    ∃ lo,0<lo ∧ lo≤1 ∧ ∃ T≥2, ∀ {N : ℕ} (y : Fin N→Bool) {γ v t : ℝ},
      0≤γ→γ≤1→u≤v→T≤t→
      ∀ (b k : ℕ) (_fit : b*2^k+3*2^k≤N),((2:ℕ)^k:ℝ)<lo*t→
      nativeLabelProb γ u v t y (originalWeights δ t) b k=0 := by
  let lo := min 1 (1/(4*u))
  have lo0 : 0<lo := by unfold lo; exact lt_min zero_lt_one (by positivity)
  have lo1 : lo≤1 := min_le_left _ _
  have ulo : 2*u*lo≤1/2 := by
    have h := mul_le_mul_of_nonneg_left (min_le_right 1 (1/(4*u)))
      (show 0≤2*u by positivity)
    change 2*u*lo≤2*u*(1/(4*u)) at h
    rw [show 2*u*(1/(4*u))=1/2 by field_simp; ring] at h
    exact h
  let c := weightConstant δ
  have cp : 0<c := weightConstant_pos δp
  have ev : ∀ᶠ t : ℝ in atTop,t^(δ+1)*Real.exp (-(1/2)*t)<c/3 :=
    Filter.Tendsto.eventually
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (δ+1) (1/2) (by norm_num))
      (gt_mem_nhds (by positivity))
  obtain ⟨TT,hTT⟩ := eventually_atTop.1 ev
  let T := max 2 TT
  refine ⟨lo,lo0,lo1,T,le_max_left _ _,?_⟩
  intro N y γ v t γ0 γ1 uv ht b k fit hk
  have t1 : 1≤t := (by norm_num : (1:ℝ)≤2).trans ((le_max_left 2 TT).trans ht)
  have tp : 0<t := zero_lt_one.trans_le t1
  let L : ℝ := ((2:ℕ)^k:ℝ)
  have L1 : 1≤L := by dsimp [L]; exact_mod_cast (Nat.one_le_pow k 2 (by decide))
  have Lp : 0<L := zero_lt_one.trans_le L1
  have Lt : L≤t := hk.le.trans (by nlinarith only [mul_nonneg (sub_nonneg.mpr lo1) tp.le])
  have wlo : c*t^(-δ)≤originalWeights δ t k := by
    rw [weight_eq]
    change c*t^(-δ)≤c*(min (L/t) (t/L))^δ
    have h : (1/t)^δ=t^(-δ) := by rw [Real.div_rpow zero_le_one tp.le,Real.one_rpow,Real.rpow_neg tp.le,one_div]
    rw [←h]
    apply mul_le_mul_of_nonneg_left _ cp.le
    apply Real.rpow_le_rpow (by positivity) _ δp.le
    exact le_min ((div_le_div_iff_of_pos_right tp).2 L1) (by
      apply (div_le_div_iff₀ tp Lp).2
      nlinarith only [Lt,t1,mul_nonneg (sub_nonneg.mpr t1) tp.le])
  have rate := (hTT t ((le_max_right 2 TT).trans ht)).le
  have norm : 3*t*Real.exp (-(t/2))≤c*t^(-δ) := by
    have c0 : 0<t^δ := Real.rpow_pos_of_pos tp _
    rw [Real.rpow_neg tp.le,←div_eq_mul_inv]
    apply (le_div_iff₀ c0).2
    rw [Real.rpow_add tp,Real.rpow_one,show -(1/2)*t= -(t/2) by ring] at rate
    nlinarith only [rate]
  have band (x : Fin (3*2^k)→Bool) (row : Bool) (e : Fin (3*2^k)) :
      bandMass (diagonal u v x) (Real.exp (-t)) 0 (3*2^k) k row e.val≤
      originalWeights δ t k := by
    apply (native_band_short x u0.le uv t k row e).trans
    change ((3*(2:ℕ)^k:ℕ):ℝ)*Real.exp (2*u*L-t)≤_
    have bnd : 2*u*L≤t/2 := by
      have z := mul_le_mul_of_nonneg_left hk.le (show 0≤2*u by positivity)
      change 2*u*L≤2*u*(lo*t) at z
      have e := mul_le_mul_of_nonneg_right ulo tp.le
      linarith only [z,e,show 2*u*(lo*t)=(2*u*lo)*t by ring]
    apply le_trans _ (norm.trans wlo)
    rw [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow,Nat.cast_ofNat]
    change 3*L*Real.exp (2*u*L-t)≤_
    exact mul_le_mul (by nlinarith only [Lt]) (Real.exp_le_exp.mpr (by linarith only [bnd]))
      (Real.exp_pos _).le (by positivity)
  rw [completedLabelProb_eq γ0 γ1 u v t y _ (b,k) fit]
  unfold completedLabelProb
  have eq : (fun z : Fin (3*2^k)→Bool => indicator (∃ (row : Bool) (e : Fin (3*2^k)),
    originalWeights δ t k < bandMass (diagonal u v z) (Real.exp (-t)) 0 (3*2^k) k row e.val))=
      fun _=>0 := by
    funext z
    exact ite_eq_right (fun ⟨r,e,vi⟩=>(not_lt_of_ge (band z r e)) vi)
  dsimp only at *
  rw [eq,ex_const (physical_channel_law γ0 γ1 (view fit y))]

private theorem exp_log_clock {β t : ℝ} {N : ℕ} (N0 : 0<N)
    (clock : Real.log (N:ℝ)=β*t) : Real.exp (β*t)=(N:ℝ) := by
  rw [←clock,Real.exp_log (by exact_mod_cast N0)]

private theorem large_weight_floor {β t δ : ℝ} {N k : ℕ}
    (β0 : 0<β) (t1 : 1≤t) (δp : 0<δ) (N0 : 0<N)
    (clock : Real.log (N:ℝ)=β*t) (kN : (2:ℕ)^k≤N) :
    Real.exp ((-(δ*(β+1)+|Real.log (weightConstant δ)|))*t)≤originalWeights δ t k := by
  have tp : 0<t := zero_lt_one.trans_le t1
  let c := weightConstant δ
  have cp : 0<c := weightConstant_pos δp
  let L : ℝ := ((2:ℕ)^k:ℝ)
  have L1 : 1≤L := by dsimp [L]; exact_mod_cast (Nat.one_le_pow k 2 (by decide))
  have Lp : 0<L := zero_lt_one.trans_le L1
  have Lz : L≤(N:ℝ) := by dsimp only [L]; exact_mod_cast kN
  have Nz : (0:ℝ)<N := by exact_mod_cast N0
  have en := exp_log_clock N0 clock
  have minLo : Real.exp (-(β+1)*t)≤min (L/t) (t/L) := by
    apply le_min
    · calc
        _ ≤ Real.exp (-t) := Real.exp_le_exp.mpr (by nlinarith only [mul_nonneg β0.le tp.le])
        _ ≤ 1/t := by
          rw [Real.exp_neg,one_div]
          exact inv_anti₀ tp (by linarith only [Real.add_one_le_exp t])
        _ ≤ _ := (div_le_div_iff_of_pos_right tp).2 L1
    · calc
        _ ≤ Real.exp (-(β*t)) := Real.exp_le_exp.mpr (by nlinarith only [tp.le])
        _ = 1/(N:ℝ) := by rw [Real.exp_neg,en,one_div]
        _ ≤ _ := (div_le_div_iff₀ Nz Lp).2
          (by nlinarith only [Lz,mul_nonneg (sub_nonneg.mpr t1) Nz.le])
  have logc : -|Real.log c| * t≤Real.log c := by
    have h := neg_abs_le (Real.log c)
    have s := mul_nonneg (abs_nonneg (Real.log c)) (sub_nonneg.mpr t1)
    linarith only [h,s]
  have floorc : Real.exp (-|Real.log c| * t)≤c := by
    exact (Real.exp_le_exp.mpr logc).trans_eq (Real.exp_log cp)
  have lo := Real.rpow_le_rpow (Real.exp_pos _).le minLo δp.le
  rw [←Real.exp_mul] at lo
  rw [weight_eq,show (-(δ*(β+1)+|Real.log c|))*t=
    -|Real.log c| * t+(-(β+1)*t)*δ by ring,Real.exp_add]
  exact mul_le_mul floorc lo (Real.exp_pos _).le cp.le

theorem large_cutoff {u v Γ δ lo : ℝ} (u0 : 0<u) (uv : u<v) (Γ0 : 0≤Γ) (Γ1 : Γ≤1)
    (drift : u<(1-Γ)*(u+v)/2) (δp : 0<δ) :
    let β := C186AJ.kappa 0 u v
    ∃ hi,lo≤hi ∧ ∀ {M N : ℕ} (_M0 : 0<M) (y : Fin N→Bool) {γ t : ℝ},
      0≤γ→γ≤Γ→1≤t→Real.log (M:ℝ)=β*t→
      ∀ (b k : ℕ) (_fit : b*2^k+3*2^k≤N), k∈scales M→ hi*t<((2:ℕ)^k:ℝ)→
      nativeLabelProb γ u v t y (originalWeights δ t) b k≤18/(M:ℝ)^4 := by
  dsimp only
  let β := C186AJ.kappa 0 u v
  have β0 : 0<β := (C186AJ.root_spec (γ:=0) le_rfl zero_le_one u0 (by linarith only [uv])).1
  let σ := C186AJ.kappa Γ u v/2
  have S := C186AJ.root_spec Γ0 Γ1 u0 drift
  have σp : 0<σ := by dsimp [σ]; linarith only [S.1]
  let q := C186AJ.worst Γ u v σ
  have q1 : q<1 := S.2.2 σ σp (by dsimp [σ]; linarith only [S.1])
  have q0 : 0<q := by
    dsimp [q]
    rw [C186AJ.worst_formula]
    exact div_pos (add_pos_of_pos_of_nonneg (mul_pos (by linarith only [Γ0]) (Real.exp_pos _))
      (mul_nonneg (sub_nonneg.mpr Γ1) (Real.exp_pos _).le)) (by norm_num)
  let R := -Real.log q
  have Rp : 0<R := neg_pos.mpr (Real.log_neg q0 q1)
  let A := β+1+δ*(β+1)+|Real.log (weightConstant δ)|
  let hi := max (lo+1) ((σ*A+6*β+1)/R)
  have lhi : lo≤hi := (by linarith : lo≤lo+1).trans (le_max_left _ _)
  refine ⟨hi,lhi,?_⟩
  intro M N M0 y γ t γ0 γΓ t1 clock b k fit km kh
  have tp : 0<t := zero_lt_one.trans_le t1
  let L : ℝ := ((2:ℕ)^k:ℝ)
  have kM := actual_width_le M0 km
  have LM : L≤(M:ℝ) := by dsimp only [L]; exact_mod_cast kM
  have Mz : (0:ℝ)<M := by exact_mod_cast M0
  let H := -A*t
  have en := exp_log_clock M0 clock
  have len : ((3*2^k:ℕ):ℝ)≤Real.exp ((β+2)*t) := by
    rw [show (β+2)*t=β*t+2*t by ring,Real.exp_add,en]
    have three : (3:ℝ)≤Real.exp (2*t) := by linarith only [Real.add_one_le_exp (2*t),t1]
    push_cast
    calc
      (3:ℝ)*L ≤ 3*(M:ℝ) := mul_le_mul_of_nonneg_left LM (by norm_num)
      _ ≤ _ := by rw [mul_comm (M:ℝ)]; exact mul_le_mul_of_nonneg_right three Mz.le
  have w : ((3*2^k:ℕ):ℝ)*Real.exp (H-t)≤originalWeights δ t k := by
    apply (mul_le_mul_of_nonneg_right len (Real.exp_pos _).le).trans
    rw [←Real.exp_add,show (β+2)*t+(H-t)=
      (-(δ*(β+1)+|Real.log (weightConstant δ)|))*t by dsimp [H,A]; ring]
    exact large_weight_floor β0 t1 δp M0 clock kM
  have Q : q^((2:ℕ)^k)≤Real.exp (-(σ*A+6*β+1)*t) := by
    have hh : (σ*A+6*β+1)/R≤hi := le_max_right _ _
    have a := (div_le_iff₀ Rp).1 hh
    have v := mul_le_mul_of_nonneg_right a tp.le
    have z := mul_le_mul_of_nonneg_right kh.le Rp.le
    have bd : (σ*A+6*β+1)*t≤L*R := by
      nlinarith only [v,z]
    rw [←Real.rpow_natCast,Real.rpow_def_of_pos q0]
    apply Real.exp_le_exp.mpr
    rw [Nat.cast_pow,Nat.cast_ofNat]
    change Real.log q * L≤_
    dsimp only [R] at bd
    linarith only [bd]
  apply (native_large_three_bin y γ0 γΓ Γ1 u0 uv σp q0.le q1.le t H _ b k fit w).trans
  have pref : 2*((3*2^k:ℕ):ℝ)^2≤18*(M:ℝ)^2 := by
    rw [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow,Nat.cast_ofNat]
    change 2*(3*L)^2≤_
    have p := pow_le_pow_left₀ (show 0≤L by positivity) LM 2
    nlinarith only [p]
  calc
    _ ≤ (18*(M:ℝ)^2)*(Real.exp (-σ*H)*Real.exp (-(σ*A+6*β+1)*t)) := by
      rw [mul_assoc]
      exact mul_le_mul pref (mul_le_mul_of_nonneg_left Q (Real.exp_pos _).le)
        (by positivity) (by positivity)
    _ = (18*(M:ℝ)^2)*Real.exp (-(6*β+1)*t) := by
      rw [←Real.exp_add]; congr 2; dsimp [H]; ring
    _ ≤ (18*(M:ℝ)^2)*Real.exp (-(6*β*t)) := by gcongr; nlinarith only [tp.le]
    _ = 18/(M:ℝ)^4 := by
      rw [show -(6*β*t)=-((6:ℕ)*(β*t)) by push_cast; ring,Real.exp_neg,Real.exp_nat_mul,en]
      field_simp

end
end C186Sum

