module
public import C186Tail.ClockGeometry

@[expose] public section

/-! Concrete rounding, group and moment parameters at the exact
normalization t=log(N)/β. The lower and upper cuts use the same true
D, not a second material or observation. -/
noncomputable section
namespace C186Tail
open Classical Finset Filter Asymptotics C186Pivot
open scoped Topology ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000

def level (t : ℝ) (j : ℕ) (e : ℝ) : ℝ := t^(-(j:ℝ)+e)

theorem level_exact {t : ℝ} (tp : 0<t) (j : ℕ) (e : ℝ) :
    level t j e=t^e/t^j := by
  unfold level
  rw [Real.rpow_add tp,Real.rpow_neg tp.le,Real.rpow_natCast,div_eq_mul_inv,mul_comm]

theorem level_times {t : ℝ} (tp : 0<t) (j : ℕ) (e : ℝ) :
    level t j (e/2)*t^(e/2)=level t j e := by
  unfold level
  rw [←Real.rpow_add tp]
  congr 1
  ring

theorem positive_level {t : ℝ} (tp : 0<t) (j : ℕ) (e : ℝ) : 0<level t j e :=
  Real.rpow_pos_of_pos tp _

private theorem level_center {t L l E n : ℝ} (j : ℕ) (tp : 0<t) (lp : 0<l)
    (size : l*t≤L) (en : 0≤E) (count : 0≤n) {e : ℝ} (v : E/l^j≤t^e) :
    E*n/L^j≤n*level t j e := by
  have Lt : 0<L := (mul_pos lp tp).trans_le size
  have lhs := pow_le_pow_left₀ (mul_nonneg lp.le tp.le) size j
  rw [level_exact tp]
  calc
    _ ≤ E*n/(l*t)^j := div_le_div_of_nonneg_left (mul_nonneg en count) (pow_pos (mul_pos lp tp) _) lhs
    _ = n*(E/l^j)/t^j := by rw [mul_pow]; ring
    _ ≤ n*t^e/t^j := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left v count) (by positivity)
    _ = _ := by ring

private theorem lower_rpow_vol {N : ℕ} (N1 : 1≤N) {η : ℝ} (hη : η≤1) :
    let D := cutLength η N
    let x := (N:ℝ)^(1-η)
    x≤(D:ℝ) ∧ (D:ℝ)≤2*x := by
  let x := (N:ℝ)^(1-η)
  have nn : (1:ℝ)≤N := by exact_mod_cast N1
  have x1 : 1≤x := Real.one_le_rpow nn (sub_nonneg.mpr hη)
  refine ⟨Nat.le_ceil x,?_⟩
  have H := Nat.ceil_lt_add_one (zero_le_one.trans x1)
  change ((⌈x⌉₊:ℕ):ℝ)≤2*x
  linarith only [x1,H]

/-- All finite admissibility checks in both environmental estimates
come from the original scale regime and a single selected physical
power cut. Remaining fields track the actual numbers of labels and
groups rather than assuming an effective sample size. -/
structure NativeRateWitness (N k D q g : ℕ) (t e : ℝ) (K : ℕ) : Prop where
  log1 : 1≤Real.log t
  posD : 0<D
  g2 : 2≤g
  dist : D≤(g-2)*labelWidth k
  qp : 0<q
  gap : 0<(labelWidth k:ℝ)/Real.log t-2*(q:ℝ)
  away : (labelWidth k:ℝ)/(2*Real.log t)≤(labelWidth k:ℝ)/Real.log t-2*(q:ℝ)
  widthCount : (N:ℝ)≤(labelCount N k:ℝ)*(labelWidth k:ℝ)
  blocksLow : (N:ℝ)/(8*(D:ℝ))≤(labelCount N k/g:ℕ)
  blocksHigh : ((labelCount N k/g:ℕ):ℝ)≤2*(N:ℝ)/(D:ℝ)
  blockSize : (D:ℝ)/(labelWidth k:ℝ)≤g
  meshCount : (meshColors k q).card≤(40000:ℝ)*(Real.log t)^2
  mean : meshError k q t≤level t 1 e/8
  rem : ((labelCount N k%g:ℕ):ℝ)≤level t 2 e*(labelCount N k:ℝ)/2
  pack : (K:ℝ)≤level t 2 e*(labelCount N k/g:ℕ)/8
  qbase : 3*(labelCount N k:ℝ)/(labelWidth k:ℝ)≤(labelCount N k:ℝ)*level t 1 (e/2)
  qfit : 2*((labelCount N k:ℝ)*level t 1 (e/2))*(meshColors k q).card≤
    level t 1 e*(labelCount N k:ℝ)*
      (((labelWidth k:ℝ)/Real.log t-2*(q:ℝ))/(labelWidth k:ℝ))^2
  rbase : 27*(g:ℝ)/(labelWidth k:ℝ)^2≤(g:ℝ)*level t 2 (e/2)
  rfit : 2*((g:ℝ)*level t 2 (e/2))*(meshColors k q).card≤
    (level t 2 e/8)*(g:ℝ)*
      (((labelWidth k:ℝ)/Real.log t-2*(q:ℝ))/(labelWidth k:ℝ))^4

theorem original_rate_witness_eventually {β lo hi η e : ℝ}
    (β0 : 0<β) (lo0 : 0<lo) (lh : lo≤hi)
    (η0 : 0<η) (η1 : η<1) (e0 : 0<e) (K : ℕ) :
    ∀ᶠ N : ℕ in atTop,1≤N ∧
      ((N:ℝ)^(1-η)≤(cutLength η N:ℝ) ∧ (cutLength η N:ℝ)≤2*(N:ℝ)^(1-η)) ∧
      ∀ k∈middleScales N lo hi (rateClock β N),
        let t := rateClock β N
        let D := cutLength η N
        NativeRateWitness N k D (testMesh k t) (cutGroup D k) t e K := by
  let C : ℝ := 20000000+4000000/lo+100/lo^2
  have C0 : 0<C := by unfold C; positivity
  have hi0 : 0<hi := lo0.trans_le lh
  have tInf := rate_clock_infty β0
  have logInf := Real.tendsto_log_atTop.comp tInf
  have hp : 0<1-η := sub_pos.mpr η1
  have win : ∀ᶠ N : ℕ in atTop,hi*(rateClock β N)≤(N:ℝ)^(1-η) := by
    simpa only [pow_one] using clock_pow_subpower β0 hp 1 hi0
  have wide : ∀ᶠ N : ℕ in atTop,32*Real.log (rateClock β N)≤lo*(rateClock β N) := by
    have x := tInf.eventually (log_pow_beats_const (by norm_num : (0:ℝ)<1) 1 (show 0<32/lo by positivity))
    filter_upwards [x] with N h
    rw [pow_one,Real.rpow_one] at h
    exact (div_le_iff₀' lo0).mp (by simpa only [div_mul_eq_mul_div] using h)
  have H := tInf.eventually (log_pow_beats_const (by positivity : 0<e/2) 6 C0)
  have grow := clock_pow_subpower β0 η0 2 (show 0<16+128*(K:ℝ) by positivity)
  filter_upwards [eventually_ge_atTop (1:ℕ),tInf.eventually_ge_atTop 1,
    logInf.eventually_ge_atTop 1,win,wide,H,grow] with N nN t1 log1 win wide logG grow
  have cD := lower_rpow_vol nN η1.le
  refine ⟨nN,cD,?_⟩
  intro k hk
  let t := rateClock β N
  let n := labelCount N k
  let L := labelWidth k
  let D := cutLength η N
  let q := testMesh k t
  let g := cutGroup D k
  let m := n/g
  let S := Real.log t
  let b := t^(e/2)
  let δ := ((L:ℝ)/S-2*(q:ℝ))/(L:ℝ)
  have tp : 0<t := zero_lt_one.trans_le t1
  have Np : (0:ℝ)<N := by exact_mod_cast (zero_lt_one.trans_le nN)
  have N1 : (1:ℝ)≤N := by exact_mod_cast nN
  have hL := (Finset.mem_filter.mp hk).2
  have lp : (0:ℝ)<L := by exact_mod_cast pow_pos (by decide : 0<(2:ℕ)) k
  have lg := zero_lt_one.trans_le log1
  have posCov : (0:ℝ)<(N:ℝ)^(1-η) := Real.rpow_pos_of_pos Np _
  have dR : (0:ℝ)<D := posCov.trans_le cD.1
  have dP : 0<D := by exact_mod_cast dR
  have LD : L≤D := by
    have h : (L:ℝ)≤D := hL.2.trans (win.trans cD.1)
    exact_mod_cast h
  have long : (N:ℝ)^(1-η)*(N:ℝ)^η=N := by
    rw [←Real.rpow_add Np,show 1-η+η=1 by ring,Real.rpow_one]
  have t2 : (1:ℝ)≤t^2 := one_le_pow₀ t1
  have grows : (16+128*(K:ℝ))*t^2≤(N:ℝ)^η := grow
  have ep16 : 16≤(N:ℝ)^η := by
    have u := mul_le_mul_of_nonneg_left t2 (by positivity : 0≤16+128*(K:ℝ))
    linarith only [grows,u,Nat.cast_nonneg (α:=ℝ) K]
  have cut8 : 8*D≤N := by
    have h1 := mul_le_mul_of_nonneg_left cD.2 (by norm_num : (0:ℝ)≤8)
    have h2 := mul_le_mul_of_nonneg_left ep16 posCov.le
    have g : 8*(D:ℝ)≤N := by nlinarith only [h1,h2,long]
    exact_mod_cast g
  have physical := cut_group_count dP cut8 k LD
  have w := width_over_test_mesh log1 (wide.trans hL.1)
  have grad : (0:ℝ)<2*S := mul_pos (by norm_num) (zero_lt_one.trans_le (show 1≤S from log1))
  have den : 0<δ := div_pos ((div_pos lp grad).trans_le w.2.1) lp
  have δlo : 1/(2*S)≤δ := by
    unfold δ
    apply (le_div_iff₀ lp).2
    exact (show 1/(2*S)*(L:ℝ)=(L:ℝ)/(2*S) by ring).le.trans w.2.1
  have qg : (labelWidth k:ℝ)/(2*Real.log t)≤(labelWidth k:ℝ)/Real.log t-2*(q:ℝ) := w.2.1
  have posgap := (div_pos lp grad).trans_le qg
  have count := label_count_product (by exact_mod_cast Np) k
  have b0 : 0<b := Real.rpow_pos_of_pos tp _
  have S1 : 1≤S := log1
  have logs (j : ℕ) (x : ℝ) (x0 : 0≤x) (xC : x≤C) (j6 : j≤6) :
      x*S^j≤b := by
    exact (mul_le_mul xC (pow_le_pow_right₀ S1 j6) (by positivity) C0.le).trans logG
  have cmin : (3/lo:ℝ)≤C := by
    have M := div_le_div_of_nonneg_right (by norm_num : (3:ℝ)≤4000000) lo0.le
    have J : (0:ℝ)≤100/lo^2 := by positivity
    unfold C
    linarith only [M,J]
  have b3 : (3/lo:ℝ)≤b := by simpa only [pow_zero,mul_one] using logs 0 (3/lo) (by positivity) cmin (by decide)
  have cmin2 : 27/lo^2≤C := by
    have M := div_le_div_of_nonneg_right (by norm_num : (27:ℝ)≤100) (sq_nonneg lo)
    have J : (0:ℝ)≤4000000/lo := by positivity
    unfold C
    linarith only [M,J]
  have b27 : 27/lo^2≤b := by simpa only [pow_zero,mul_one] using logs 0 (27/lo^2) (by positivity) cmin2 (by decide)
  have c384 : 3840000/lo≤C := by
    have M := div_le_div_of_nonneg_right (by norm_num : (3840000:ℝ)≤4000000) lo0.le
    have J : (0:ℝ)≤100/lo^2 := by positivity
    unfold C
    linarith only [M,J]
  have meanPoly : (3840000/lo)*S^4≤b := logs 4 (3840000/lo) (by positivity) c384 (by decide)
  have bMe : (480000*S^4/(L:ℝ))≤level t 1 e/8 := by
    have be := Real.rpow_le_rpow_of_exponent_le t1 (show e/2≤e by linarith only [e0])
    rw [level_exact tp]
    have Hh : lo*t≤(L:ℝ) := hL.1
    calc
      _ ≤ 480000*S^4/(lo*t) := div_le_div_of_nonneg_left (by positivity) (by positivity) Hh
      _ = ((3840000/lo)*S^4)/t/8 := by field_simp; ring
      _ ≤ t^e/t/8 := div_le_div_of_nonneg_right
        (div_le_div_of_nonneg_right (meanPoly.trans be) tp.le) (by norm_num)
      _ = _ := by rw [pow_one]
  have c20 : (20000000:ℝ)≤C := by
    have A : (0:ℝ)≤4000000/lo := by positivity
    have B : (0:ℝ)≤100/lo^2 := by positivity
    unfold C; linarith only [A,B]
  have scaledQ : 2*(meshColors k q).card≤b*δ^2 := by
    have M := logs 4 320000 (by norm_num) ((by norm_num : (320000:ℝ)≤20000000).trans c20) (by decide)
    have d := pow_le_pow_left₀ (div_nonneg zero_le_one grad.le) δlo 2
    calc
      _ ≤ 80000*S^2 := by nlinarith only [w.2.2.1]
      _ = (320000*S^4)*(1/(2*S))^2 := by field_simp; ring
      _ ≤ b*δ^2 := mul_le_mul M d (by positivity) b0.le
  have scaledR : 2*(meshColors k q).card≤(b/8)*δ^4 := by
    have M := logs 6 10240000 (by norm_num) ((by norm_num : (10240000:ℝ)≤20000000).trans c20) (by decide)
    have d := pow_le_pow_left₀ (div_nonneg zero_le_one grad.le) δlo 4
    calc
      _ ≤ 80000*S^2 := by nlinarith only [w.2.2.1]
      _ = ((10240000*S^6)/8)*(1/(2*S))^4 := by field_simp; ring
      _ ≤ (b/8)*δ^4 := mul_le_mul (div_le_div_of_nonneg_right M (by norm_num)) d (by positivity) (by positivity)
  have q0 : 0≤(n:ℝ)*level t 1 (e/2) := mul_nonneg (by positivity) (positive_level tp _ _).le
  have r0 : 0≤(g:ℝ)*level t 2 (e/2) := mul_nonneg (by positivity) (positive_level tp _ _).le
  have R : (1:ℝ)/t^2≤level t 2 e := by
    rw [level_exact tp]
    exact div_le_div_of_nonneg_right (Real.one_le_rpow t1 e0.le) (by positivity)
  have rem : ((n%g:ℕ):ℝ)≤level t 2 e*(n:ℝ)/2 := by
    have bR : 4*(D:ℝ)/N≤level t 2 e/2 := by
      have f : 4*(D:ℝ)≤8*(N:ℝ)^(1-η) := by linarith only [cD.2]
      have i : (16:ℝ)*t^2≤(N:ℝ)^η := by nlinarith only [grows,mul_nonneg (Nat.cast_nonneg (α:=ℝ) K) (sq_nonneg t)]
      have h := mul_le_mul_of_nonneg_left i posCov.le
      have u : 8*(N:ℝ)^(1-η)/(N:ℝ) ≤ (1/t^2)/2 := by
        apply (div_le_iff₀ Np).2
        rw [div_div,one_div,mul_comm ((t^2*2)⁻¹) (N:ℝ),←div_eq_mul_inv]
        apply (le_div_iff₀ (by positivity : 0<t^2*2)).2
        nlinarith only [h,long]
      exact ((div_le_div_of_nonneg_right f Np.le).trans u).trans
        (div_le_div_of_nonneg_right R (by norm_num))
    calc
      _ ≤ (4*(D:ℝ)/N)*(n:ℝ) := physical.2.2.2
      _ ≤ (level t 2 e/2)*(n:ℝ) := mul_le_mul_of_nonneg_right bR (by positivity)
      _ = _ := by ring
  have pack : (K:ℝ)≤level t 2 e*(m:ℝ)/8 := by
    have i : 128*(K:ℝ)*t^2≤(N:ℝ)^η := by nlinarith only [grows,sq_nonneg t]
    have j1 : (N:ℝ)^η/16≤(N:ℝ)/(8*(D:ℝ)) := by
      apply (le_div_iff₀ (by positivity : 0<8*(D:ℝ))).2
      have c := mul_le_mul_of_nonneg_left cD.2 (Real.rpow_nonneg Np.le η)
      nlinarith only [c,long]
    have j := j1.trans physical.1
    have K0 : (0:ℝ)≤K := by positivity
    have z : 128*(K:ℝ)*t^2≤16*(m:ℝ) := by linarith only [i,j]
    have kz : (K:ℝ)≤(1/t^2)*(m:ℝ)/8 := by
      rw [one_div,←div_eq_inv_mul,div_div]
      apply (le_div_iff₀ (by positivity)).2
      nlinarith only [z]
    exact kz.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right R (by positivity)) (by norm_num))
  refine ⟨log1,dP,by change 2≤D/L+3; exact (by decide : 2≤3).trans (Nat.le_add_left 3 (D/L)),(cut_group_product k LD).1,w.1,posgap,
    qg,by exact_mod_cast count.1,physical.1,physical.2.1,physical.2.2.1,w.2.2.1,
    w.2.2.2.trans bMe,rem,pack,?_,?_,?_,?_⟩
  · simpa only [pow_one] using level_center 1 tp lo0 hL.1 (by norm_num : (0:ℝ)≤3)
      (Nat.cast_nonneg n) (by simpa only [pow_one] using b3)
  · have h := mul_le_mul_of_nonneg_left scaledQ q0
    have bEq := level_times tp 1 e
    nlinarith only [h,show ((n:ℝ)*level t 1 (e/2))*(b*δ^2)
      =level t 1 e*(n:ℝ)*δ^2 by unfold b; rw [←bEq]; ring]
  · exact level_center 2 tp lo0 hL.1 (by norm_num) (Nat.cast_nonneg g) b27
  · have h := mul_le_mul_of_nonneg_left scaledR r0
    have bEq := level_times tp 2 e
    nlinarith only [h,show ((g:ℝ)*level t 2 (e/2))*((b/8)*δ^4)
      =(level t 2 e/8)*(g:ℝ)*δ^4 by unfold b; rw [←bEq]; ring]

end C186Tail
