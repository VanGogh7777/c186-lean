module
public import C186Sum.Middle
public import C186FairCost.Clock

@[expose] public section

/-! The complete padded original all-scale intensity and actual
physical-prefix count tail. This is a conditional estimate: no
annealed environmental integration or spectral cost is included. -/
namespace C186Sum
open Classical Finset Filter Topology C186Pivot C186Intensity C186Factorial C186Tail C186F C186AO C186AL
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5200000

private theorem scales_card {N : ℕ} (N0 : 0<N) : (scales N).card≤N := by
  have h (k : ℕ) : k+1≤(2:ℕ)^k := by
    induction k with
    | zero => decide
    | succ k ih => rw [pow_succ]; omega
  simpa [scales] using (h (Nat.log 2 N)).trans (Nat.pow_log_le_self 2 N0.ne')

private theorem starts_card_le (N k : ℕ) : (starts N k).card≤N := by
  unfold starts
  exact (card_filter_le _ _).trans_eq (card_range _)

private theorem actual_prefix_transfer {N : ℕ} (a : ℤ) (y : C186AT.BinaryLine)
    {γ : ℝ} (γ0 : 0≤γ) (γ1 : γ≤1) (G : (Fin N→Bool)→ℝ) :
    ex (C186AK.kernel γ (C186AR.view a (4*N) y))
        (fun x=>G (physicalPrefix (by omega : N≤4*N) x)) =
      ex (C186AK.kernel γ (C186AR.view a N y)) G := by
  let f : 0+N≤4*N := by omega
  have ident (x : Fin (4*N)→Bool) : physicalPrefix (by omega : N≤4*N) x=view f x := by
    funext i
    simp [physicalPrefix,view,viewEmbedding]
  simp_rw [ident]
  rw [view_expect f γ0 γ1]
  have latent : view f (C186AR.view a (4*N) y)=C186AR.view a N y := by
    funext j
    simp [view,viewEmbedding,C186AR.view]
  rw [latent]

private theorem scale_total {N : ℕ} (N0 : 0<N) {lo hi t H : ℝ}
    (F : ℕ→ℝ)
    (mid : ∀ k∈middleScales N lo hi t,F k≤H)
    (other : ∀ k∈scales N,k∉middleScales N lo hi t→F k≤18/(N:ℝ)^3) :
    (∑ k∈scales N,F k)≤((middleScales N lo hi t).card:ℝ)*H+18/(N:ℝ)^2 := by
  let S := scales N
  let A := middleScales N lo hi t
  let E := 18/(N:ℝ)^3
  have Np : (0:ℝ)<N := by exact_mod_cast N0
  have E0 : 0≤E := by unfold E; positivity
  have point (k : ℕ) (ks : k∈S) : F k≤(if k∈A then H else 0)+E := by
    by_cases ka : k∈A
    · rw [ite_eq_left ka]
      exact (mid _ ka).trans (le_add_of_nonneg_right E0)
    · simpa only [ka,ite_false,zero_add] using other _ ks ka
  have AA : S.filter (fun k=>k∈A)=A := by
    ext k
    simp only [mem_filter]
    exact ⟨fun x=>x.2,fun x=>⟨(mem_filter.mp x).1,x⟩⟩
  have sumA : (∑ k∈S,(if k∈A then H else 0))=(A.card:ℝ)*H := by
    rw [←sum_filter,AA,sum_const,nsmul_eq_mul]
  have Ebound : (S.card:ℝ)*E≤18/(N:ℝ)^2 := by
    have sz : (S.card:ℝ)≤N := by exact_mod_cast scales_card N0
    apply (mul_le_mul_of_nonneg_right sz E0).trans
    unfold E
    field_simp; rfl
  calc
    _ ≤ ∑ k∈S,((if k∈A then H else 0)+E) := sum_le_sum point
    _ = (A.card:ℝ)*H+(S.card:ℝ)*E := by rw [sum_add_distrib,sumA,sum_const,nsmul_eq_mul]
    _ ≤ _ := add_le_add (le_refl _) Ebound

/-- A single fixed middle band makes both **all-scale** upper bounds
hold for the actual Q-star observed prefix, uniformly for its entire
latent line. The native count on N sites is not replaced by the count
on 4N sites; padding is used only for the actual complete label tests. -/
theorem native_all_scale_conditional_intensity {u v Γ δ M : ℝ}
    (u0 : 0<u) (uv : u<v) (Γ0 : 0≤Γ) (Γ1 : Γ≤1)
    (drift : u<(1-Γ)*(u+v)/2) (δp : 0<δ) (M0 : 0≤M) :
    let β := C186AJ.kappa 0 u v
    ∃ lo>0, ∃ hi≥lo, ∃ C>0, ∃ T≥2,
      ∀ {N : ℕ} (_N0 : 0<N) {t γ : ℝ}, T≤t →
      0≤γ→γ≤Γ→Real.log (N:ℝ)=β*t→γ*t≤M*Real.log t→
      ∀ (a : ℤ) (y : C186AT.BinaryLine),
      let U := (N:ℝ)*Real.exp (-C186AJ.kappa γ u v*t)
      let B := nativeB a N lo hi t y
      let S := nativeLabelSum N (fun _q h=>tag_fit_of_padding le_rfl h) γ u v δ t (C186AR.view a (4*N) y)
      S≤C*(1+U*B) ∧ S≤C*U ∧
      ∀ r : ℕ, ex (C186AK.kernel γ (C186AR.view a N y))
        (fun x=>indicator (r≤countLow u v (Real.exp (-t)) x)) ≤
        min 1 ((min (C*(1+U*B)) (C*U))^r/(Nat.factorial r:ℝ)) := by
  dsimp only
  let β := C186AJ.kappa 0 u v
  obtain ⟨lo,lo0,lo1,T,T2,short⟩ := short_cutoff u0 δp
  obtain ⟨hi,hilo,long⟩ := large_cutoff (lo:=lo) u0 uv Γ0 Γ1 drift δp
  obtain ⟨J,count⟩ := mid_card_constant (hi:=hi) lo0
  obtain ⟨K,K0,mid⟩ := original_middle_summed u0 uv Γ0 Γ1 drift δp lo0 lo1 hilo M0
  let C := (J:ℝ)*K+18
  have C0 : 0<C := by unfold C; positivity
  refine ⟨lo,lo0,hi,hilo,C,C0,T,T2,?_⟩
  intro N N0 t γ Tt γ0 γΓ clock cost a y
  have t2 : 2≤t := T2.trans Tt
  have t1 : 1<t := (by norm_num : (1:ℝ)<2).trans_le t2
  have tp : 0<t := zero_lt_one.trans t1
  have γ1 := γΓ.trans Γ1
  let U := (N:ℝ)*Real.exp (-C186AJ.kappa γ u v*t)
  let B := nativeB a N lo hi t y
  let X := C186AR.view a (4*N) y
  let S := nativeLabelSum N (fun _q h=>tag_fit_of_padding le_rfl h) γ u v δ t X
  let F (k : ℕ) := ∑ b∈starts N k,nativeLabelProb γ u v t X (originalWeights δ t) b k
  have U1 : 1≤U := by
    have driftγ := drift.trans_le (by
      have h := mul_le_mul_of_nonneg_right γΓ (show 0≤u+v by linarith)
      linarith only [h] : (1-Γ)*(u+v)/2≤(1-γ)*(u+v)/2)
    have rt : C186AJ.kappa γ u v≤β :=
      C186AP.root_antitone le_rfl γ0 γ1 u0 uv driftγ
    have np : (0:ℝ)<N := by exact_mod_cast N0
    unfold U
    rw [←Real.exp_zero,←Real.exp_log np,←Real.exp_add]
    change Real.log (N:ℝ)=β*t at clock
    rw [clock]
    exact Real.exp_le_exp.mpr (by nlinarith only [mul_nonneg (sub_nonneg.mpr rt) tp.le])
  have B0 : 0≤B := B_nonnegative _ _ _ _ _ _
  have both (k : ℕ) (km : k∈middleScales N lo hi t) :
      F k≤K*(1+U*B) ∧ F k≤K*U := mid N0 t1 γ0 γΓ clock cost a y k km
  have out (k : ℕ) (ks : k∈scales N) (km : k∉middleScales N lo hi t) : F k≤18/(N:ℝ)^3 := by
    by_cases below : (labelWidth k:ℝ)<lo*t
    · have e (b : ℕ) (bs : b∈starts N k) :
          nativeLabelProb γ u v t X (originalWeights δ t) b k=0 :=
        short X γ0 γ1 uv.le Tt b k (start_two_right bs ks) (by exact_mod_cast below)
      unfold F
      exact (sum_eq_zero e).le.trans (by positivity)
    · have above : hi*t<(labelWidth k:ℝ) := by
        by_contra! z
        exact km (mem_filter.mpr ⟨ks,not_lt.mp below,z⟩)
      have bounds (b : ℕ) (bs : b∈starts N k) :
          nativeLabelProb γ u v t X (originalWeights δ t) b k≤18/(N:ℝ)^4 :=
        long N0 X γ0 γΓ t1.le clock b k (start_two_right bs ks) ks (by exact_mod_cast above)
      have card : ((starts N k).card:ℝ)≤N := by exact_mod_cast starts_card_le N k
      have np : (0:ℝ)<N := by exact_mod_cast N0
      calc
        F k ≤ ∑ _b∈starts N k,18/(N:ℝ)^4 := sum_le_sum bounds
        _ = ((starts N k).card:ℝ)*(18/(N:ℝ)^4) := by simp [nsmul_eq_mul]
        _ ≤ (N:ℝ)*(18/(N:ℝ)^4) := mul_le_mul_of_nonneg_right card (by positivity)
        _ = 18/(N:ℝ)^3 := by field_simp
  have seq : S=∑ k∈scales N,F k := scale_sum_exact γ u v δ t X γ0 γ1
  have simpBound {x : ℝ} (x1 : 1≤x) (h : ∀ k∈middleScales N lo hi t,F k≤K*x) :
      S≤C*x := by
    rw [seq]
    have tO := scale_total N0 F h out
    have cardB : ((middleScales N lo hi t).card:ℝ)≤J := by exact_mod_cast count N tp
    have a := mul_le_mul_of_nonneg_right cardB (show 0≤K*x by positivity)
    have b := mul_le_mul_of_nonneg_left x1 (show (0:ℝ)≤18 by norm_num)
    have n1 : (1:ℝ)≤N := by exact_mod_cast N0
    have residual : 18/(N:ℝ)^2≤18 := by
      have pos : 0<(N:ℝ) := zero_lt_one.trans_le n1
      apply (div_le_iff₀ (by positivity)).2
      nlinarith only [sq_nonneg ((N:ℝ)-1),n1]
    unfold C
    linarith only [tO,a,b,residual,show ((J:ℝ)*K+18)*x=(J:ℝ)*(K*x)+18*x by ring]
  have x1 : 1≤1+U*B := le_add_of_nonneg_right (mul_nonneg (zero_le_one.trans U1) B0)
  have s1 := simpBound x1 (fun k km=>(both k km).1)
  have s2 := simpBound U1 (fun k km=>(both k km).2)
  refine ⟨s1,s2,?_⟩
  intro r
  let G (x : Fin N→Bool) := indicator (r≤countLow u v (Real.exp (-t)) x)
  have pre := actual_prefix_transfer a y γ0 γ1 G
  change ex (C186AK.kernel γ (C186AR.view a N y)) G≤_
  rw [←pre]
  apply (native_conditional_tail (by omega : N≤4*N) (fun _q h=>tag_fit_of_padding le_rfl h)
    γ0 γ1 (show -v≤u by linarith) δp tp X r).trans
  refine min_le_min_left 1 ?_
  have S0 : 0≤S := by
    rw [seq]
    apply sum_nonneg
    intro k _
    apply sum_nonneg
    intro b _
    unfold nativeLabelProb
    rw [←ex_const (physical_channel_law γ0 γ1 X) 0]
    exact ex_mono (physical_channel_law γ0 γ1 X) (fun _=>by unfold indicator; split <;> norm_num)
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ S0 (le_min s1 s2) r) (by positivity)

/-- Original normalized exposure (including h=1 and h=2): the
quantitative near-erasure premise of the finite conditional theorem
is derived from the original root clocks, not a new model assumption. -/
theorem original_normalized_all_scale_conditional
    {u v Γ δ h : ℝ} (u0 : 0<u) (uv : u<v) (Γ0 : 0≤Γ) (Γ1 : Γ≤1)
    (drift : u<(1-Γ)*(u+v)/2) (δp : 0<δ) (hh : h∈Set.Icc (1:ℝ) 2)
    (γ : ℕ→ℝ) (noise : ∀ᶠ N : ℕ in atTop,0≤γ N ∧ γ N≤Γ)
    (exposure : Tendsto (fun N : ℕ=>
      let t := rateClock (C186AJ.kappa 0 u v) N
      Real.log ((N:ℝ)*Real.exp (-C186AJ.kappa (γ N) u v*t))/Real.log t)
      atTop (𝓝 h)) :
    ∃ lo>0, ∃ hi≥lo, ∃ C>0, ∀ᶠ N : ℕ in atTop,
      ∀ (a : ℤ) (y : C186AT.BinaryLine),
      let t := rateClock (C186AJ.kappa 0 u v) N
      let U := (N:ℝ)*Real.exp (-C186AJ.kappa (γ N) u v*t)
      let B := nativeB a N lo hi t y
      let S := nativeLabelSum N (fun _q h=>tag_fit_of_padding le_rfl h)
        (γ N) u v δ t (C186AR.view a (4*N) y)
      S≤C*(1+U*B) ∧ S≤C*U ∧
      ∀ r : ℕ, ex (C186AK.kernel (γ N) (C186AR.view a N y))
        (fun x=>indicator (r≤countLow u v (Real.exp (-t)) x)) ≤
        min 1 ((min (C*(1+U*B)) (C*U))^r/(Nat.factorial r:ℝ)) := by
  let β := C186AJ.kappa 0 u v
  have βp : 0<β := (C186AJ.root_spec (γ:=0) le_rfl zero_le_one u0 (by linarith only [uv])).1
  let t (N : ℕ) := rateClock β N
  obtain ⟨D,Dp,root⟩ := C186FairCost.diagonal_root_slow u0 uv Γ1 drift
  obtain ⟨lo,lo0,hi,hilo,C,Cp,T,T2,bound⟩ :=
    native_all_scale_conditional_intensity u0 uv Γ0 Γ1 drift δp
      (M:=3*D) (by positivity)
  have tlim : Tendsto t atTop atTop :=
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).atTop_div_const βp
  have co := exposure.eventually (gt_mem_nhds (show h<3 by linarith only [hh.2]))
  refine ⟨lo,lo0,hi,hilo,C,Cp,?_⟩
  filter_upwards [noise,eventually_ge_atTop (1:ℕ),tlim.eventually_ge_atTop T,co] with N ng nn tT cr
  have np : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have p : 0<t N := (by norm_num : (0:ℝ)<2).trans_le (T2.trans tT)
  have l : 0<Real.log (t N) := Real.log_pos ((by norm_num : (1:ℝ)<2).trans_le (T2.trans tT))
  have clock : Real.log (N:ℝ)=β*t N := by unfold t rateClock; field_simp
  have cost : γ N*t N≤3*D*Real.log (t N) := by
    change Real.log ((N:ℝ)*Real.exp (-C186AJ.kappa (γ N) u v*t N))/Real.log (t N)<3 at cr
    rw [Real.log_mul np.ne' (Real.exp_pos _).ne',Real.log_exp,clock] at cr
    have q := (div_lt_iff₀ l).1 cr
    have s := mul_le_mul_of_nonneg_right (root (γ N) ng.1 ng.2) p.le
    have z := mul_le_mul_of_nonneg_left q.le Dp.le
    change γ N*t N≤D*(β-C186AJ.kappa (γ N) u v)*t N at s
    nlinarith only [s,z]
  exact bound (by omega) tT ng.1 ng.2 clock cost

end
end C186Sum
