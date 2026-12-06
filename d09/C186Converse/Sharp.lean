module
public import C186Converse.ThreeBands

@[expose] public section

/-! The sharp C186 §9 converse and matching rate for the same original
fixed material and the actual observed length-N singular-value count.
There is no optimization over a larger class of materials. -/
namespace C186Converse
open Classical Set Finset Filter MeasureTheory C186AV C186AO C186AL C186AT C186Tail C186DenseCost
open scoped Topology ENNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7200000

/-- The native annealed probability ceiling, obtained by integrating the
regular, partial, and dense environmental cases under the original Q*. -/
theorem native_qstar_probability_ceiling
    {b₀ ξ : ℝ} (b0 : 0<b₀) (b1 : b₀<1) (ξ1 : 1≤ξ)
    {bstar : ℝ} (bs : bstar∈Icc (0:ℝ) 1) (a : ℤ)
    {u v γmax d h : ℝ} (u0 : 0<u) (uv : u<v)
    (g0 : 0≤γmax) (g1 : γmax≤1) (drift : u<(1-γmax)*(u+v)/2) (dp : 0<d)
    (hh : h∈Icc (1:ℝ) 2)
    {N r : ℕ→ℕ} {t γ : ℕ→ℝ} (Ninf : Tendsto N atTop atTop)
    (noise : ∀ᶠ k in atTop,0≤γ k ∧ γ k≤γmax)
    (clock : ∀ᶠ k in atTop,t k=Real.log (N k:ℝ)/(C186AJ.kappa 0 u v))
    (expo : Tendsto (fun k=>Real.log ((N k:ℝ)*Real.exp (-(C186AJ.kappa (γ k) u v)*t k))/Real.log (t k))
      atTop (𝓝 h))
    (rank : Tendsto (fun k=>(r k:ℝ)*Real.log (Real.log (N k:ℝ))/Real.log (N k:ℝ)) atTop (𝓝 d)) :
    let P := denseMixedMaterial b0 b1 ξ1 bs
    let p := fun k=>(actualObservedWindow (P.map (C186AR.view a (N k))) (γ k)).real
      {x | r k≤countLow u v (Real.exp (-t k)) x}
    let cost := min d (min (ξ+d*(2-h)) (ξ+2))
    ∀ ε>0,∀ᶠ k in atTop,p k≤(N k:ℝ)^(-cost+ε) := by
  dsimp only
  intro ε eps
  let β := C186AJ.kappa 0 u v
  have βp : 0<β := (C186AJ.root_spec (γ:=0) le_rfl zero_le_one u0 (by linarith only [uv])).1
  let P := denseMixedMaterial b0 b1 ξ1 bs
  let c := min d (min (ξ+d*(2-h)) (ξ+2))
  let p := fun k=>(actualObservedWindow (P.map (C186AR.view a (N k))) (γ k)).real
      {x | r k≤countLow u v (Real.exp (-t k)) x}
  let ell := fun k=>Real.log (N k:ℝ)
  let U := fun k=>(N k:ℝ)*Real.exp (-C186AJ.kappa (γ k) u v*t k)
  let e := ε/(16*(d+1))
  let η := ε/8
  have ep : 0<e := div_pos eps (by positivity)
  have ηp : 0<η := by unfold η; positivity
  have small : 2*d*e≤ε/8 := by
    unfold e
    have de := mul_le_mul_of_nonneg_right (show d≤d+1 by linarith) eps.le
    calc
      _ = (2*d*ε)/(16*(d+1)) := by ring
      _ ≤ _ := (div_le_iff₀ (by positivity)).2 (by nlinarith only [de])
  obtain ⟨D,Dp,root⟩ := C186FairCost.diagonal_root_slow u0 uv g1 drift
  obtain ⟨lo,lo0,hi,hilo,C,Cp,T,T2,cond⟩ :=
    C186Sum.native_all_scale_conditional_intensity u0 uv g0 g1 drift (δ:=1) (by norm_num)
      (M:=3*D) (by positivity)
  have Tinf : Tendsto t atTop atTop := ((Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop.comp Ninf)).atTop_div_const βp).congr' (clock.mono fun _ h=>h.symm)
  have A := expo.eventually (gt_mem_nhds (show h<h+e by linarith only [ep]))
  have co := expo.eventually (gt_mem_nhds (show h<3 by linarith only [hh.2]))
  have tails := Ninf.eventually
    (original_native_environment_two_thresholds b0 b1 bs ξ1 βp lo0 hilo a ep ηp)
  have Freg := normalized_factorial_cut (A:=2*e) (K:=2*C) βp dp (by positivity) ηp Ninf clock rank
  have Fpart := normalized_factorial_cut (A:=h-1+2*e) (K:=2*C) βp dp (by positivity) ηp Ninf clock rank
  have absorb : ∀ᶠ k in atTop,(3:ℝ)≤(N k:ℝ)^(ε/2) :=
    ((tendsto_rpow_atTop (show 0<ε/2 by positivity)).comp
      (tendsto_natCast_atTop_atTop.comp Ninf)).eventually_ge_atTop 3
  filter_upwards [Ninf.eventually_ge_atTop 1,noise,clock,Tinf.eventually_ge_atTop T,A,co,tails,Freg,Fpart,absorb]
    with k nk ng time Tk A co TL FR FP absb
  have np : (0:ℝ)<N k := by exact_mod_cast (show 0<N k by omega)
  have n1 : (1:ℝ)≤N k := by exact_mod_cast nk
  have gt : 1<t k := (by norm_num : (1:ℝ)<2).trans_le (T2.trans Tk)
  have tp : 0<t k := zero_lt_one.trans gt
  have lg : 0<Real.log (t k) := Real.log_pos gt
  have Up : 0<U k := by unfold U; positivity
  have gamma1 := ng.2.trans g1
  have native : ell k=β*t k := by
    change t k=ell k/β at time
    rw [time]
    field_simp
  have cost : γ k*t k≤3*D*Real.log (t k) := by
    change Real.log (U k)/Real.log (t k)<3 at co
    have s := (div_lt_iff₀ lg).1 co
    unfold U at s
    change Real.log ↑(N k)=β*t k at native
    rw [Real.log_mul np.ne' (Real.exp_pos _).ne',Real.log_exp,native] at s
    have q := mul_le_mul_of_nonneg_right (root (γ k) ng.1 ng.2) tp.le
    change γ k*t k≤D*(β-C186AJ.kappa (γ k) u v)*t k at q
    nlinarith only [q,mul_le_mul_of_nonneg_left s.le Dp.le]
  have Ubd : U k≤(t k)^(h+e) := by
    change Real.log (U k)/Real.log (t k)<h+e at A
    apply (Real.log_le_log_iff Up (Real.rpow_pos_of_pos tp _)).1
    rw [Real.log_rpow tp]
    exact ((div_lt_iff₀ lg).1 A).le
  have bounds := cond (by omega : 0<N k) Tk ng.1 ng.2 native cost a
  have pol {y : BinaryLine} (aB : ℝ)
      (value : C*(1+U k*nativeB a (N k) lo hi (t k) y)≤(2*C)*(t k)^aB) :
      observedTail (γ k) u v (t k) (r k) (C186AR.view a (N k) y)≤
        ((2*C)*(t k)^aB)^(r k)/(r k).factorial := by
    have inner := (bounds y).2.2 (r k)
    change C186AL.ex _ (fun x=>C186Intensity.indicator (r k≤countLow u v (Real.exp (-t k)) x))≤_ at inner
    have eq : observedTail (γ k) u v (t k) (r k) (C186AR.view a (N k) y)=
        C186AL.ex (C186AK.kernel (γ k) (C186AR.view a (N k) y))
          (fun x=>C186Intensity.indicator (r k≤countLow u v (Real.exp (-t k)) x)) := by
      unfold observedTail C186AL.event
      apply congrArg (C186AL.ex (C186AK.kernel (γ k) (C186AR.view a (N k) y)))
      funext x
      by_cases yes : r k≤countLow u v (Real.exp (-t k)) x <;>
        simp [C186Intensity.indicator,yes]
    rw [eq]
    apply inner.trans
    apply (min_le_right _ _).trans
    have B0 := C186Sum.B_nonnegative a (N k) lo hi (t k) y
    have a0 : 0≤C*(1+U k*nativeB a (N k) lo hi (t k) y) := by positivity
    have q0 : 0≤C*U k := by positivity
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact pow_le_pow_left₀ (le_min a0 q0) ((min_le_left _ _).trans value) _
  let er := -d*(1-2*e)+η
  let es := -d*(1-(h-1+2*e))+η
  let Areg := (N k:ℝ)^er
  let Apart := (N k:ℝ)^es
  have reg (y : BinaryLine) (hy : nativeB a (N k) lo hi (t k) y≤level (t k) 2 e) :
      observedTail (γ k) u v (t k) (r k) (C186AR.view a (N k) y)≤Areg := by
    have bb := (native_band_polynomial_budget gt.le Cp ep.le hh Ubd
      (C186Sum.B_nonnegative a (N k) lo hi (t k) y)).1 hy
    exact (pol (2*e) bb).trans FR
  have part (y : BinaryLine) (hy : nativeB a (N k) lo hi (t k) y≤level (t k) 1 e) :
      observedTail (γ k) u v (t k) (r k) (C186AR.view a (N k) y)≤Apart := by
    have bb := (native_band_polynomial_budget gt.le Cp ep.le hh Ubd
      (C186Sum.B_nonnegative a (N k) lo hi (t k) y)).2 hy
    exact (pol (h-1+2*e) bb).trans FP
  have whole := native_three_band_integral b0 b1 bs ξ1 ng.1 gamma1 tp
    (show 0≤Areg by unfold Areg; positivity) (show 0≤Apart by unfold Apart; positivity) a reg part
  have t_eq : rateClock β (N k)=t k := time.symm
  dsimp only at TL
  rw [t_eq] at TL
  let budget := (N k:ℝ)^(-c+ε/2)
  have br : Areg≤budget := by
    apply Real.rpow_le_rpow_of_exponent_le n1
    have p : c≤d := min_le_left _ _
    unfold er η
    nlinarith only [p,small,eps.le]
  have bs' : (N k:ℝ)^(-ξ+η)*Apart≤budget := by
    unfold Apart
    rw [←Real.rpow_add np]
    apply Real.rpow_le_rpow_of_exponent_le n1
    have p : c≤ξ+d*(2-h) := (min_le_right _ _).trans (min_le_left _ _)
    unfold es η
    nlinarith only [p,small,eps.le]
  have bd : (N k:ℝ)^(-ξ-2+η)≤budget := by
    apply Real.rpow_le_rpow_of_exponent_le n1
    have p : c≤ξ+2 := (min_le_right _ _).trans (min_le_right _ _)
    unfold η
    linarith only [p,eps.le]
  change p k≤(N k:ℝ)^(-c+ε)
  calc
    _ ≤ Areg+P.real {y | level (t k) 2 e<nativeB a (N k) lo hi (t k) y}*Apart+
        P.real {y | level (t k) 1 e<nativeB a (N k) lo hi (t k) y} := whole
    _ ≤ budget+budget+budget := add_le_add (add_le_add br
      ((mul_le_mul_of_nonneg_right TL.2 (by unfold Apart; positivity)).trans bs')) (TL.1.trans bd)
    _ = 3*budget := by ring
    _ ≤ (N k:ℝ)^(ε/2)*budget := mul_le_mul_of_nonneg_right absb (by unfold budget; positivity)
    _ = _ := by unfold budget; rw [←Real.rpow_add np]; congr 1; ring

/-- Sharp matching §9 rate for the very same fixed stationary mixed
material and for all calibrated physical length sequences. Positivity
is derived from the genuine attainable native arms, not assumed in
the converse or hidden by a convention for log zero. -/
theorem native_qstar_sharp_spectral_log_cost
    {b₀ ξ : ℝ} (b0 : 0<b₀) (b1 : b₀<1) (ξ1 : 1≤ξ)
    {bstar : ℝ} (bs : bstar∈Icc (0:ℝ) 1) (star : 0<bstar) (a : ℤ)
    {u v γmax d h : ℝ} (u0 : 0<u) (uv : u<v)
    (g0 : 0≤γmax) (g1 : γmax≤1) (drift : u<(1-γmax)*(u+v)/2) (dp : 0<d)
    (hh : h∈Icc (1:ℝ) 2)
    {N r : ℕ→ℕ} {t γ : ℕ→ℝ} (Ninf : Tendsto N atTop atTop)
    (noise : ∀ᶠ k in atTop,0≤γ k ∧ γ k≤γmax)
    (clock : ∀ᶠ k in atTop,t k=Real.log (N k:ℝ)/(C186AJ.kappa 0 u v))
    (expo : Tendsto (fun k=>Real.log ((N k:ℝ)*Real.exp (-(C186AJ.kappa (γ k) u v)*t k))/Real.log (t k))
      atTop (𝓝 h))
    (rank : Tendsto (fun k=>(r k:ℝ)*Real.log (Real.log (N k:ℝ))/Real.log (N k:ℝ)) atTop (𝓝 d)) :
    let P := denseMixedMaterial b0 b1 ξ1 bs
    let p := fun k=>(actualObservedWindow (P.map (C186AR.view a (N k))) (γ k)).real
      {x | r k≤countLow u v (Real.exp (-t k)) x}
    let cost := min d (min (ξ+d*(2-h)) (ξ+2))
    (∀ᶠ k in atTop,0<p k) ∧
    Tendsto (fun k=>-Real.log (p k)/Real.log (N k:ℝ)) atTop (𝓝 cost) := by
  dsimp only
  let P := denseMixedMaterial b0 b1 ξ1 bs
  let p := fun k=>(actualObservedWindow (P.map (C186AR.view a (N k))) (γ k)).real
      {x | r k≤countLow u v (Real.exp (-t k)) x}
  let c := min d (min (ξ+d*(2-h)) (ξ+2))
  have upper := C186FairCost.native_three_attainable_log_cost_uppers b0 b1 ξ1 bs star a u0 uv g0 g1 drift dp hh
    Ninf noise clock expo rank
  have converse := native_qstar_probability_ceiling b0 b1 ξ1 bs a u0 uv g0 g1 drift dp hh
    Ninf noise clock expo rank
  have pos : ∀ᶠ k in atTop,0<p k := by
    filter_upwards [Ninf.eventually_ge_atTop 1,upper 1 zero_lt_one] with k n q
    have npos : (0:ℝ)<N k := by exact_mod_cast (show 0<N k by omega)
    exact (Real.rpow_pos_of_pos npos _).trans_le q.1
  have lg := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp Ninf)).eventually_gt_atTop 0
  refine ⟨pos,tendsto_order.2 ⟨?_,?_⟩⟩
  · intro l lc
    let e := (c-l)/2
    have ep : 0<e := by unfold e; linarith
    filter_upwards [Ninf.eventually_ge_atTop 1,lg,pos,converse e ep] with k n ln pp bd
    have npos : (0:ℝ)<N k := by exact_mod_cast (show 0<N k by omega)
    have q := Real.log_le_log pp bd
    rw [Real.log_rpow npos] at q
    change Real.log (p k)≤(-c+e)*Real.log (N k:ℝ) at q
    change 0<Real.log (N k:ℝ) at ln
    have low : c-e≤-Real.log (p k)/Real.log (N k:ℝ) := by
      apply (le_div_iff₀ ln).2
      nlinarith only [q]
    exact (show l<c-e by unfold e; linarith).trans_le low
  · intro l lc
    let e := (l-c)/2
    have ep : 0<e := by unfold e; linarith
    filter_upwards [upper e ep] with k bd
    exact bd.2.trans_lt (show c+e<l by unfold e; linarith)

end
end C186Converse

