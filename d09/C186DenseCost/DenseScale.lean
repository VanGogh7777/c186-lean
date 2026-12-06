module
public import C186DenseCost.DensePhysical

@[expose] public section

/-! Eventual integer dyadic fitting and a logarithmic calibration of
the actual scale-local environmental charge. -/
noncomputable section
namespace C186DenseCost
open Classical Set Filter C186AR C186AZ C186BB C186BC C186BD
open scoped Topology ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

theorem poly_dyadic_small {e : ℝ} (ep : 0<e) (n : ℕ) :
    Tendsto (fun j : ℕ=>((j:ℝ)+1)^n/(horizonScale j:ℝ)^e) atTop (𝓝 0) := by
  let a := Real.log 2*e
  have ap : 0<a := mul_pos (Real.log_pos (by norm_num)) ep
  have jinf : Tendsto (fun j : ℕ=>(j:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have inf := jinf.const_mul_atTop ap
  have f := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp inf).const_mul
    (Real.exp a/a^n)
  rw [mul_zero] at f
  refine f.congr fun j=>?_ 
  change (Real.exp a/a^n)*((a*((j:ℝ)+1))^n*Real.exp (-(a*((j:ℝ)+1))))=_
  have expEq : (horizonScale j:ℝ)^e=Real.exp (a*(j:ℝ)) := by
    unfold horizonScale
    rw [Nat.cast_pow,Nat.cast_ofNat,Real.rpow_def_of_pos (by positivity),Real.log_pow]
    congr 1
    dsimp [a]
    ring
  have fEq : Real.exp (a*((j:ℝ)+1))=Real.exp a*Real.exp (a*(j:ℝ)) := by
    rw [←Real.exp_add]
    congr 1
    ring
  rw [expEq,Real.exp_neg,fEq,mul_pow]
  field_simp [ap.ne']
  simp [a,mul_pow]

theorem width_poly {j : ℕ} (j2 : 2≤j) :
    (partialWidth j:ℝ)≤2*((j:ℝ)+1)^2 := by
  have l := Real.log_le_sub_one_of_pos (show 0<(j:ℝ)+1 by positivity)
  calc
    _ = (sparseWidth j:ℝ) := by rfl
    _ ≤ 2*(j:ℝ)*Real.log ((j:ℝ)+1) := literal_sparse_width_log_upper j2
    _ ≤ _ := by
      have jo : 0≤(j:ℝ) := Nat.cast_nonneg _
      have h := mul_le_mul_of_nonneg_left (show Real.log ((j:ℝ)+1)≤j by linarith only [l]) (show 0≤2*(j:ℝ) by positivity)
      nlinarith only [h,jo]

theorem fits_eventually : ∀ᶠ j : ℕ in atTop,FitsDense j := by
  have fit := native_eventual_width_fits
  have small := (poly_dyadic_small (e:=1) (by norm_num) 10).eventually
    (gt_mem_nhds (show (0:ℝ)<1/2048 by norm_num))
  filter_upwards [fit,small,eventually_ge_atTop (2:ℕ)] with j fj sa j2
  have u : ⌈Real.logb 2 ((j:ℝ)*Real.log ((j:ℝ)+1))⌉₊≤j := by
    exact (Nat.pow_le_pow_iff_right (show 1<(2:ℕ) by decide)).mp fj
  have dvd : partialWidth j∣denseWidth j := by
    unfold partialWidth denseWidth
    exact dvd_mul_of_dvd_right (Nat.pow_dvd_pow _ u) _
  have eq : denseLeaves j*partialWidth j=denseWidth j := Nat.div_mul_cancel dvd
  have hS := width_poly j2
  have hH : 0<(horizonScale j:ℝ) := by unfold horizonScale;positivity
  have sa' : ((j:ℝ)+1)^10<horizonScale j/2048 := by
    rw [Real.rpow_one] at sa
    have h := (div_lt_iff₀ hH).mp sa
    linarith only [h]
  have poly : (partialWidth j:ℝ)^5≤32*((j:ℝ)+1)^10 := by
    have p := pow_le_pow_left₀ (Nat.cast_nonneg _) hS 5
    rw [mul_pow,←pow_mul] at p
    norm_num at p
    exact p
  refine ⟨j2,eq,?_⟩
  have q : (denseLeaves j:ℝ)*(partialWidth j:ℝ)=denseWidth j := by exact_mod_cast eq
  have t : (denseWidth j:ℝ)=4*(horizonScale j:ℝ) := by unfold denseWidth horizonScale;push_cast;rfl
  have sp : 0<(partialWidth j:ℝ) := by exact_mod_cast partial_width_pos j
  apply le_of_mul_le_mul_right _ sp
  rw [q,t,show (256:ℝ)*(partialWidth j:ℝ)^4*(partialWidth j:ℝ)=256*(partialWidth j:ℝ)^5 by ring]
  nlinarith only [poly,sa']

theorem size_eventually : ∀ᶠ j : ℕ in atTop,64*partialWidth j≤horizonScale j := by
  have small := (poly_dyadic_small (e:=1) (by norm_num) 2).eventually
    (gt_mem_nhds (show (0:ℝ)<1/128 by norm_num))
  filter_upwards [small,eventually_ge_atTop (2:ℕ)] with j h j2
  have hp : 0<(horizonScale j:ℝ) := by unfold horizonScale;positivity
  rw [Real.rpow_one] at h
  have q := (div_lt_iff₀ hp).mp h
  have z : (64:ℝ)*(partialWidth j:ℝ)≤horizonScale j := by
    linarith only [mul_le_mul_of_nonneg_left (width_poly j2) (show 0≤(64:ℝ) by norm_num),q]
  exact_mod_cast z

theorem start_eventually {bstar ξ : ℝ} (bs : bstar∈Icc (0:ℝ) 1) (ξ0 : 0≤ξ) :
    ∀ᶠ j : ℕ in atTop,∀ N : ℕ,N≤2*horizonScale j →
      (((denseWidth j)+N:ℕ):ℝ)*(denseTheta bs ξ0 j:ℝ)≤1/2 := by
  filter_upwards [eventually_ge_atTop (2:ℕ)] with j j2
  intro N hn
  let T := (denseWidth j:ℝ)
  have T1 : 1≤T := by
    change 1≤(denseWidth j:ℝ)
    have := denseWidth_ge j
    exact_mod_cast (by omega : 1≤denseWidth j)
  have Tp : 0<T := zero_lt_one.trans_le T1
  have N1 : N≤denseWidth j := by unfold denseWidth horizonScale at *; omega
  have t : ((denseWidth j+N:ℕ):ℝ)≤2*T := by
    have h : (N:ℝ)≤T := by change (N:ℝ)≤(denseWidth j:ℝ); exact_mod_cast N1
    push_cast
    linarith only [h]
  have th : 0≤(denseTheta bs ξ0 j:ℝ) := (denseTheta bs ξ0 j).2.1
  have y : T^(-1-ξ)≤T^(-1:ℝ) := Real.rpow_le_rpow_of_exponent_le T1 (by linarith)
  have z : T*(denseTheta bs ξ0 j:ℝ)≤squareBudget j := by
    change T*(bstar*squareBudget j*T^(-1-ξ))≤squareBudget j
    have hb : 0≤squareBudget j := by unfold squareBudget;positivity
    have H := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left y
      (mul_nonneg bs.1 hb)) Tp.le
    apply H.trans
    rw [Real.rpow_neg_one]
    calc
      _ = bstar*squareBudget j := by field_simp
      _ ≤ squareBudget j := by
        exact mul_le_of_le_one_left (by unfold squareBudget;positivity) bs.2
  apply (mul_le_mul_of_nonneg_right t th).trans
  have e : (2:ℝ)*squareBudget j≤1/2 := by
    unfold squareBudget
    have jr : (2:ℝ)≤j := by exact_mod_cast j2
    rw [mul_one_div]
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith only [jr,sq_nonneg (j:ℝ)]
  linarith only [z,e]

theorem rank_room_eventually : ∀ᶠ j : ℕ in atTop,128*j*partialWidth j≤horizonScale j := by
  have small := (poly_dyadic_small (e:=1) (by norm_num) 3).eventually
    (gt_mem_nhds (show (0:ℝ)<1/256 by norm_num))
  filter_upwards [small,eventually_ge_atTop (2:ℕ)] with j h j2
  have hp : 0<(horizonScale j:ℝ) := by unfold horizonScale;positivity
  rw [Real.rpow_one] at h
  have q := (div_lt_iff₀ hp).mp h
  have l := mul_le_mul_of_nonneg_left (width_poly j2)
    (show 0≤(128:ℝ)*(j:ℝ) by positivity)
  have q' : (128:ℝ)*(j:ℝ)*(2*((j:ℝ)+1)^2)≤256*((j:ℝ)+1)^3 := by
    have t := mul_le_mul_of_nonneg_right (show (j:ℝ)≤(j:ℝ)+1 by linarith)
      (sq_nonneg ((j:ℝ)+1))
    nlinarith only [t]
  have z : (128:ℝ)*(j:ℝ)*(partialWidth j:ℝ)≤horizonScale j := by linarith only [l,q',q]
  exact_mod_cast z

/-- Exact integer packing. At least N/(128·B·r) actual disjoint guards
per batch survive after halving the dense all-one tile quorum. -/
theorem dense_batches {N S B r : ℕ} (S0 : 0<S) (B0 : 0<B) (r0 : 0<r)
    (Bfit : B≤S) (N64 : 64*S≤N) (Nr : 128*r*B≤N) :
    let n := ((N/S-1)/4)/2
    let cap := n*(S/B)
    let m := cap/r
    r*m≤cap ∧ N≤128*B*r*m := by
  dsimp only
  let n := ((N/S-1)/4)/2
  let cap := n*(S/B)
  let m := cap/r
  have divBound (x y : ℕ) (yp : 0<y) : x<(x/y+1)*y := by
    have t := Nat.mod_lt x yp
    have e := Nat.mod_add_div x y
    calc
      x=x%y+y*(x/y) := e.symm
      _<(x/y+1)*y := by rw [Nat.add_mul,one_mul,mul_comm (x/y) y]; omega
  -- Keep all nonlinear comparisons as explicit monotone products.
  have npos : 0<n := by
    have q := (Nat.le_div_iff_mul_le S0).mpr N64
    dsimp [n]
    omega
  have nle : N/S+1≤32*n := by dsimp [n] at *; omega
  have Nn : N≤32*n*S := (divBound N S S0).le.trans (Nat.mul_le_mul_right S nle)
  have qpos : 0<S/B := Nat.div_pos Bfit B0
  have qle : S/B+1≤2*(S/B) := by omega
  have SB : S≤2*(S/B)*B := (divBound S B B0).le.trans (Nat.mul_le_mul_right B qle)
  have Nc : N≤64*cap*B := Nn.trans (calc
    _≤(32*n)*(2*(S/B)*B) := Nat.mul_le_mul_left _ SB
    _=_ := by dsimp [cap];ring)
  have rfit : r≤cap := by
    apply Nat.le_of_mul_le_mul_right _ B0
    have t : 64*(r*B)≤64*(cap*B) := by
      calc _≤128*r*B := by
              rw [mul_assoc]
              exact Nat.mul_le_mul_right _ (by decide)
           _≤N := Nr
           _≤_ := by simpa only [mul_assoc] using Nc
    exact Nat.le_of_mul_le_mul_left t (by decide)
  have mp : 0<m := Nat.div_pos rfit r0
  have mle : cap/r+1≤2*m := by dsimp [m] at *;omega
  have cm : cap≤2*m*r := (divBound cap r r0).le.trans (Nat.mul_le_mul_right r mle)
  refine ⟨by change r*(cap/r)≤cap; rw [mul_comm]; exact Nat.div_mul_le_self cap r,?_⟩
  change N≤128*B*r*m
  calc
    _≤64*cap*B := Nc
    _≤64*(2*m*r)*B := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ cm)
    _=_ := by ring

end C186DenseCost
