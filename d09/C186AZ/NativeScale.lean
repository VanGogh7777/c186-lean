module
public import C186AZ.PowerLoss
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section


/-! Literal §06A scales: dyadic logarithmic S, the stated b schedule,
and the actual dyadic flag marginal p=δ/S³. No subpower premise is
inserted into the final quantitative all-one bound. -/
namespace C186AZ
open Filter Asymptotics C186AR C186AS C186AX C186AY
open scoped Classical Topology ENNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 7200000

def horizonScale (j : ℕ) : ℕ := 2^j

def partialWidth (j : ℕ) : ℕ :=
  2^⌈Real.logb 2 ((j:ℝ)*Real.log ((j:ℝ)+1))⌉₊

def packetBudget (b₀ : ℝ) (R j : ℕ) : ℝ :=
  b₀/(((j:ℝ)+1)^2*((R:ℝ)+1)^4)

theorem partial_width_pos (j : ℕ) : 0<partialWidth j := by
  unfold partialWidth
  positivity

theorem packet_budget_pos {b₀ : ℝ} (b0 : 0<b₀) (R j : ℕ) :
    0<packetBudget b₀ R j := by unfold packetBudget;positivity

theorem packet_budget_lt_one {b₀ : ℝ} (b0 : 0<b₀) (b1 : b₀<1) (R j : ℕ) :
    packetBudget b₀ R j<1 := by
  have f : (1:ℝ)≤((j:ℝ)+1)^2 := one_le_pow₀ (by linarith [Nat.cast_nonneg (α:=ℝ) j])
  have g : (1:ℝ)≤((R:ℝ)+1)^4 := one_le_pow₀ (by linarith [Nat.cast_nonneg (α:=ℝ) R])
  unfold packetBudget
  exact (div_le_self b0.le (by simpa only [one_mul] using mul_le_mul f g zero_le_one (zero_le_one.trans f))).trans_lt b1

theorem literal_width_poly {j : ℕ} (j2 : 2≤j) :
    (partialWidth j:ℝ)≤2*((j:ℝ)+1)^2 := by
  let t := (j:ℝ)+1
  let v := (j:ℝ)*Real.log t
  have jle : (2:ℝ)≤j := by exact_mod_cast j2
  have jt : (3:ℝ)≤t := by dsimp [t];linarith
  have tp : 0<t := by linarith
  have l0 : (1/2:ℝ)≤Real.log t := by
    have H := Real.one_sub_inv_le_log_of_pos tp
    have tInv : t⁻¹≤1/2 := by
      rw [inv_le_iff_one_le_mul₀ tp]
      linarith
    linarith
  have v1 : 1≤v := by
    have B := mul_le_mul jle l0 (by norm_num) (Nat.cast_nonneg j)
    dsimp [v]
    linarith
  have vp : 0<v := zero_lt_one.trans_le v1
  have l1 : 0≤Real.logb 2 v := Real.logb_nonneg (by norm_num) v1
  have logbound : Real.log t≤t := Real.log_le_self tp.le
  have vup : v≤t^2 := by
    calc
      _≤(j:ℝ)*t := mul_le_mul_of_nonneg_left logbound (Nat.cast_nonneg _)
      _≤t*t := mul_le_mul_of_nonneg_right (by dsimp [t];linarith) tp.le
      _=_ := by ring
  change (((2:ℕ)^⌈Real.logb 2 v⌉₊:ℕ):ℝ)≤2*t^2
  rw [Nat.cast_pow,Nat.cast_ofNat,←Real.rpow_natCast]
  calc
    _≤(2:ℝ)^(Real.logb 2 v+1) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.ceil_lt_add_one l1).le
    _=2*v := by
      rw [Real.rpow_add (by norm_num),Real.rpow_logb (by norm_num) (by norm_num) vp,Real.rpow_one,mul_comm]
    _≤_ := mul_le_mul_of_nonneg_left vup (by norm_num)

private theorem horizon_log (j : ℕ) :
    Real.log (horizonScale j:ℝ)=(j:ℝ)*Real.log 2 := by
  unfold horizonScale
  rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]

private theorem horizon_one (j : ℕ) : (1:ℝ)≤horizonScale j := by
  unfold horizonScale
  rw [Nat.cast_pow,Nat.cast_ofNat]
  exact one_le_pow₀ (by norm_num)

private theorem poly_subpower (C A : ℝ) (C0 : 0≤C) {ε : ℝ} (ε0 : 0<ε) :
    ∀ᶠ j : ℕ in atTop, C*((j:ℝ)+1)^A≤(horizonScale j:ℝ)^ε := by
  let g := ε*Real.log 2/2
  have gp : 0<g := div_pos (mul_pos ε0 (Real.log_pos (by norm_num))) (by norm_num)
  have t : Tendsto (fun j : ℕ => (j:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have O := ((isLittleO_rpow_exp_pos_mul_atTop A gp).const_mul_left C).comp_tendsto t
  have E := Asymptotics.isLittleO_iff.mp O (by norm_num : (0:ℝ)<1)
  filter_upwards [E,eventually_ge_atTop (1:ℕ)] with j hj j1
  let x : ℝ := j
  have p : 0≤x+1 := by dsimp [x]; positivity
  have b : (1:ℝ)≤x := by change (1:ℝ)≤(j:ℝ);exact_mod_cast j1
  change ‖C*(x+1)^A‖≤(1:ℝ)*‖Real.exp (g*(x+1))‖ at hj
  rw [one_mul,Real.norm_of_nonneg (mul_nonneg C0 (Real.rpow_nonneg p _)),
    Real.norm_of_nonneg (Real.exp_nonneg _)] at hj
  have h : 0<(horizonScale j:ℝ) := zero_lt_one.trans_le (horizon_one j)
  apply hj.trans
  rw [Real.rpow_def_of_pos h,horizon_log]
  apply Real.exp_le_exp.mpr
  change ε*Real.log 2/2*(x+1)≤x*Real.log 2*ε
  have P := mul_le_mul_of_nonneg_left (show (x+1)/2≤x by linarith) (mul_nonneg ε0.le
    (Real.log_nonneg (by norm_num : (1:ℝ)≤2)))
  nlinarith only [P]

theorem native_eventual_width_fits : ∀ᶠ j : ℕ in atTop, partialWidth j≤horizonScale j := by
  filter_upwards [poly_subpower 2 2 (by norm_num) (ε:=1) (by norm_num),
    eventually_ge_atTop (2:ℕ)] with j h j2
  rw [Real.rpow_one] at h
  rw [show (2:ℝ)=(2:ℕ) by norm_num,Real.rpow_natCast] at h
  exact_mod_cast (literal_width_poly j2).trans h

private theorem inverse_flag_bound {b η : ℝ} (b0 : 0<b) {S s : ℕ} (S0 : 0<S)
    (δ : UnitRate) (hp : flagP s=(δ:ℝ)/(S:ℝ)^3)
    (dyad : b*(1+(S:ℝ))^(-η)/2≤(δ:ℝ)) :
    (2:ℝ)^s≤2*(1+(S:ℝ))^η*(S:ℝ)^3/b := by
  have sp : (0:ℝ)<S := by exact_mod_cast S0
  have wp : 0<1+(S:ℝ) := by positivity
  have W : 0<(1+(S:ℝ))^η := Real.rpow_pos_of_pos wp _
  unfold flagP at hp
  have E := (div_eq_div_iff (by positivity : (2:ℝ)^s≠0)
    (pow_ne_zero 3 sp.ne')).mp hp
  rw [one_mul] at E
  rw [Real.rpow_neg wp.le] at dyad
  have X := mul_le_mul_of_nonneg_right dyad (show (0:ℝ)≤(2:ℝ)^s by positivity)
  rw [←E] at X
  apply (le_div_iff₀ b0).mpr
  have D : b*((2:ℝ)^s)/((1+(S:ℝ))^η*2)≤(S:ℝ)^3 := by
    convert X using 1; field_simp
  have D := (div_le_iff₀ (mul_pos W (by norm_num : (0:ℝ)<2))).mp D
  nlinarith only [D]

private theorem budgets_polynomial {b₀ η : ℝ} (b0 : 0<b₀) (η0 : 0≤η)
    {R j s : ℕ} (j2 : 2≤j) (δ : UnitRate)
    (hp : flagP s=(δ:ℝ)/(partialWidth j:ℝ)^3)
    (dyad : packetBudget b₀ R j*(1+(partialWidth j:ℝ))^(-η)/2≤(δ:ℝ)) :
    (2:ℝ)^s ≤ (16*3^η*((R:ℝ)+1)^4/b₀)*((j:ℝ)+1)^(2*η+8) := by
  let t := (j:ℝ)+1
  let S := partialWidth j
  let b := packetBudget b₀ R j
  let D := ((R:ℝ)+1)^4
  have t1 : 1≤t := by dsimp [t];linarith [Nat.cast_nonneg (α:=ℝ) j]
  have tp : 0<t := zero_lt_one.trans_le t1
  have Dp : 0<D := by dsimp [D]; positivity
  have bp : 0<b := packet_budget_pos b0 _ _
  have s2 : (S:ℝ)≤2*t^2 := literal_width_poly j2
  have sc : (1:ℝ)+(S:ℝ)≤3*t^2 := by
    linarith [(one_le_pow₀ t1 : 1≤t^2)]
  have v := inverse_flag_bound bp (partial_width_pos j) δ hp dyad
  change (2:ℝ)^s≤(16*3^η*D/b₀)*t^(2*η+8)
  refine v.trans ?_
  have W := Real.rpow_le_rpow (by positivity : (0:ℝ)≤1+(S:ℝ)) sc η0
  have V := pow_le_pow_left₀ (Nat.cast_nonneg S) s2 3
  apply (div_le_iff₀ bp).mpr
  calc
    _≤2*(3*t^2)^η*(2*t^2)^3 :=
      mul_le_mul (mul_le_mul_of_nonneg_left W (by norm_num)) V (by positivity) (by positivity)
    _=(16*3^η*D/b₀)*t^(2*η+8)*b := by
      rw [Real.mul_rpow (by norm_num : (0:ℝ)≤3) (by positivity)]
      rw [show t^2=t^(2:ℝ) by norm_num,←Real.rpow_mul tp.le,Real.rpow_add tp,
        show t^(8:ℝ)=t^8 by norm_num, show t^(2:ℝ)=t^2 by norm_num]
      change _=_*(b₀/(t^2*D))
      field_simp
      norm_num

/-- The literal erasure band is inhabited by the dyadic members used
by the actual finite-field construction, at every native width. -/
theorem native_erasure_exists {b₀ η : ℝ} (b0 : 0<b₀) (b1 : b₀<1) (η0 : 0≤η) (R j : ℕ) :
    ∃ (s : ℕ) (_s0 : 0<s) (δ : UnitRate),
      flagP s=(δ:ℝ)/(partialWidth j:ℝ)^3 ∧
      packetBudget b₀ R j*(1+(partialWidth j:ℝ))^(-η)/2≤(δ:ℝ) ∧
      (δ:ℝ)≤packetBudget b₀ R j*(1+(partialWidth j:ℝ))^(-η) := by
  let v := packetBudget b₀ R j*(1+(partialWidth j:ℝ))^(-η)
  have v0 : 0<v := mul_pos (packet_budget_pos b0 _ _) (Real.rpow_pos_of_pos (by positivity) _)
  have v1 : v<1 := by
    have W1 : (1:ℝ)≤1+(partialWidth j:ℝ) := by linarith [Nat.cast_nonneg (α:=ℝ) (partialWidth j)]
    have w := Real.rpow_le_one_of_one_le_of_nonpos W1 (neg_nonpos.mpr η0)
    have e := mul_le_mul_of_nonneg_left w (packet_budget_pos b0 R j).le
    rw [mul_one] at e
    exact e.trans_lt (packet_budget_lt_one b0 b1 R j)
  let x := v⁻¹
  have x1 : 1<x := (one_lt_inv₀ v0).mpr v1
  have x0 : 0<x := zero_lt_one.trans x1
  let d := ⌈Real.logb 2 x⌉₊
  have lg : 0<Real.logb 2 x := Real.logb_pos (by norm_num) x1
  have d0 : 0<d := Nat.ceil_pos.mpr lg
  have I : (2:ℝ)^(Real.logb 2 x)=x := Real.rpow_logb (by norm_num) (by norm_num) x0
  have L : x≤(2:ℝ)^d := by
    rw [←I,←Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
  have U : (2:ℝ)^d≤2*x := by
    rw [←Real.rpow_natCast]
    apply (Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.ceil_lt_add_one lg.le).le).trans
    rw [Real.rpow_add (by norm_num),I,Real.rpow_one,mul_comm]
  let δ : UnitRate := ⟨((2:ℝ)^d)⁻¹,by
    exact ⟨inv_nonneg.mpr (by positivity),inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))⟩⟩
  let q := ⌈Real.logb 2 ((j:ℝ)*Real.log ((j:ℝ)+1))⌉₊
  refine ⟨d+3*q,by omega,δ,?_,?_,?_⟩
  · change 1/(2:ℝ)^(d+3*q)=((2:ℝ)^d)⁻¹/(((2:ℕ)^q:ℕ):ℝ)^3
    rw [Nat.cast_pow,Nat.cast_ofNat,pow_add,Nat.mul_comm 3 q,pow_mul,one_div,div_eq_mul_inv,mul_inv]
  · have B := inv_anti₀ (show (0:ℝ)<(2:ℝ)^d by positivity) U
    change v/2≤((2:ℝ)^d)⁻¹
    rw [mul_inv,show x⁻¹=v from inv_inv _] at B
    simpa [div_eq_mul_inv,mul_comm] using B
  · have V := inv_anti₀ x0 L
    change ((2:ℝ)^d)⁻¹≤v
    simpa [x] using V

private theorem length_coeff {R j : ℕ} (fit : partialWidth j≤horizonScale j)
    (j2 : 2≤j) (i : Fin (R+1)) :
    1+(cellBudget (actualThreshold (partial_width_pos j) fit R i) (horizonScale j):ℝ)≤
      ((8*Real.log 2+2)*((j:ℝ)+1)^(3:ℝ)) *
        (horizonScale j:ℝ)^((i.val:ℝ)/(R:ℝ)) := by
  let H := horizonScale j
  let S := partialWidth j
  let t := (j:ℝ)+1
  let a := (i.val:ℝ)/(R:ℝ)
  have t1 : 1≤t := by dsimp [t];linarith [Nat.cast_nonneg (α:=ℝ) j]
  have lg : 0≤Real.log (H:ℝ) := Real.log_nonneg (horizon_one j)
  have q : (1:ℝ)≤(H:ℝ)^a := Real.one_le_rpow (horizon_one j) (by dsimp [a];positivity)
  have rate : markerLength H S R i≤(S:ℝ)*(H:ℝ)^a := by
    unfold markerLength
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg S)
    have hS : (1:ℝ)≤S := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (partial_width_pos j).ne'
    exact Real.rpow_le_rpow (by positivity) (div_le_self (Nat.cast_nonneg H) hS)
      (by positivity)
  have cb := native_cell_budget_size (partial_width_pos j) fit i
  have w : (S:ℝ)≤2*t^2 := literal_width_poly j2
  have m : (j:ℝ)*(S:ℝ)≤2*t^3 := by
    calc
      _≤t*(2*t^2) :=
        mul_le_mul (by dsimp [t];linarith) w (Nat.cast_nonneg S) (by positivity)
      _=_ := by ring
  have lg2 := Real.log_pos (show (1:ℝ)<2 by norm_num)
  have coeff : 4*Real.log (H:ℝ)*(S:ℝ)+2≤(8*Real.log 2+2)*t^3 := by
    rw [show Real.log (H:ℝ)=(j:ℝ)*Real.log 2 from horizon_log j]
    have E := mul_le_mul_of_nonneg_left m (show 0≤4*Real.log 2 by positivity)
    have F := (one_le_pow₀ t1 : 1≤t^3)
    nlinarith only [E,F]
  calc
    _≤4*Real.log (H:ℝ)*markerLength H S R i+2 := by linarith
    _≤4*Real.log (H:ℝ)*((S:ℝ)*(H:ℝ)^a)+2 :=
      add_le_add_left (mul_le_mul_of_nonneg_left rate (by positivity)) _
    _≤(4*Real.log (H:ℝ)*(S:ℝ)+2)*(H:ℝ)^a := by nlinarith only [q]
    _≤_ := by
      rw [show (3:ℝ)=(3:ℕ) by norm_num,Real.rpow_natCast]
      exact mul_le_mul_of_nonneg_right coeff (by positivity)

private theorem arity_coeff {R j : ℕ} (fit : partialWidth j≤horizonScale j)
    (i : Fin R) :
    (nextBudget (actualThreshold (partial_width_pos j) fit R) (horizonScale j) i:ℝ)+1≤
      ((10+1/Real.log 2)*((j:ℝ)+1)^(1:ℝ)) *
        (horizonScale j:ℝ)^((1:ℝ)/(R:ℝ)) := by
  let H := horizonScale j
  let S := partialWidth j
  let q : ℝ := 1/(R:ℝ)
  let Z := (H:ℝ)^q
  have lg := Real.log_pos (show (1:ℝ)<2 by norm_num)
  have z1 : 1≤Z := Real.one_le_rpow (horizon_one j) (by dsimp [q];positivity)
  have sz : ((H:ℝ)/(S:ℝ))^q≤Z := by
    have hS : (1:ℝ)≤S := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (partial_width_pos j).ne'
    exact Real.rpow_le_rpow (by positivity) (div_le_self (Nat.cast_nonneg H) hS)
      (by dsimp [q];positivity)
  have bb := native_offspring_budget_size (partial_width_pos j) fit i
  have Hlog : Real.log (H:ℝ)=(j:ℝ)*Real.log 2 := horizon_log j
  have hHlog : 0≤Real.log (H:ℝ) := Real.log_nonneg (horizon_one j)
  have X : (4*Real.log (H:ℝ)*((H:ℝ)/(S:ℝ))^q+4*Real.log (H:ℝ)+1)/Real.log 2+2 ≤
      (8*(j:ℝ)+2+1/Real.log 2)*Z := by
    have M := mul_le_mul_of_nonneg_left sz (show 0≤4*Real.log (H:ℝ) by positivity)
    have U := mul_le_mul_of_nonneg_left z1 (show 0≤4*Real.log (H:ℝ) by positivity)
    have E : 4*Real.log (H:ℝ)*((H:ℝ)/(S:ℝ))^q+4*Real.log (H:ℝ)+1 ≤
        (8*Real.log (H:ℝ)+1)*Z := by nlinarith only [M,U,z1]
    have F := div_le_div_of_nonneg_right E lg.le
    have D : (8*Real.log (H:ℝ)+1)*Z/Real.log 2=(8*(j:ℝ)+1/Real.log 2)*Z := by
      rw [Hlog]
      field_simp [lg.ne']
    rw [D] at F
    nlinarith only [F,z1]
  calc
    _≤(8*(j:ℝ)+2+1/Real.log 2)*Z := by
      have G : (nextBudget (actualThreshold (partial_width_pos j) fit R) H i:ℝ)+1≤
          (4*Real.log (H:ℝ)*((H:ℝ)/(S:ℝ))^q+4*Real.log (H:ℝ)+1)/Real.log 2+2 := by
        have h := bb.le
        dsimp [H,S,q] at *
        linarith
      exact G.trans X
    _≤_ := by
      rw [Real.rpow_one]
      apply mul_le_mul_of_nonneg_right _ (by positivity : 0≤Z)
      have j0 : (0:ℝ)≤j := Nat.cast_nonneg _
      have ip := one_div_nonneg.mpr lg.le
      nlinarith

/-- The actual dyadic width, layer budget, geometric rates and marginal
p meet every fixed positive power tolerance. The only marginal premise
is the literal native dyadic δ band plus p=δ/S³, not subpower growth. -/
theorem original_power_inputs {b₀ η ε : ℝ} (b0 : 0<b₀) (η0 : 0≤η) (ε0 : 0<ε)
    (R : ℕ) :
    ∀ᶠ j : ℕ in atTop, ∀ (fit : partialWidth j≤horizonScale j) (s : ℕ) (δ : UnitRate),
      flagP s=(δ:ℝ)/(partialWidth j:ℝ)^3 →
      packetBudget b₀ R j*(1+(partialWidth j:ℝ))^(-η)/2≤(δ:ℝ) →
      let H := horizonScale j
      let rates := actualThreshold (partial_width_pos j) fit R
      2≤(H:ℝ)^ε ∧ (H:ℝ)^(-ε)≤packetBudget b₀ R j ∧ (2:ℝ)^s≤(H:ℝ)^ε ∧
        (∀ i, i≤R → 1+(physicalLengthBudget rates H i:ℝ)≤(H:ℝ)^((i:ℝ)/(R:ℝ)+ε)) ∧
        (∀ i, i<R → (physicalArityBudget rates H i:ℝ)+1≤(H:ℝ)^((1:ℝ)/(R:ℝ)+ε)) := by
  have lg := Real.log_pos (show (1:ℝ)<2 by norm_num)
  filter_upwards [eventually_ge_atTop (2:ℕ),
    poly_subpower 2 0 (by norm_num) ε0,
    poly_subpower (((R:ℝ)+1)^4/b₀) 2 (by positivity) ε0,
    poly_subpower (16*3^η*((R:ℝ)+1)^4/b₀) (2*η+8) (by positivity) ε0,
    poly_subpower (8*Real.log 2+2) 3 (by positivity) ε0,
    poly_subpower (10+1/Real.log 2) 1 (by positivity) ε0]
      with j j2 htwo hbudget hinv hlen hary
  intro fit s δ hp band
  dsimp only
  have Hpos : (0:ℝ)<horizonScale j := zero_lt_one.trans_le (horizon_one j)
  rw [Real.rpow_zero,mul_one] at htwo
  refine ⟨htwo,?_,(budgets_polynomial b0 η0 j2 δ hp band).trans hinv,?_,?_⟩
  · have P := packet_budget_pos b0 R j
    have D : (packetBudget b₀ R j)⁻¹≤(horizonScale j:ℝ)^ε := by
      rw [Real.rpow_two] at hbudget
      unfold packetBudget
      rw [inv_div]
      convert hbudget using 1
      ring
    rw [Real.rpow_neg Hpos.le]
    have inv := inv_anti₀ (by positivity : 0<(packetBudget b₀ R j)⁻¹) D
    simpa using inv
  · intro i hi
    rw [physicalLengthBudget,dite_eq_left hi,Real.rpow_add Hpos]
    have E := length_coeff fit j2 (⟨i,by omega⟩ : Fin (R+1))
    exact E.trans (by rw [mul_comm _ ((horizonScale j:ℝ)^ε)];exact
      mul_le_mul_of_nonneg_right hlen (by positivity))
  · intro i hi
    rw [physicalArityBudget,dite_eq_left hi,Real.rpow_add Hpos]
    have E := arity_coeff fit (⟨i,hi⟩ : Fin R)
    exact E.trans (by rw [mul_comm _ ((horizonScale j:ℝ)^ε)];exact
      mul_le_mul_of_nonneg_right hary (by positivity))

/-- For every fixed positive depth and exponent tolerance, the actual
B331-qualified geometry gives the original all-one register probability
H^(-η-2/R-tolerance) for all sufficiently large dyadic scales. This
holds uniformly over the admissible dyadic original erasure parameters,
conditional on the fixed true root geometry. It does not integrate a
random selected prefix list or make any mixing assertion. -/
theorem native_activation_exponent_eventually {b₀ η ζ : ℝ}
    (b0 : 0<b₀) (b1 : b₀<1) (η1 : 1≤η) (ζ0 : 0<ζ) {R : ℕ} (R0 : 0<R) :
    ∀ᶠ j : ℕ in atTop, partialWidth j≤horizonScale j ∧
      ∀ (fit : partialWidth j≤horizonScale j) (s : ℕ) (s0 : 0<s) (δ : UnitRate)
        (hp : flagP s=(δ:ℝ)/(partialWidth j:ℝ)^3),
      packetBudget b₀ R j*(1+(partialWidth j:ℝ))^(-η)/2≤(δ:ℝ) →
      let H := horizonScale j
      let C := originalConfig H (partialWidth j) R s (partial_width_pos j) fit s0 δ hp
        (packetBudget b₀ R j) η (packet_budget_pos b0 R j) (packet_budget_lt_one b0 b1 R j) (by linarith)
      ∀ (a : ℤ) (u : Geometry), u∈topCover C H a → u∉descendantBad C.rates H a →
        ∃ l r : ℤ, (∀ x∈Set.Ico a (a+(H:ℤ)),rootAt C u x=some (l,r)) ∧
          let c := shapeOf C.rates u l r
          ENNReal.ofReal ((H:ℝ)^(-(η+2/(R:ℝ)+ζ))) ≤
            (tapedRoots C) {t | t l c=(shapeActive C c).oneWord} := by
  let A : ℝ := (R:ℝ)*(η+4)+1
  have η0 : 0≤η := by linarith
  have A0 : 0<A := by dsimp [A];positivity
  let ε := ζ/A
  have ε0 : 0<ε := div_pos ζ0 A0
  have e : A*ε=ζ := by dsimp [ε];field_simp
  filter_upwards [native_eventual_width_fits,original_power_inputs b0 (by linarith : 0≤η) ε0 R] with j fit inputs
  refine ⟨fit,?_⟩
  intro same s s0 δ hp band
  dsimp only
  intro a u top good
  have Hpos : 0<horizonScale j := by unfold horizonScale;positivity
  obtain ⟨l,r,root,_,atom⟩ := native_top_all_one_floor _ top good Hpos
  obtain ⟨two,bsmall,sized,len,ary⟩ := inputs same s δ hp band
  have f := protected_atom_power (horizon_one j) η1 ε0.le R0 _ _ two bsmall sized len ary
  change (horizonScale j:ℝ)^(-(η+2/(R:ℝ)+A*ε))≤_ at f
  rw [e] at f
  exact ⟨l,r,root,(ENNReal.ofReal_le_ofReal f).trans atom⟩

end
end C186AZ
