module
public import C186AZ.Certificate

@[expose] public section


/-! Bookkeeping for the genuine min-and-field certificate. The exponent
is the original one, with explicit accumulated epsilon slack: each level
spends a cap charge, one child-count exponent and one dyadic-field
exponent, not a product penalty per child. -/
namespace C186AZ
open C186AN C186AS
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

def protectedExponent (η : ℝ) (R : ℕ) : ℕ→ℝ
  | 0 => 0
  | k+1 => η*((k+1:ℕ):ℝ)/(R:ℝ)+2/(R:ℝ)

private theorem previous_le_cap (η : ℝ) (η1 : 1≤η) {R : ℕ} (R0 : 0<R) (k : ℕ) :
    protectedExponent η R k ≤ η*((k+1:ℕ):ℝ)/(R:ℝ)+1/(R:ℝ) := by
  have rp : (0:ℝ)<R := by exact_mod_cast R0
  cases k with
  | zero =>
    simp only [protectedExponent]
    exact add_nonneg (div_nonneg (mul_nonneg (zero_le_one.trans η1) (Nat.cast_nonneg _)) rp.le)
      (div_nonneg zero_le_one rp.le)
  | succ k =>
    simp only [protectedExponent]
    rw [←add_div,←add_div]
    apply div_le_div_of_nonneg_right _ rp.le
    simp only [Nat.cast_succ]
    nlinarith only [η1]

/-- The zero starting exponent and native max recurrence really solve
to η+2/R at the top, for the original η≥1. -/
theorem protected_exponent_step (η : ℝ) (η1 : 1≤η) {R : ℕ} (R0 : 0<R) (k : ℕ) :
    protectedExponent η R (k+1)=
      max (protectedExponent η R k) (η*((k+1:ℕ):ℝ)/(R:ℝ)+1/(R:ℝ))+1/(R:ℝ) := by
  rw [max_eq_right (previous_le_cap η η1 R0 k),protectedExponent]
  ring

theorem protected_exponent_top (η : ℝ) {R : ℕ} (R0 : 0<R) :
    protectedExponent η R R=η+2/(R:ℝ) := by
  cases R with
  | zero => omega
  | succ k =>
    simp only [protectedExponent]
    have H : (0:ℝ)<(k+1:ℕ) := by exact_mod_cast R0
    rw [mul_div_cancel_right₀ _ H.ne']

private theorem cap_power {x b η ε q t : ℝ} (x1 : 1≤x) (η0 : 0≤η)
    (bl : x^(-ε)≤b) {L B : ℕ}
    (len : 1+(L:ℝ)≤x^(t+ε)) (ary : (B:ℝ)+1≤x^(q+ε)) :
    x^(-(η*t+q+(η+2)*ε))≤capFloor b η L B := by
  have xp : 0<x := zero_lt_one.trans_le x1
  have bd : (x^(t+ε))^(-η)≤(1+(L:ℝ))^(-η) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) len (neg_nonpos.mpr η0)
  have m : x^(-ε)*(x^(t+ε))^(-η)≤b*(1+(L:ℝ))^(-η) :=
    mul_le_mul bl bd (Real.rpow_nonneg (Real.rpow_nonneg xp.le _) _) (by
      exact (Real.rpow_nonneg xp.le _).trans bl)
  have A : x^(-ε)*(x^(t+ε))^(-η) / x^(q+ε)≤capFloor b η L B := by
    unfold capFloor
    exact (div_le_div_of_nonneg_left (by positivity) (by positivity) ary).trans
      (div_le_div_of_nonneg_right m (by positivity))
  refine le_trans (le_of_eq ?_) A
  rw [←Real.rpow_mul xp.le,←Real.rpow_add xp,←Real.rpow_sub xp]
  congr 1
  ring

private theorem field_power {x ε q : ℝ} (x1 : 1≤x) (q0 : 0≤q)
    (two : 2≤x^ε) {s B : ℕ} (sized : (2:ℝ)^s≤x^ε) (ary : (B:ℝ)+1≤x^(q+ε)) :
    fieldCeil s B≤x^(q+2*ε) := by
  have xp : 0<x := zero_lt_one.trans_le x1
  have e : x^ε≤x^(q+ε) := Real.rpow_le_rpow_of_exponent_le x1 (by linarith)
  unfold fieldCeil
  rw [Nat.cast_max,Nat.cast_pow,Nat.cast_ofNat]
  have up : max ((2:ℝ)^s) (B:ℝ)≤x^(q+ε) :=
    max_le (sized.trans e) ((le_add_of_nonneg_right zero_le_one).trans ary)
  calc
    _≤x^ε*x^(q+ε) := mul_le_mul two up
      (le_trans (Nat.cast_nonneg B) (le_max_right _ _)) (Real.rpow_nonneg xp.le _)
    _=_ := by rw [←Real.rpow_add xp];congr 1;ring

/-- Finite epsilon bookkeeping, valid at each depth of the actual
certificate floor once its numerical cap inputs obey the indicated
bounds. At depth k the extra exponent is at most k(η+4)ε. -/
theorem protected_floor_power {x b η ε : ℝ} (x1 : 1≤x) (η1 : 1≤η) (ε0 : 0≤ε)
    {R s : ℕ} (R0 : 0<R) (L B : ℕ→ℕ)
    (two : 2≤x^ε) (bsmall : x^(-ε)≤b) (sized : (2:ℝ)^s≤x^ε)
    (len : ∀ i, i≤R → 1+(L i:ℝ)≤x^((i:ℝ)/(R:ℝ)+ε))
    (ary : ∀ i, i<R → (B i:ℝ)+1≤x^((1:ℝ)/(R:ℝ)+ε))
    (k : ℕ) (kr : k≤R) :
    x^(-(protectedExponent η R k+(k:ℝ)*(η+4)*ε))≤protectedFloor b η s L B k := by
  let q : ℝ := 1/(R:ℝ)
  have q0 : 0≤q := by positivity
  have xp : 0<x := zero_lt_one.trans_le x1
  have η0 : 0≤η := zero_le_one.trans η1
  induction k with
  | zero => simp [protectedExponent,protectedFloor]
  | succ k ih =>
    have r : k<R := kr
    have c := cap_power x1 η0 bsmall (len (k+1) kr) (ary k r)
    have f := field_power x1 q0 two sized (ary k r)
    let t := ((k+1:ℕ):ℝ)/(R:ℝ)
    let e := η*t+q+(η+2)*ε+(k:ℝ)*(η+4)*ε
    have cc : x^(-e)≤capFloor b η (L (k+1)) (B k) := by
      refine (Real.rpow_le_rpow_of_exponent_le x1 ?_).trans c
      change -e≤-(η*t+q+(η+2)*ε)
      have z : 0≤(k:ℝ)*(η+4)*ε := by positivity
      dsimp [e];linarith
    have prev : x^(-e)≤protectedFloor b η s L B k := by
      refine (Real.rpow_le_rpow_of_exponent_le x1 ?_).trans (ih (Nat.le_of_lt r))
      have P : protectedExponent η R k≤η*t+q := by
        have Z := previous_le_cap η η1 R0 k
        dsimp [t,q]
        convert Z using 1; ring
      have z : 0≤(η+2)*ε := by positivity
      dsimp [e]
      linarith
    have pos : 0<fieldCeil s (B k) := field_ceil_pos _ _
    have m : x^(-e)/x^(q+2*ε)≤protectedFloor b η s L B (k+1) := by
      unfold protectedFloor
      exact (div_le_div_of_nonneg_left (Real.rpow_nonneg xp.le _) pos f).trans
        (div_le_div_of_nonneg_right (le_min prev cc) pos.le)
    refine le_trans (le_of_eq ?_) m
    rw [←Real.rpow_sub xp,protectedExponent]
    congr 1
    dsimp [e,t,q]
    push_cast
    ring

/-- The original all-one factor p costs one additional epsilon when
the true dyadic p inverse is subpower. -/
theorem protected_atom_power {x b η ε : ℝ} (x1 : 1≤x) (η1 : 1≤η) (ε0 : 0≤ε)
    {R s : ℕ} (R0 : 0<R) (L B : ℕ→ℕ)
    (two : 2≤x^ε) (bsmall : x^(-ε)≤b) (sized : (2:ℝ)^s≤x^ε)
    (len : ∀ i, i≤R → 1+(L i:ℝ)≤x^((i:ℝ)/(R:ℝ)+ε))
    (ary : ∀ i, i<R → (B i:ℝ)+1≤x^((1:ℝ)/(R:ℝ)+ε)) :
    x^(-(η+2/(R:ℝ)+((R:ℝ)*(η+4)+1)*ε))≤
      protectedFloor b η s L B R*flagP s := by
  have xp : 0<x := zero_lt_one.trans_le x1
  have S := protected_floor_power x1 η1 ε0 R0 L B two bsmall sized len ary R le_rfl
  rw [protected_exponent_top η R0] at S
  have p : x^(-ε)≤flagP s := by
    rw [Real.rpow_neg xp.le,flagP,one_div]
    exact inv_anti₀ (by positivity) sized
  refine le_trans (le_of_eq ?_) (mul_le_mul S p (Real.rpow_nonneg xp.le _) (protected_floor_pos ((Real.rpow_pos_of_pos xp _).trans_le bsmall) η s L B R).le)
  rw [←Real.rpow_add xp]
  congr 1
  ring

end
end C186AZ
