module
public import C186AP.Stopping

@[expose] public section

/-! Native first exit, with the bounded last-step overshoot retained in the
likelihood. Positive gain is a physical fall in the original sign convention. -/
namespace C186AP
open Classical Finset C186B C186F C186L
noncomputable section
variable {A : Type*}

def exit (u : A→ℝ) (s H : ℝ) (w : List A) : Prop :=
  s≤total u w ∨ total u w≤ -H
def bottom (u : A→ℝ) (H : ℝ) (w : List A) : Prop := total u w≤ -H

theorem stopped_overshoot (u : A→ℝ) (s H U : ℝ) (s0 : 0≤s) (U0 : 0≤U)
    (ub : ∀x,u x≤U) (w : List A) :
    total u (stopped (exit u s H) w)≤s+U := by
  let v := stopped (exit u s H) w
  obtain h|⟨p,x,h⟩ := List.eq_nil_or_concat' v
  · change total u v≤s+U
    rw [h]; simp only [total,List.map_nil,List.sum_nil]; linarith
  · have e := stopAt_earlier (exit u s H) [] w p.length (by simp)
        (by change p.length<v.length; rw [h]; simp)
    have small : total u p<s := by
      change ¬exit u s H (v.take p.length) at e
      rw [h,List.take_left] at e
      exact lt_of_not_ge (fun hs=>e (Or.inl hs))
    change total u v≤s+U
    rw [h,total_append]
    have one : total u [x]=u x := by simp [total]
    rw [one]
    linarith only [small,ub x]

theorem stopped_bottom_overshoot (u : A→ℝ) (H V : ℝ) (H0 : 0≤H) (V0 : 0≤V)
    (lb : ∀x,-V≤u x) (w : List A) :
    -H-V≤total u (stopped (bottom u H) w) := by
  let v := stopped (bottom u H) w
  obtain h|⟨p,x,h⟩ := List.eq_nil_or_concat' v
  · change -H-V≤total u v
    rw [h]; simp only [total,List.map_nil,List.sum_nil]; linarith
  · have e := stopAt_earlier (bottom u H) [] w p.length (by simp)
        (by change p.length<v.length; rw [h]; simp)
    have large : -H<total u p := by
      change ¬bottom u H (v.take p.length) at e
      rw [h,List.take_left] at e
      exact lt_of_not_ge e
    change -H-V≤total u v
    rw [h,total_append]
    have one : total u [x]=u x := by simp [total]
    rw [one]
    linarith only [large,lb x]

variable [Fintype A]

theorem mass_unit {P : A→ℝ} (lp : law P) (n : ℕ) (G : List A→Prop) [DecidablePred G] :
    0≤mass P n G ∧ mass P n G≤1 := by
  unfold mass
  constructor
  · calc
      _ = iid P n (fun _=>(0:ℝ)) := (iid_const P lp.2 n 0).symm
      _ ≤ _ := iid_mono P lp.1 n _ _ (fun _ _=>by split <;> norm_num)
  · calc
      _ ≤ iid P n (fun _=>(1:ℝ)) := iid_mono P lp.1 n _ _ (fun _ _=>by split <;> norm_num)
      _ = _ := iid_const P lp.2 n 1

def hitHigh (u : A→ℝ) (s H : ℝ) (w : List A) : Prop :=
  s≤total u (stopped (exit u s H) w)
def hitLow (u : A→ℝ) (s H : ℝ) (w : List A) : Prop :=
  total u (stopped (exit u s H) w)≤ -H

theorem stopped_adverse_tilt {P u : A→ℝ} {z s H : ℝ}
    (lp : law P) (lq : law (tilt P u z)) (z0 : 0≤z) (n : ℕ) :
    mass (tilt P u z) n (hitLow u s H)≤Real.exp (-(z*H)) := by
  let Q := tilt P u z
  let G (p : List A) := if total u p≤ -H then (1:ℝ) else 0
  have changeLaw := stopped_likelihood lp lq (exit u s H) n [] G
  change mass P n (hitLow u s H) =
    iid Q n (fun w=>Real.exp (-(total u (stopped (exit u s H) w)-0)*z)*G (stopped (exit u s H) w)) at changeLaw
  have q := iid_mono Q lq.1 n
    (fun w=>Real.exp (z*H)*G (stopped (exit u s H) w))
    (fun w=>Real.exp (-(total u (stopped (exit u s H) w)-0)*z)*G (stopped (exit u s H) w)) (by
      intro w _
      dsimp only [G]
      split
      · rename_i v
        simp only [mul_one]
        apply Real.exp_le_exp.mpr
        have e := mul_le_mul_of_nonneg_right v z0
        linarith only [e]
      · simp)
  rw [iid_smul,←changeLaw] at q
  change Real.exp (z*H)*mass Q n (hitLow u s H)≤_ at q
  calc
    _ = Real.exp (-(z*H))*(Real.exp (z*H)*mass Q n (hitLow u s H)) := by
      rw [←mul_assoc,←Real.exp_add,neg_add_cancel,Real.exp_zero,one_mul]
    _ ≤ Real.exp (-(z*H))*1 := mul_le_mul_of_nonneg_left
      (q.trans (mass_unit lp _ _).2) (Real.exp_pos _).le
    _ = _ := mul_one _

theorem tilted_high_from_terminal {P u : A→ℝ} {s H : ℝ} (lp : law P) (n : ℕ) :
    mass P n (fun w=>s≤total u w)≤mass P n (hitHigh u s H)+mass P n (hitLow u s H) := by
  unfold mass
  rw [←iid_add]
  apply iid_mono P lp.1 n
  intro w _
  by_cases h : s≤total u w
  · have e := stopped_hit_of_terminal (exit u s H) w (Or.inl h)
    have t : hitHigh u s H w ∨ hitLow u s H w := e
    obtain hi|lo := t
    · simp only [ite_eq_left h,ite_eq_left hi]; split <;> norm_num
    · simp only [ite_eq_left h,ite_eq_left lo]; split <;> norm_num
  · rw [ite_eq_right h]; split_ifs <;> norm_num

/-- At a bounded first passage, the literal high-before-low event costs the
exact root exponent, with just the one-step overshoot factor. -/
theorem sharp_stopped_fall {P u : A→ℝ} {z s H U : ℝ}
    (lp : law P) (lq : law (tilt P u z)) (z0 : 0≤z) (s0 : 0≤s) (U0 : 0≤U)
    (ub : ∀x,u x≤U) (n : ℕ) (high : 1/2≤mass (tilt P u z) n (fun w=>s≤total u w))
    (low : Real.exp (-(z*H))≤1/4) :
    Real.exp (-((s+U)*z))/4≤mass P n (hitHigh u s H) := by
  let Q := tilt P u z
  let G (p : List A) := if s≤total u p then (1:ℝ) else 0
  have changeLaw := stopped_likelihood lp lq (exit u s H) n [] G
  change mass P n (hitHigh u s H) =
    iid Q n (fun w=>Real.exp (-(total u (stopped (exit u s H) w)-0)*z)*G (stopped (exit u s H) w)) at changeLaw
  have q := iid_mono Q lq.1 n
    (fun w=>Real.exp (-((s+U)*z))*G (stopped (exit u s H) w))
    (fun w=>Real.exp (-(total u (stopped (exit u s H) w)-0)*z)*G (stopped (exit u s H) w)) (by
      intro w _
      dsimp only [G]
      split
      · simp only [mul_one]
        apply Real.exp_le_exp.mpr
        have e := mul_le_mul_of_nonneg_right (stopped_overshoot u s H U s0 U0 ub w) z0
        linarith only [e]
      · simp)
  rw [iid_smul,←changeLaw] at q
  change Real.exp (-((s+U)*z))*mass Q n (hitHigh u s H)≤_ at q
  have h1 := tilted_high_from_terminal (u:=u) (s:=s) (H:=H) lq n
  have h2 := stopped_adverse_tilt (s:=s) (H:=H) lp lq z0 n
  have h3 : 1/4≤mass Q n (hitHigh u s H) := by dsimp [Q]; linarith only [high,h1,h2,low]
  rw [div_eq_mul_inv]
  exact (mul_le_mul_of_nonneg_left (by norm_num; exact h3) (Real.exp_pos _).le).trans q

theorem bounded_cycle_length {P u : A→ℝ} {H V : ℝ}
    (lp : law P) (H0 : 0≤H) (V0 : 0≤V) (lb : ∀x,-V≤u x)
    (drift : mean P u<0) (n : ℕ) :
    iid P n (fun w=>((stopped (bottom u H) w).length:ℝ))≤(H+V)/(-mean P u) := by
  have E := iid_mono P lp.1 n _ _ (fun w _=>stopped_bottom_overshoot u H V H0 V0 lb w)
  rw [iid_const P lp.2,bounded_wald lp (bottom u H) n] at E
  exact (le_div_iff₀ (neg_pos.mpr drift)).mpr (by linarith only [E])

end
end C186AP
