module
public import C186F.RootTests
public import C186F.Cramer
public import C186B.Prefix

@[expose] public section

noncomputable section
namespace C186AJ
open Finset C186B C186F
/-- false is the low-hopping site. γ is retention, not replacement. -/
def lowProb (γ : ℝ) (y : Bool) := if y then (1-γ)/2 else (1+γ)/2
def weight (γ : ℝ) (y x : Bool) := if x then 1-lowProb γ y else lowProb γ y
def gain (a b : ℝ) (x : Bool) := if x then -b else a
theorem site_law {γ : ℝ} (h0 : 0≤γ) (h1 : γ≤1) (y : Bool) : law (weight γ y) := by
  constructor
  · intro x; cases y <;> cases x <;> simp [weight,lowProb] <;> linarith
  · simp [weight]
def worst (γ a b : ℝ) := mgf (weight γ false) (gain a b)
theorem worst_formula (γ a b z : ℝ) : worst γ a b z =
    ((1+γ)*Real.exp (a*z)+(1-γ)*Real.exp (-b*z))/2 := by
  simp [worst,mgf,weight,gain,lowProb]; ring
theorem hidden_mean (γ a b : ℝ) : (∑ x : Bool,weight γ false x*gain a b x)=a-(1-γ)*(a+b)/2 := by
  simp [weight,gain,lowProb]; ring
theorem mgf_worst {γ a b z : ℝ} (h0 : 0≤γ) (ha : 0<a) (hb : a<b) (hz : 0<z) (y : Bool) :
    mgf (weight γ y) (gain a b) z ≤ worst γ a b z := by
  cases y with
  | false => rfl
  | true =>
    rw [worst_formula]
    simp [mgf,weight,gain,lowProb]
    have h := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (show -b≤a by linarith) hz.le)
    rw [neg_mul] at h; nlinarith only [mul_le_mul_of_nonneg_left h h0]
def kappa (γ a b : ℝ) : ℝ := by classical exact if h : ∃ z, C186X.Crossing (worst γ a b) z then h.choose else 0
theorem root_unique {γ a b : ℝ} (h0 : 0≤γ) (h1 : γ≤1) (ha : 0<a)
    (drift : a<(1-γ)*(a+b)/2) : ∃! z, C186X.Crossing (worst γ a b) z := by
  have lawP := site_law h0 h1 false
  apply mgf_crossing lawP.1 lawP.2
  · rw [hidden_mean]; linarith
  · show 0<weight γ false false; simp [weight,lowProb]; linarith
  · exact ha
theorem root_spec {γ a b : ℝ} (h0 : 0≤γ) (h1 : γ≤1) (ha : 0<a)
    (drift : a<(1-γ)*(a+b)/2) : C186X.Crossing (worst γ a b) (kappa γ a b) := by
  have h := (root_unique h0 h1 ha drift).exists
  rw [kappa,dite_eq_left h]; exact h.choose_spec
def tail (y : ℕ→Bool) : ℕ→Bool := fun i=>y (i+1)
def draw (γ : ℝ) (y : ℕ→Bool) : ℕ → (List Bool→ℝ) → ℝ
  | 0,F => F []
  | n+1,F => ∑ x : Bool, weight γ (y 0) x * draw γ (tail y) n (fun xs=>F (x::xs))
theorem draw_mono {γ : ℝ} (h0 : 0≤γ) (h1 : γ≤1) (y : ℕ→Bool) (n : ℕ)
    (F G : List Bool→ℝ) (h : ∀xs, xs.length=n → F xs≤G xs) : draw γ y n F≤draw γ y n G := by
  induction n generalizing y F G with
  | zero => exact h [] rfl
  | succ n ih =>
    apply sum_le_sum; intro x _
    apply mul_le_mul_of_nonneg_left _ ((site_law h0 h1 _).1 x)
    apply ih; intro xs hs; exact h _ (by simp [hs])
theorem draw_const {γ : ℝ} (h0 : 0≤γ) (h1 : γ≤1) (y : ℕ→Bool) (n : ℕ) (c : ℝ) :
    draw γ y n (fun _=>c)=c := by
  induction n generalizing y with
  | zero => rfl
  | succ n ih => simp only [draw,ih,←sum_mul,(site_law h0 h1 _).2,one_mul]
theorem draw_smul (γ : ℝ) (y : ℕ→Bool) (n : ℕ) (c : ℝ) (F : List Bool→ℝ) :
    draw γ y n (fun xs=>c*F xs)=c*draw γ y n F := by
  induction n generalizing y F with
  | zero => rfl
  | succ n ih =>
    simp only [draw,ih,mul_sum]; apply sum_congr rfl; intro x _; ring
theorem draw_sum {I : Type*} [Fintype I] (γ : ℝ) (y : ℕ→Bool) (n : ℕ) (F : I→List Bool→ℝ) :
    draw γ y n (fun xs=>∑i,F i xs)=∑i,draw γ y n (F i) := by
  induction n generalizing y F with
  | zero => rfl
  | succ n ih => simp only [draw,ih,mul_sum]; rw [sum_comm]
theorem draw_add (γ : ℝ) (y : ℕ→Bool) (n : ℕ) (F G : List Bool→ℝ) :
    draw γ y n (fun xs=>F xs+G xs)=draw γ y n F+draw γ y n G := by
  induction n generalizing y F G with
  | zero => rfl
  | succ n ih => simp only [draw,ih,mul_add,sum_add_distrib]
end C186AJ
