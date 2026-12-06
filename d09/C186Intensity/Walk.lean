module
public import C186AJ.Moment
public import C186AL.FiniteLaw

@[expose] public section

/-! Finite independent walk used only for the exact native three-bin
inverse-row intensity. No IID or eigenvalue independence is required. -/
namespace C186Intensity
open Classical Finset C186F
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

abbrev Tape := ℕ → Bool → ℝ

def draw (p : Tape) (i : ℕ) : ℕ → (List Bool → ℝ) → ℝ
  | 0, f => f []
  | n+1, f => ∑ b, p i b * draw p (i+1) n (fun xs => f (b::xs))

theorem draw_congr (p : Tape) (i n : ℕ) {f g : List Bool → ℝ}
    (h : ∀ xs, xs.length=n → f xs=g xs) : draw p i n f=draw p i n g := by
  induction n generalizing i f g with
  | zero => exact h [] rfl
  | succ n ih =>
    simp only [draw]
    apply sum_congr rfl; intro b _
    rw [ih (i+1) (fun xs hx => h (b::xs) (by simp [hx]))]

theorem draw_mono (p : Tape) (lp : ∀ i, law (p i)) (i n : ℕ) {f g : List Bool → ℝ}
    (h : ∀ xs, xs.length=n → f xs≤g xs) : draw p i n f≤draw p i n g := by
  induction n generalizing i f g with
  | zero => exact h [] rfl
  | succ n ih =>
    simp only [draw]
    exact sum_le_sum fun b _ =>
      mul_le_mul_of_nonneg_left (ih (i+1) (fun xs hx=>h (b::xs) (by simp [hx]))) ((lp i).1 b)

theorem draw_const (p : Tape) (lp : ∀ i, law (p i)) (i n : ℕ) (c : ℝ) :
    draw p i n (fun _=>c)=c := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => simp only [draw,ih,←sum_mul,(lp i).2,one_mul]

theorem draw_mul (p : Tape) (i n : ℕ) (c : ℝ) (f : List Bool → ℝ) :
    draw p i n (fun xs=>c*f xs)=c*draw p i n f := by
  induction n generalizing i f with
  | zero => rfl
  | succ n ih =>
    simp only [draw,ih,mul_sum]
    apply sum_congr rfl; intro b _; ring

theorem draw_sum (p : Tape) {J : Type*} (S : Finset J) (i n : ℕ) (f : J → List Bool → ℝ) :
    draw p i n (fun xs=>∑ j∈S,f j xs)=∑ j∈S,draw p i n (f j) := by
  induction n generalizing i f with
  | zero => rfl
  | succ n ih =>
    simp only [draw,ih,mul_sum]
    rw [sum_comm]

def mg (p : Tape) (g : Bool → ℝ) (r : ℝ) (i : ℕ) : ℝ :=
  ∑ b,p i b * Real.exp (r*g b)

def prefixGain (g : Bool → ℝ) (xs : List Bool) (j : ℕ) : ℝ :=
  ((xs.take j).map g).sum

theorem gain_succ (g : Bool→ℝ) (b : Bool) (xs : List Bool) (j : ℕ) :
    prefixGain g (b::xs) (j+1)=g b+prefixGain g xs j := by
  simp [prefixGain,List.take_succ_cons]

theorem moment_exact (p : Tape) (lp : ∀ i, law (p i)) (g : Bool→ℝ) (r : ℝ)
    (i n : ℕ) {j : ℕ} (jN : j≤n) :
    draw p i n (fun xs=>Real.exp (r*prefixGain g xs j)) =
      ∏ k∈range j,mg p g r (i+k) := by
  induction n generalizing i j with
  | zero =>
    obtain rfl : j=0 := by omega
    simp [draw,prefixGain]
  | succ n ih =>
    cases j with
    | zero => simp [prefixGain,draw_const p lp]
    | succ j =>
      rw [Finset.prod_range_succ']
      simp only [draw,gain_succ,mul_add,Real.exp_add,draw_mul,
        ih (i+1) (by omega : j≤n)]
      have eq (k : ℕ) : i+1+k=i+(k+1) := by omega
      simp_rw [eq,←mul_assoc,←sum_mul]
      simp [mg,mul_comm]

def hitProb (p : Tape) (g : Bool→ℝ) (H : ℝ→Prop) [DecidablePred H]
    (i : ℕ) : ℕ → ℝ → ℝ
  | 0, s => if H s then 1 else 0
  | n+1, s => if H s then 1 else ∑ b,p i b * hitProb p g H (i+1) n (s+g b)

theorem hit_root (p : Tape) (lp : ∀ i, law (p i)) (g : Bool→ℝ)
    (H : ℝ→Prop) [DecidablePred H] {r a : ℝ} (r0 : 0≤r)
    (edge : ∀ v,H v→a≤v) (i n : ℕ) (s M : ℝ)
    (D : ∀ j≤n,(∏ k∈range j,mg p g r (i+k))≤M) :
    hitProb p g H i n s ≤ M*Real.exp (r*(s-a)) := by
  have hit (M : ℝ) (M1 : 1≤M) {v : ℝ} (hv : a≤v) : 1≤M*Real.exp (r*(v-a)) := by
    calc
      1 ≤ M := M1
      _ = M*1 := (mul_one M).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.one_le_exp_iff.mpr (mul_nonneg r0 (sub_nonneg.mpr hv))) (by linarith)
  induction n generalizing i s M with
  | zero =>
    rw [hitProb]
    split_ifs with h
    · exact hit M (by simpa using D 0 (Nat.zero_le _)) (edge _ h)
    · have M1 : 1≤M := by simpa using D 0 (Nat.zero_le _)
      positivity
  | succ n ih =>
    rw [hitProb]
    split_ifs with hs
    · exact hit M (by simpa using D 0 (Nat.zero_le _)) (edge _ hs)
    let z := mg p g r i
    have zp : 0<z := by
      unfold z mg
      have P := (lp i).2
      rw [Fintype.sum_bool] at P ⊢
      have E (b : Bool) := Real.exp_pos (r*g b)
      have n0 := (lp i).1 false
      have n1 := (lp i).1 true
      by_cases h : 0 < p i false
      · exact add_pos_of_nonneg_of_pos (mul_nonneg n1 (E true).le) (mul_pos h (E false))
      · exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) (E true))
          (mul_nonneg n0 (E false).le)
    have tail (j : ℕ) (hj : j≤n) :
        (∏ k∈range j,mg p g r ((i+1)+k))≤M/z := by
      have next := D (j+1) (by omega)
      rw [Finset.prod_range_succ'] at next
      apply (le_div_iff₀ zp).2
      have eq (k : ℕ) : i+1+k=i+(k+1) := by omega
      simp_rw [eq]
      simpa only [Nat.add_zero,z] using next
    calc
      _ ≤ ∑ b,p i b*((M/z)*Real.exp (r*(s+g b-a))) :=
        sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (ih (i+1) (s+g b) (M/z) tail) ((lp i).1 b)
      _ = M/z*Real.exp (r*(s-a))*z := by
        have e (b : Bool) : r*(s+g b-a)=r*(s-a)+r*g b := by ring
        change (∑ b,p i b * ((M/z)*Real.exp (r*(s+g b-a)))) = _
        rw [show z=∑ b,p i b * Real.exp (r*g b) from rfl, mul_sum]
        simp only [e,Real.exp_add]
        apply sum_congr rfl; intro b _; ring
      _ = _ := by field_simp

def trace (g : Bool→ℝ) : ℝ → List Bool → List ℝ
  | s, []=>[s]
  | s, b::xs=>s::trace g (s+g b) xs

theorem trace_length (g : Bool→ℝ) (s : ℝ) (xs : List Bool) :
    (trace g s xs).length=xs.length+1 := by
  induction xs generalizing s with
  | nil => rfl
  | cons b xs ih => simp [trace,ih]

theorem trace_at (g : Bool→ℝ) (s : ℝ) (xs : List Bool) (j : ℕ) (hj : j<(trace g s xs).length) :
    (trace g s xs)[j]=s+prefixGain g xs j := by
  induction xs generalizing s j with
  | nil =>
    obtain rfl : j=0 := by change j<1 at hj; omega
    simp [trace,prefixGain]
  | cons b xs ih =>
    cases j with
    | zero => simp [trace,prefixGain]
    | succ j =>
      change j+1 < (s::trace g (s+g b) xs).length at hj
      change (trace g (s+g b) xs)[j]'(by simpa using hj) = _
      rw [ih (s+g b) j (by simpa using hj),gain_succ]; ring

def indicator (P : Prop) [Decidable P] : ℝ := if P then 1 else 0

theorem draw_hit (p : Tape) (lp : ∀ i, law (p i)) (g : Bool→ℝ)
    (H : ℝ→Prop) [DecidablePred H] (i n : ℕ) (s : ℝ) :
    draw p i n (fun xs=>indicator (∃ v∈trace g s xs,H v)) = hitProb p g H i n s := by
  induction n generalizing i s with
  | zero => simp [draw,trace,hitProb,indicator]
  | succ n ih =>
    by_cases hs : H s
    · rw [hitProb,ite_eq_left hs,←draw_const p lp i (n+1) 1]
      apply draw_congr p i _
      intro xs _
      have sm : s∈trace g s xs := by cases xs <;> simp [trace]
      simp [indicator,show ∃ v∈trace g s xs,H v from ⟨s,sm,hs⟩]
    · simp only [draw,hitProb,trace,List.mem_cons,exists_eq_or_imp,hs,false_or,ih,ite_false]

end
end C186Intensity
