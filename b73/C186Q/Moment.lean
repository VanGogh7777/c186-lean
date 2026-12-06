/- SPDX-License-Identifier: Apache-2.0 -/
module
public import C186T.Stationary

@[expose] public section

noncomputable section
namespace C186Q
open C186B C186F Finset
variable {A : Type*} [Fintype A]

/-- The one-coordinate oscillation of a list statistic, including all positions. -/
def Osc (F : List A→ℝ) := ∀ pre tail : List A, ∀ c d : A,
  |F (pre++c::tail)-F (pre++d::tail)|≤1

private theorem near_mean {P : A→ℝ} (hP : law P) (n : ℕ) (F : List A→ℝ) (ho : Osc F)
    (c : A) : |iid P n (fun cs=>F (c::cs))-iid P (n+1) F|≤1 := by
  let B := fun x:A => iid P n (fun cs=>F (x::cs))
  have step (i j : A) : B i ≤ B j+1 := by
    have hh := iid_mono P hP.1 n (fun cs=>F (i::cs)) (fun cs=>F (j::cs)+1) (fun cs _=>by
      have H:= (abs_le.mp (ho [] cs i j)).2
      simp only [List.nil_append] at H; linarith)
    rwa [iid_add,iid_const P hP.2] at hh
  have norm (v : ℝ) : ∑i,P i*v=v := by rw [←sum_mul,hP.2,one_mul]
  have upper := sum_le_sum (s:=univ) (fun j _ => mul_le_mul_of_nonneg_left (step j c) (hP.1 j))
  have lower := sum_le_sum (s:=univ) (fun j _ => mul_le_mul_of_nonneg_left (step c j) (hP.1 j))
  rw [norm] at upper
  simp only [mul_add,mul_one,sum_add_distrib,hP.2,norm] at lower
  change |B c-(∑i,P i*B i)|≤1
  exact abs_le.mpr ⟨by linarith,by linarith⟩

private theorem increment (s d k : ℝ) (hk : 0≤k) (hd : |d|≤1) :
    ((s+d)^2+10*k)^2 ≤ (s^2+10*(k+1))^2 + (4*s^3+40*k*s)*d := by
  have h2 : d^2≤1 := by simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg d) hd 2
  have h4 : d^4≤1 := by simpa only [←pow_mul,one_pow] using pow_le_pow_left₀ (sq_nonneg d) h2 2
  have h6 : d^6≤1 := by simpa only [←pow_mul,one_pow] using pow_le_pow_left₀ (sq_nonneg d) h2 3
  nlinarith only [sq_nonneg (s-d^3),h6,h4,sq_nonneg s,hk,
    mul_le_mul_of_nonneg_left h2 (sq_nonneg s),mul_le_mul_of_nonneg_left h2 hk]

/-- Fourth-moment bounded-difference inequality, proved directly for the
finite iid cylinder integrals. The translated form carries the martingale
increment through the induction without assuming conditional independence. -/
theorem iid_fourth {P : A→ℝ} (hP : law P) (n : ℕ) (F : List A→ℝ) (ho : Osc F) (s : ℝ) :
    iid P n (fun cs => (s+(F cs-iid P n F))^4) ≤ (s^2+10*(n:ℝ))^2 := by
  induction n generalizing F s with
  | zero => simp [iid]; ring_nf; rfl
  | succ n ih =>
    let B := fun c:A => iid P n (fun cs=>F (c::cs))
    let m := iid P (n+1) F
    let d := fun c=>B c-m
    have cent : ∑c,P c*d c=0 := by simp only [d,mul_sub,sum_sub_distrib,←sum_mul,hP.2,one_mul]; exact sub_self _
    have H (c:A) := ih (fun cs=>F (c::cs)) (fun pre tail i j=>ho (c::pre) tail i j) (s+d c)
    have bnd (c:A) : iid P n (fun cs=>(s+(F (c::cs)-m))^4) ≤
        (s^2+10*((n:ℝ)+1))^2+(4*s^3+40*n*s)*d c := by
      have e : (fun cs=> (s+(F (c::cs)-m))^4) =
          (fun cs=> (s+d c+(F (c::cs)-B c))^4) := by funext cs; dsimp [d]; ring
      rw [e]; exact (H c).trans (increment _ _ _ (Nat.cast_nonneg n) (near_mean hP n F ho c))
    change (∑c,P c*iid P n (fun cs=>(s+(F (c::cs)-m))^4))≤_
    apply (sum_le_sum (s:=univ) (fun (c:A) _=>mul_le_mul_of_nonneg_left (bnd c) (hP.1 c))).trans
    simp only [mul_add,sum_add_distrib]
    rw [←sum_mul,hP.2,one_mul]
    simp_rw [mul_left_comm (P _) (4*s^3+40*(n:ℝ)*s),←mul_sum,cent,mul_zero,add_zero,Nat.cast_succ]
    apply le_of_eq; ring
end C186Q
