module
public import U8V.V00Base

@[expose] public section

/-! Frozen evidence: Original §§1–2: exact inverse impulse on arbitrary-length tails, including how Schur uses absolute products rather than independent trials. -/
noncomputable section
open scoped BigOperators
namespace U8V
def inverseTail (h : ℕ → ℝ) (j : ℕ) : ℕ → ℝ
  | 0 => 1/h j
  | n+1 => -inverseTail h j n / h (j+(n+1))
theorem kernel_product (h : ℕ → ℝ) (j n : ℕ) :
    inverseTail h j n = (-1:ℝ)^n/(∏i∈Finset.range (n+1),h (j+i)) := by
  induction n with
  | zero => simp [inverseTail]
  | succ n ih =>
    rw [inverseTail,ih,pow_succ,Finset.prod_range_succ (n:=n+1)]
    simp [div_eq_mul_inv]; ring
theorem abs_inverse_tail (h : ℕ → ℝ) (j n : ℕ) :
    |inverseTail h j n| = 1/(∏i∈Finset.range (n+1),|h (j+i)|) := by
  rw [kernel_product,abs_div,abs_pow,Finset.abs_prod]; simp
#print axioms kernel_product
#print axioms abs_inverse_tail
end U8V
