/- SPDX-License-Identifier: Apache-2.0 -/
module
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import C186F.TiltWord

@[expose] public section

namespace C186F
open Finset
noncomputable def productWeight {n : ℕ} (one zero : Fin n → ℝ) (v : Cube n) :=
  (∏ i ∈ v, one i) * ∏ i ∈ univ \ v, zero i
theorem product_total {n : ℕ} (one zero : Fin n → ℝ) :
    ∑ v : Cube n, productWeight one zero v = ∏ i, (one i+zero i) := by
  rw [prod_add]; simp [productWeight]
theorem product_pay {n : ℕ} (one zero : Fin n → ℝ) (v : Cube n) (l h : ℝ) :
    productWeight one zero v * (l^(n-v.card)*h^v.card) =
    productWeight (fun i => one i*h) (fun i => zero i*l) v := by
  simp [productWeight,prod_mul_distrib,card_sdiff_of_subset]; ring
noncomputable def prOne {n : ℕ} (ret : ℝ) (w : Cube n) (i : Fin n) :=
  if i ∈ w then (1+ret)/((2:ℕ):ℝ) else (1-ret)/((2:ℕ):ℝ)
noncomputable def channel {n : ℕ} (ret : ℝ) (w v : Cube n) :=
  productWeight (prOne ret w) (fun i => 1-prOne ret w i) v
theorem channel_nonnegative {n : ℕ} (r : ℝ) (h0 : 0 ≤ r) (h1 : r ≤ 1) (w v : Cube n) : 0 ≤ channel r w v := by
  unfold channel productWeight; apply mul_nonneg <;> apply prod_nonneg <;> intro i _ <;> unfold prOne <;> split <;> linarith
theorem channel_mass {n : ℕ} (r : ℝ) (w : Cube n) : ∑ v, channel r w v=1 := by
  unfold channel; rw [product_total]; simp
noncomputable def b0 (r l h : ℝ) := ((1+r)*l+(1-r)*h)/2
noncomputable def b1 (r l h : ℝ) := ((1-r)*l+(1+r)*h)/2
theorem channel_transform {n : ℕ} (w : Cube n) (r l h : ℝ) :
    (∑ v, channel r w v*(l^(n-v.card)*h^v.card)) =
    b0 r l h^(n-w.card)*b1 r l h^w.card := by
  unfold channel; simp_rw [product_pay]; rw [product_total]
  have aux (i : Fin n) : prOne r w i*h + (1-prOne r w i)*l = if i∈w then b1 r l h else b0 r l h := by
    by_cases hi : i∈w <;> simp [prOne,b1,b0,hi] <;> ring
  simp_rw [aux]; rw [prod_ite]
  have hc : ({i : Fin n | i ∉ w} : Finset _) = univ \ w := by ext; simp
  simp [hc,card_sdiff_of_subset,mul_comm]
noncomputable def refreshed {n : ℕ} (r : ℝ) (p : Cube n → ℝ) (v : Cube n) := ∑ w, p w*channel r w v
theorem refreshed_law {n : ℕ} {p : Cube n → ℝ} (hp : law p) (r : ℝ) (h0 : 0 ≤ r) (h1 : r ≤ 1) :
    law (refreshed r p) := by
  refine ⟨fun _ => sum_nonneg (fun w _ => mul_nonneg (hp.1 w) (channel_nonnegative r h0 h1 _ _)),?_⟩
  calc
    (∑ v : Cube n, refreshed r p v) =
        ∑ w : Cube n, ∑ v : Cube n, p w * channel r w v := Finset.sum_comm
    _ = ∑ w : Cube n, p w := Finset.sum_congr rfl (fun w _ =>
      ((Finset.mul_sum (s := Finset.univ) (f := channel r w) (a := p w)).symm.trans
        ((congrArg (fun x => p w * x) (channel_mass r w)).trans (mul_one (p w)))))
    _ = 1 := hp.2
noncomputable def transform {n : ℕ} (q : Cube n → ℝ) (l h : ℝ) := ∑ v, q v*(l^(n-v.card)*h^v.card)
theorem refresh_transform {n : ℕ} (q : Cube n → ℝ) (r l h : ℝ) :
    transform (refreshed r q) l h = transform q (b0 r l h) (b1 r l h) := by
  unfold transform refreshed; simp_rw [sum_mul]; rw [sum_comm]
  apply sum_congr rfl; intro w _; simp_rw [mul_assoc,←mul_sum,channel_transform]
theorem transform_pgf {n : ℕ} (q : Cube n → ℝ) (l h : ℝ) (hl : l ≠ 0) :
    transform q l h = l^n * ∑ w, q w*(h/l)^w.card := by
  unfold transform; rw [mul_sum]; apply sum_congr rfl; intro w _; rw [div_pow]
  have hw : n = n-w.card+w.card := (Nat.sub_add_cancel (card_le w)).symm
  conv_rhs => lhs; rw [hw,pow_add]
  field_simp
end C186F
