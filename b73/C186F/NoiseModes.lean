/- SPDX-License-Identifier: Apache-2.0 -/
module
public import C186F.Channel
public import C186F.Walsh

@[expose] public section

namespace C186F
open Finset
theorem char_inter {n : ℕ} (T v : Cube n) : character T v = (-1:ℝ)^(T∩v).card := by
  unfold character spin; rw [prod_ite]; simp only [prod_const,one_pow,mul_one]
  congr 2
theorem char_symm {n : ℕ} (T v : Cube n) : character T v = character v T := by
  rw [char_inter,char_inter,inter_comm]
theorem channel_character {n : ℕ} (r : ℝ) (T w : Cube n) :
    coefficient (channel r w) T = r^T.card*character T w := by
  unfold coefficient
  calc (∑ v, channel r w v * character T v) = ∑ v : Cube n,
      productWeight (fun i => prOne r w i*spin T i) (fun i => 1-prOne r w i) v := by
        apply sum_congr rfl; intro v _; rw [char_symm]
        simp only [productWeight,channel,character,prod_mul_distrib]; ring
    _ = _ := by
      rw [product_total]
      have H (i : Fin n) : prOne r w i*spin T i+(1-prOne r w i) =
        if i∈T then r*spin w i else 1 := by
        by_cases ht : i∈T <;> by_cases hw : i∈w <;> simp [prOne,spin,ht,hw] <;> ring
      simp_rw [H]; rw [prod_ite]; simp [prod_mul_distrib,character]
theorem refresh_diagonal {n : ℕ} (p : Cube n → ℝ) (r : ℝ) (T : Cube n) :
    coefficient (refreshed r p) T = r^T.card * coefficient p T := by
  unfold coefficient refreshed; simp_rw [sum_mul]; rw [sum_comm,mul_sum]
  apply sum_congr rfl; intro w _; simp_rw [mul_assoc,←mul_sum]
  change p w * coefficient (channel r w) T = _; rw [channel_character]; ring
theorem zero_channel {n : ℕ} (w : Cube n) : channel 0 w=uniform n := by
  funext v
  have h (i : Fin n) : prOne 0 w i=1/2 := by by_cases hi : i∈w <;> norm_num [prOne,hi]
  unfold channel productWeight uniform; simp_rw [h]
  norm_num [card_sdiff_of_subset,one_div]; rw [←mul_inv,←pow_add,Nat.add_sub_of_le (card_le v)]
theorem iid_high_mode {n : ℕ} (T : Cube n) (h : T.Nonempty) : coefficient (uniform n) T=0 := by
  rw [←zero_channel (∅ : Cube n),channel_character,zero_pow (card_ne_zero.mpr h),zero_mul]
theorem refresh_fair {n d : ℕ} {q : Cube n → ℝ} (r : ℝ) (h : completeMatch d q (uniform n)) :
    completeMatch d (refreshed r q) (uniform n) := by
  apply (walsh_iff_patterns _ _).mp; intro T hT; rw [refresh_diagonal,low_walsh_match (complete_to_all h) T hT]
  rcases T.eq_empty_or_nonempty with h|h
  · simp [h]
  · rw [iid_high_mode T h,mul_zero]
end C186F
