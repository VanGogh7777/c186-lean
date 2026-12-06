/- SPDX-License-Identifier: Apache-2.0 -/
module
public import C186F.Coordinates

@[expose] public section

namespace C186F
open Finset C186X
noncomputable def edit (p : ℕ → ℝ) (k : ℕ) := p k - flat 12 k
noncomputable def scaled (p : ℕ → ℝ) (δ : ℝ) (k : ℕ) := edit p k / δ
theorem edit_moments {p : ℕ → ℝ} {δ : ℝ} (hp : reduced 12 5 δ p) : annihilates (edit p) := by
  intro r hr
  have H := hp.2.1 r hr
  unfold factorialMoment edit at *; simp_rw [sub_mul,sum_sub_distrib]; exact sub_eq_zero.mpr H
theorem scaled_facts {p : ℕ → ℝ} {δ : ℝ} (hd : 0 < δ) (hp : reduced 12 5 δ p) :
    annihilates (scaled p δ) ∧ (∑ k ∈ range 13, |scaled p δ k|) ≤ 2 ∧
    ∀ k ≤ 12, 0 ≤ flat 12 k + δ*scaled p δ k := by
  have hh (k : ℕ) : δ*scaled p δ k = edit p k := by unfold scaled; field_simp
  refine ⟨?_,?_,?_⟩
  · intro r hr; have H := edit_moments hp r hr
    unfold factorialMoment scaled at *; simp only [div_eq_mul_inv]
    calc (∑ k ∈ range (12+1), edit p k * δ⁻¹ * ↑(k.choose r)) =
          (∑ k ∈ range (12+1), edit p k * ↑(k.choose r))*δ⁻¹ := by
            rw [sum_mul]; apply sum_congr rfl; intro k _; ring
      _ = 0 := by rw [H,zero_mul]
  · have b := hp.2.2
    unfold countTV at b; have h : ∑ k ∈ range 13, |scaled p δ k| =
        (∑ k ∈ range 13, |edit p k|)/δ := by
      simp only [scaled,abs_div,abs_of_pos hd]; simp only [div_eq_mul_inv,sum_mul]
    rw [h,div_le_iff₀ hd]; unfold edit; linarith
  · intro k hk; rw [hh,edit]; linarith [hp.1.1 k hk]
theorem row_endpoint (δ t s : ℝ) : row δ t s 0 + row δ t s 12 = 1/2048+(4/15)*δ := by
  norm_num [row,dir,flat,Nat.choose]; ring
theorem primary_cap {p : ℕ → ℝ} {δ : ℝ} (hp : reduced 12 5 δ p) :
    p 0 + p 12 ≤ 1/2048+(4/15)*δ := by
  have H := dual_cap (edit_moments hp); have hb := hp.2.2
  unfold edit at H; norm_num [flat,Nat.choose] at H
  unfold countTV at hb; norm_num [flat,Nat.choose] at hb; linarith
/-- Derives the whole contact face from the original reduced constraints. No assumption
that an edit is supported on a pre-specified list, or has an allowed orientation. -/
theorem optimal_representation {p : ℕ → ℝ} {δ : ℝ} (hd : 0 < δ) (hp : reduced 12 5 δ p)
    (hs : p 0+p 12=1/2048+(4/15)*δ) :
    ∃ t s, Face ((24/4096)/δ) t s ∧ ∀ k ≤ 12, p k=row δ t s k := by
  let d := scaled p δ
  obtain ⟨ha,hb,hn⟩ := scaled_facts hd hp
  have he : d 0+d 12=4/15 := by
    dsimp [d,scaled,edit]; norm_num [flat,Nat.choose]; field_simp; linarith
  have coords := saturated_coordinates ha hb he
  refine ⟨d 2+d 10,d 0-d 12,signs_force_face hd ha hb he coords hn,?_⟩
  intro k hk; rw [row,←coords k hk]; dsimp [scaled,edit]; field_simp; ring
theorem no_saturation_above {p : ℕ → ℝ} {δ : ℝ} (hd : 125/13824 < δ) (hp : reduced 12 5 δ p) :
    p 0+p 12 < 1/2048+(4/15)*δ := by
  apply lt_of_le_of_ne (primary_cap hp); intro he
  have hδ : 0 < δ := by linarith
  obtain ⟨t,s,ht,_⟩ := optimal_representation hδ hp he
  have hh := (le_div_iff₀ hδ).mp (feasible_iff_capacity.mp ⟨t,s,ht⟩)
  linarith
end C186F
