/- SPDX-License-Identifier: Apache-2.0 -/
module
public import C186AI.Enclosure
public import C186AI.EndpointExp

@[expose] public section
noncomputable section
namespace C186AI
open Real Set
theorem low_sign : L lo < -(197/10000) := by
  have hT : enc lo (1367/250:ℝ) (1367/250:ℝ) := by constructor <;> norm_num [lo,hi]
  have hA : enc (alpha*lo) (193322993975979/25000000000000:ℝ) (96661496988673/12500000000000:ℝ) := by convert alpha_box.mul hT (by norm_num) (by norm_num) using 1 <;> norm_num
  obtain ⟨s,c⟩ := hT.hyp (by norm_num) hyp_at_0.1.1 hyp_at_0.1.2 hyp_at_0.2.1 hyp_at_0.2.2
  obtain ⟨S,C⟩ := hA.hyp (by norm_num) hyp_at_2.1.1 hyp_at_3.1.2 hyp_at_2.2.1 hyp_at_3.2.2
  have h := (((((enc.point (1:ℝ)).add ((hT.add (enc.point (3:ℝ))).mul s (by norm_num) (by norm_num))).add (hT.mul c (by norm_num) (by norm_num))).add (((hT.mul (enc.point (1/2:ℝ)) (by norm_num) (by norm_num)).sub (enc.point (1:ℝ))).mul C (by norm_num) (by norm_num))).sub (((enc.point (9/4:ℝ)).mul alpha_box (by norm_num) (by norm_num)).mul S (by norm_num) (by norm_num)))
  have hv := h.2
  unfold L
  simp only [alpha] at hv ⊢
  linarith only [hv]
theorem high_sign : (1025/10000)< L hi := by
  have hT : enc hi (5469/1000:ℝ) (5469/1000:ℝ) := by constructor <;> norm_num [lo,hi]
  have hA : enc (alpha*hi) (773433397260153/100000000000000:ℝ) (386716698632811/50000000000000:ℝ) := by convert alpha_box.mul hT (by norm_num) (by norm_num) using 1 <;> norm_num
  obtain ⟨s,c⟩ := hT.hyp (by norm_num) hyp_at_1.1.1 hyp_at_1.1.2 hyp_at_1.2.1 hyp_at_1.2.2
  obtain ⟨S,C⟩ := hA.hyp (by norm_num) hyp_at_4.1.1 hyp_at_5.1.2 hyp_at_4.2.1 hyp_at_5.2.2
  have h := (((((enc.point (1:ℝ)).add ((hT.add (enc.point (3:ℝ))).mul s (by norm_num) (by norm_num))).add (hT.mul c (by norm_num) (by norm_num))).add (((hT.mul (enc.point (1/2:ℝ)) (by norm_num) (by norm_num)).sub (enc.point (1:ℝ))).mul C (by norm_num) (by norm_num))).sub (((enc.point (9/4:ℝ)).mul alpha_box (by norm_num) (by norm_num)).mul S (by norm_num) (by norm_num)))
  have hv := h.1
  unfold L
  simp only [alpha] at hv ⊢
  linarith only [hv]
theorem derivative_lower (t : ℝ) (ht : t∈Icc lo hi) : 100<Lprime t := by
  have hT : enc t (1367/250:ℝ) (5469/1000:ℝ) := by norm_num [lo,hi,enc] at ht ⊢; exact ht
  have hA : enc (alpha*t) (193322993975979/25000000000000:ℝ) (386716698632811/50000000000000:ℝ) := by convert alpha_box.mul hT (by norm_num) (by norm_num) using 1 <;> norm_num
  obtain ⟨s,c⟩ := hT.hyp (by norm_num) hyp_at_0.1.1 hyp_at_1.1.2 hyp_at_0.2.1 hyp_at_1.2.2
  obtain ⟨S,C⟩ := hA.hyp (by norm_num) hyp_at_2.1.1 hyp_at_5.1.2 hyp_at_2.2.1 hyp_at_5.2.2
  have h := (((((hT.add (enc.point (1:ℝ))).mul s (by norm_num) (by norm_num)).add ((hT.add (enc.point (4:ℝ))).mul c (by norm_num) (by norm_num))).sub ((enc.point (4:ℝ)).mul C (by norm_num) (by norm_num))).add ((alpha_box.mul ((hT.mul (enc.point (1/2:ℝ)) (by norm_num) (by norm_num)).sub (enc.point (1:ℝ))) (by norm_num) (by norm_num)).mul S (by norm_num) (by norm_num)))
  have hv := h.1
  unfold Lprime
  simp only [alpha] at hv ⊢
  linarith only [hv]
end C186AI
