/- SPDX-License-Identifier: Apache-2.0 -/
module
public import C186AI.Pairing

@[expose] public section
noncomputable section
namespace C186AI
open Real Finset
theorem exp_at_0 : (118492873/500000:ℝ) ≤ exp (1367/250:ℝ) ∧ exp (1367/250:ℝ) ≤ (236985747/1000000:ℝ) := by
  have e := Real.exp_bound (x:=(1367/4000:ℝ)) (n:=12) (by norm_num) (by decide)
  rw [abs_le] at e
  norm_num [sum_range_succ,Nat.factorial] at e
  have hh : (351852100357/250000000000:ℝ) ≤ exp (1367/4000:ℝ) := by linarith only [e.1]
  have ht : exp (1367/4000:ℝ) ≤ (1407408401429/1000000000000:ℝ) := by linarith only [e.2]
  rw [show (1367/250:ℝ)=((16:ℕ):ℝ)*(1367/4000:ℝ) by norm_num,exp_nat_mul (1367/4000:ℝ) 16]
  exact ⟨(by norm_num : (118492873/500000:ℝ)≤ (351852100357/250000000000:ℝ)^16).trans (pow_le_pow_left₀ (by norm_num) hh 16),
    (pow_le_pow_left₀ (exp_pos _).le ht 16).trans (by norm_num)⟩
theorem hyp_at_0 : ((118490763/1000000:ℝ) ≤ sinh (1367/250:ℝ) ∧ sinh (1367/250:ℝ) ≤ (29622691/250000:ℝ)) ∧
    ((59247491/500000:ℝ) ≤ cosh (1367/250:ℝ) ∧ cosh (1367/250:ℝ) ≤ (14811873/125000:ℝ)) := by
  obtain ⟨a,b⟩ := exp_at_0
  have lo : (4219663/1000000000:ℝ)≤(exp (1367/250:ℝ))⁻¹ := by rw [le_inv_comm₀ (by norm_num) (exp_pos _)]; exact b.trans (by norm_num)
  have hi : (exp (1367/250:ℝ))⁻¹≤(263729/62500000:ℝ) := by rw [inv_le_comm₀ (exp_pos _) (by norm_num)]; exact (by norm_num : (263729/62500000:ℝ)⁻¹≤(118492873/500000:ℝ)).trans a
  rw [sinh_eq,cosh_eq,exp_neg]; exact ⟨⟨by linarith only [a,hi],by linarith only [b,lo]⟩,
    ⟨by linarith only [a,lo],by linarith only [b,hi]⟩⟩
theorem exp_at_1 : (237222851/1000000:ℝ) ≤ exp (5469/1000:ℝ) ∧ exp (5469/1000:ℝ) ≤ (59305713/250000:ℝ) := by
  have e := Real.exp_bound (x:=(5469/16000:ℝ)) (n:=12) (by norm_num) (by decide)
  rw [abs_le] at e
  norm_num [sum_range_succ,Nat.factorial] at e
  have hh : (703748183601/500000000000:ℝ) ≤ exp (5469/16000:ℝ) := by linarith only [e.1]
  have ht : exp (5469/16000:ℝ) ≤ (1407496367203/1000000000000:ℝ) := by linarith only [e.2]
  rw [show (5469/1000:ℝ)=((16:ℕ):ℝ)*(5469/16000:ℝ) by norm_num,exp_nat_mul (5469/16000:ℝ) 16]
  exact ⟨(by norm_num : (237222851/1000000:ℝ)≤ (703748183601/500000000000:ℝ)^16).trans (pow_le_pow_left₀ (by norm_num) hh 16),
    (pow_le_pow_left₀ (exp_pos _).le ht 16).trans (by norm_num)⟩
theorem hyp_at_1 : ((118609317/1000000:ℝ) ≤ sinh (5469/1000:ℝ) ∧ sinh (5469/1000:ℝ) ≤ (118609319/1000000:ℝ)) ∧
    ((118613533/1000000:ℝ) ≤ cosh (5469/1000:ℝ) ∧ cosh (5469/1000:ℝ) ≤ (59306767/500000:ℝ)) := by
  obtain ⟨a,b⟩ := exp_at_1
  have lo : (843089/200000000:ℝ)≤(exp (5469/1000:ℝ))⁻¹ := by rw [le_inv_comm₀ (by norm_num) (exp_pos _)]; exact b.trans (by norm_num)
  have hi : (exp (5469/1000:ℝ))⁻¹≤(2107723/500000000:ℝ) := by rw [inv_le_comm₀ (exp_pos _) (by norm_num)]; exact (by norm_num : (2107723/500000000:ℝ)⁻¹≤(237222851/1000000:ℝ)).trans a
  rw [sinh_eq,cosh_eq,exp_neg]; exact ⟨⟨by linarith only [a,hi],by linarith only [b,lo]⟩,
    ⟨by linarith only [a,lo],by linarith only [b,hi]⟩⟩
theorem exp_at_2 : (57056403/25000:ℝ) ≤ exp (193322993975979/25000000000000:ℝ) ∧ exp (193322993975979/25000000000000:ℝ) ≤ (2282256121/1000000:ℝ) := by
  have e := Real.exp_bound (x:=(193322993975979/400000000000000:ℝ)) (n:=12) (by norm_num) (by decide)
  rw [abs_le] at e
  norm_num [sum_range_succ,Nat.factorial] at e
  have hh : (81071419659/50000000000:ℝ) ≤ exp (193322993975979/400000000000000:ℝ) := by linarith only [e.1]
  have ht : exp (193322993975979/400000000000000:ℝ) ≤ (810714196591/500000000000:ℝ) := by linarith only [e.2]
  rw [show (193322993975979/25000000000000:ℝ)=((16:ℕ):ℝ)*(193322993975979/400000000000000:ℝ) by norm_num,exp_nat_mul (193322993975979/400000000000000:ℝ) 16]
  exact ⟨(by norm_num : (57056403/25000:ℝ)≤ (81071419659/50000000000:ℝ)^16).trans (pow_le_pow_left₀ (by norm_num) hh 16),
    (pow_le_pow_left₀ (exp_pos _).le ht 16).trans (by norm_num)⟩
theorem hyp_at_2 : ((7132049/6250:ℝ) ≤ sinh (193322993975979/25000000000000:ℝ) ∧ sinh (193322993975979/25000000000000:ℝ) ≤ (570563921/500000:ℝ)) ∧
    ((1141128279/1000000:ℝ) ≤ cosh (193322993975979/25000000000000:ℝ) ∧ cosh (193322993975979/25000000000000:ℝ) ≤ (28528207/25000:ℝ)) := by
  obtain ⟨a,b⟩ := exp_at_2
  have lo : (219081/500000000:ℝ)≤(exp (193322993975979/25000000000000:ℝ))⁻¹ := by rw [le_inv_comm₀ (by norm_num) (exp_pos _)]; exact b.trans (by norm_num)
  have hi : (exp (193322993975979/25000000000000:ℝ))⁻¹≤(438163/1000000000:ℝ) := by rw [inv_le_comm₀ (exp_pos _) (by norm_num)]; exact (by norm_num : (438163/1000000000:ℝ)⁻¹≤(57056403/25000:ℝ)).trans a
  rw [sinh_eq,cosh_eq,exp_neg]; exact ⟨⟨by linarith only [a,hi],by linarith only [b,lo]⟩,
    ⟨by linarith only [a,lo],by linarith only [b,hi]⟩⟩
theorem exp_at_3 : (57056403/25000:ℝ) ≤ exp (96661496988673/12500000000000:ℝ) ∧ exp (96661496988673/12500000000000:ℝ) ≤ (2282256121/1000000:ℝ) := by
  have e := Real.exp_bound (x:=(96661496988673/200000000000000:ℝ)) (n:=12) (by norm_num) (by decide)
  rw [abs_le] at e
  norm_num [sum_range_succ,Nat.factorial] at e
  have hh : (810714196593/500000000000:ℝ) ≤ exp (96661496988673/200000000000000:ℝ) := by linarith only [e.1]
  have ht : exp (96661496988673/200000000000000:ℝ) ≤ (405357098297/250000000000:ℝ) := by linarith only [e.2]
  rw [show (96661496988673/12500000000000:ℝ)=((16:ℕ):ℝ)*(96661496988673/200000000000000:ℝ) by norm_num,exp_nat_mul (96661496988673/200000000000000:ℝ) 16]
  exact ⟨(by norm_num : (57056403/25000:ℝ)≤ (810714196593/500000000000:ℝ)^16).trans (pow_le_pow_left₀ (by norm_num) hh 16),
    (pow_le_pow_left₀ (exp_pos _).le ht 16).trans (by norm_num)⟩
theorem hyp_at_3 : ((7132049/6250:ℝ) ≤ sinh (96661496988673/12500000000000:ℝ) ∧ sinh (96661496988673/12500000000000:ℝ) ≤ (570563921/500000:ℝ)) ∧
    ((1141128279/1000000:ℝ) ≤ cosh (96661496988673/12500000000000:ℝ) ∧ cosh (96661496988673/12500000000000:ℝ) ≤ (28528207/25000:ℝ)) := by
  obtain ⟨a,b⟩ := exp_at_3
  have lo : (219081/500000000:ℝ)≤(exp (96661496988673/12500000000000:ℝ))⁻¹ := by rw [le_inv_comm₀ (by norm_num) (exp_pos _)]; exact b.trans (by norm_num)
  have hi : (exp (96661496988673/12500000000000:ℝ))⁻¹≤(438163/1000000000:ℝ) := by rw [inv_le_comm₀ (exp_pos _) (by norm_num)]; exact (by norm_num : (438163/1000000000:ℝ)⁻¹≤(57056403/25000:ℝ)).trans a
  rw [sinh_eq,cosh_eq,exp_neg]; exact ⟨⟨by linarith only [a,hi],by linarith only [b,lo]⟩,
    ⟨by linarith only [a,lo],by linarith only [b,hi]⟩⟩
theorem exp_at_4 : (1142743/500:ℝ) ≤ exp (773433397260153/100000000000000:ℝ) ∧ exp (773433397260153/100000000000000:ℝ) ≤ (2285486001/1000000:ℝ) := by
  have e := Real.exp_bound (x:=(773433397260153/1600000000000000:ℝ)) (n:=12) (by norm_num) (by decide)
  rw [abs_le] at e
  norm_num [sum_range_succ,Nat.factorial] at e
  have hh : (1621571714891/1000000000000:ℝ) ≤ exp (773433397260153/1600000000000000:ℝ) := by linarith only [e.1]
  have ht : exp (773433397260153/1600000000000000:ℝ) ≤ (405392928723/250000000000:ℝ) := by linarith only [e.2]
  rw [show (773433397260153/100000000000000:ℝ)=((16:ℕ):ℝ)*(773433397260153/1600000000000000:ℝ) by norm_num,exp_nat_mul (773433397260153/1600000000000000:ℝ) 16]
  exact ⟨(by norm_num : (1142743/500:ℝ)≤ (1621571714891/1000000000000:ℝ)^16).trans (pow_le_pow_left₀ (by norm_num) hh 16),
    (pow_le_pow_left₀ (exp_pos _).le ht 16).trans (by norm_num)⟩
theorem hyp_at_4 : ((1142742781/1000000:ℝ) ≤ sinh (773433397260153/100000000000000:ℝ) ∧ sinh (773433397260153/100000000000000:ℝ) ≤ (571371391/500000:ℝ)) ∧
    ((571371609/500000:ℝ) ≤ cosh (773433397260153/100000000000000:ℝ) ∧ cosh (773433397260153/100000000000000:ℝ) ≤ (57137161/50000:ℝ)) := by
  obtain ⟨a,b⟩ := exp_at_4
  have lo : (437543/1000000000:ℝ)≤(exp (773433397260153/100000000000000:ℝ))⁻¹ := by rw [le_inv_comm₀ (by norm_num) (exp_pos _)]; exact b.trans (by norm_num)
  have hi : (exp (773433397260153/100000000000000:ℝ))⁻¹≤(54693/125000000:ℝ) := by rw [inv_le_comm₀ (exp_pos _) (by norm_num)]; exact (by norm_num : (54693/125000000:ℝ)⁻¹≤(1142743/500:ℝ)).trans a
  rw [sinh_eq,cosh_eq,exp_neg]; exact ⟨⟨by linarith only [a,hi],by linarith only [b,lo]⟩,
    ⟨by linarith only [a,lo],by linarith only [b,hi]⟩⟩
theorem exp_at_5 : (2285486001/1000000:ℝ) ≤ exp (386716698632811/50000000000000:ℝ) ∧ exp (386716698632811/50000000000000:ℝ) ≤ (1142743001/500000:ℝ) := by
  have e := Real.exp_bound (x:=(386716698632811/800000000000000:ℝ)) (n:=12) (by norm_num) (by decide)
  rw [abs_le] at e
  norm_num [sum_range_succ,Nat.factorial] at e
  have hh : (101348232181/62500000000:ℝ) ≤ exp (386716698632811/800000000000000:ℝ) := by linarith only [e.1]
  have ht : exp (386716698632811/800000000000000:ℝ) ≤ (810785857449/500000000000:ℝ) := by linarith only [e.2]
  rw [show (386716698632811/50000000000000:ℝ)=((16:ℕ):ℝ)*(386716698632811/800000000000000:ℝ) by norm_num,exp_nat_mul (386716698632811/800000000000000:ℝ) 16]
  exact ⟨(by norm_num : (2285486001/1000000:ℝ)≤ (101348232181/62500000000:ℝ)^16).trans (pow_le_pow_left₀ (by norm_num) hh 16),
    (pow_le_pow_left₀ (exp_pos _).le ht 16).trans (by norm_num)⟩
theorem hyp_at_5 : ((1142742781/1000000:ℝ) ≤ sinh (386716698632811/50000000000000:ℝ) ∧ sinh (386716698632811/50000000000000:ℝ) ≤ (1142742783/1000000:ℝ)) ∧
    ((1142743219/1000000:ℝ) ≤ cosh (386716698632811/50000000000000:ℝ) ∧ cosh (386716698632811/50000000000000:ℝ) ≤ (57137161/50000:ℝ)) := by
  obtain ⟨a,b⟩ := exp_at_5
  have lo : (437543/1000000000:ℝ)≤(exp (386716698632811/50000000000000:ℝ))⁻¹ := by rw [le_inv_comm₀ (by norm_num) (exp_pos _)]; exact b.trans (by norm_num)
  have hi : (exp (386716698632811/50000000000000:ℝ))⁻¹≤(54693/125000000:ℝ) := by rw [inv_le_comm₀ (exp_pos _) (by norm_num)]; exact (by norm_num : (54693/125000000:ℝ)⁻¹≤(2285486001/1000000:ℝ)).trans a
  rw [sinh_eq,cosh_eq,exp_neg]; exact ⟨⟨by linarith only [a,hi],by linarith only [b,lo]⟩,
    ⟨by linarith only [a,lo],by linarith only [b,hi]⟩⟩
end C186AI
