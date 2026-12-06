module
public import U8V.V00Base

@[expose] public section

/-! Frozen evidence: Finite spectral coordinate lemma: a subthreshold vector with vanishing entries in every actual low-mode coordinate is zero; exact ≤/> endpoint convention. -/
noncomputable section
open scoped BigOperators
namespace U8V
theorem no_low_coordinates {I : Type*} [Fintype I] (s c : I→ℝ) (t : ℝ) (ht : 0≤t)
    (bound : (∑i,s i^2*c i^2) ≤ t^2*energy c)
    (vanish : ∀i,s i≤t→c i=0) : ∀i,c i=0 := by
  intro j; by_contra hn
  have hj : t<s j := lt_of_not_ge (fun h=>hn (vanish j h))
  have hpos := Finset.sum_pos' (s:=Finset.univ) (f:=fun i=>(s i^2-t^2)*c i^2)
    (by intro i _; by_cases h : s i≤t
        · simp [vanish i h]
        · have h' := lt_of_not_ge h
          apply mul_nonneg _ (sq_nonneg _)
          nlinarith [mul_pos (sub_pos.mpr h') (show 0<s i+t by linarith)])
    ⟨j,Finset.mem_univ j,mul_pos (by nlinarith [mul_pos (sub_pos.mpr hj) (show 0<s j+t by linarith)]) (sq_pos_of_ne_zero hn)⟩
  simp_rw [sub_mul,Finset.sum_sub_distrib,←Finset.mul_sum] at hpos
  unfold energy at bound; linarith
theorem pure_low_energy {I : Type*} [Fintype I] (s c : I→ℝ) (t : ℝ)
    (hs : ∀i,0≤s i) (vanish : ∀i,t<s i→c i=0) :
    (∑i,s i^2*c i^2)≤t^2*energy c := by
  unfold energy; rw [Finset.mul_sum]; apply Finset.sum_le_sum; intro i _
  by_cases h:t<s i
  · simp [vanish i h]
  · apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    exact pow_le_pow_left₀ (hs i) (le_of_not_gt h) _
#print axioms no_low_coordinates
#print axioms pure_low_energy
end U8V
