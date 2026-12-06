module
public import C186AK.FiniteReadout
public import Mathlib.Data.Nat.Choose.Bounds

@[expose] public section

/-! The observed score is bounded by one, yet its second moment is
only O(n⁻⁴) uniformly over every frozen latent n-site block in the
small-retention regime.  This is the critical variance scale in §08. -/
noncomputable section
namespace C186AK
open Finset C186AJ
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
variable {D : Type*} [Fintype D] [DecidableEq D]

theorem flat_layer (s : Finset D) (k : ℕ) :
    layer s k (fun _ => false)=(s.card.choose k:ℝ) := by
  simp [layer,walsh,spin,Finset.card_powersetCard]

theorem coeff_total (s : Finset D) (he : 0<s.card) :
    pairCoeff s.card*(s.card.choose 2:ℝ)+quadCoeff s.card*(s.card.choose 4:ℝ)≤1 := by
  have nc : (s.card:ℝ)≠0 := by exact_mod_cast he.ne'
  have hn : (1:ℝ)≤s.card := by exact_mod_cast he
  have h := quartic_centered s (fun _ => false) he
  rw [quartic,flat_layer,flat_layer] at h
  simp only [blockSum,spin,Bool.false_eq_true,ite_false,Finset.sum_const,nsmul_eq_mul,mul_one,div_self nc,one_pow] at h
  rw [h]
  have lim : 0≤3*(s.card:ℝ)^2-2*(s.card:ℝ) := by nlinarith only [hn,sq_nonneg ((s.card:ℝ)-1)]
  linarith [div_nonneg lim (pow_nonneg (show 0≤(s.card:ℝ) by positivity) 4)]

theorem layer_abs (s : Finset D) (k : ℕ) (x : D→Bool) :
    |layer s k x|≤(s.card.choose k:ℝ) := by
  calc
    _ ≤ ∑ t∈s.powersetCard k,|walsh t x| := Finset.abs_sum_le_sum_abs _ _
    _ = _ := by simp [walsh_abs,Finset.card_powersetCard]

theorem score_bounded {ρ : ℝ} (h0 : 0≤ρ) (h1 : ρ≤1) (s : Finset D) (x : D→Bool) (hs : 0<s.card) :
    |adjusted s ρ x|≤1 := by
  have p := pairCoeff_nonneg s.card
  have q : 0≤quadCoeff s.card := by unfold quadCoeff;positivity
  have t : ρ^2≤1 := pow_le_one₀ h0 h1
  calc
    _ ≤ ρ^2*pairCoeff s.card*(s.card.choose 2:ℝ)+quadCoeff s.card*(s.card.choose 4:ℝ) := by
      unfold adjusted
      refine (abs_add_le _ _).trans ?_
      simp only [abs_mul,abs_of_nonneg (sq_nonneg ρ),abs_of_nonneg p,abs_of_nonneg q]
      exact add_le_add (mul_le_mul_of_nonneg_left (layer_abs s 2 x) (mul_nonneg (sq_nonneg ρ) p))
        (mul_le_mul_of_nonneg_left (layer_abs s 4 x) q)
    _ ≤ pairCoeff s.card*(s.card.choose 2:ℝ)+quadCoeff s.card*(s.card.choose 4:ℝ) := by
      nlinarith only [mul_le_mul_of_nonneg_right t (show 0≤pairCoeff s.card*(s.card.choose 2:ℝ) by positivity)]
    _ ≤ _ := coeff_total s hs

theorem pairCoeff_le {n : ℕ} (h : 0<n) : pairCoeff n ≤ 12/(n:ℝ)^3 := by
  have hp : (0:ℝ)<n := by exact_mod_cast h
  unfold pairCoeff
  split
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [mul_nonneg (by norm_num : (0:ℝ)≤16) (pow_nonneg hp.le 3)]
  · positivity

theorem adjusted_reference_le {ρ : ℝ} (h0 : 0≤ρ) (h1 : ρ≤1) (s : Finset D) (hs : 0<s.card) :
    reference (fun x => adjusted s ρ x^2) ≤ 96/(s.card:ℝ)^4 := by
  let n := s.card
  let N : ℝ := n
  have pos : 0<N := by
    change (0:ℝ)<(s.card:ℝ)
    exact_mod_cast hs
  have ap : 0≤ρ^2*pairCoeff n := mul_nonneg (sq_nonneg _) (pairCoeff_nonneg n)
  have ap' : ρ^2*pairCoeff n≤12/N^3 := calc
    _≤pairCoeff n := by
      have hh : ρ^2≤(1:ℝ) := pow_le_one₀ h0 h1
      simpa using mul_le_mul_of_nonneg_right hh (pairCoeff_nonneg n)
    _≤_ := pairCoeff_le hs
  have c2 : (n.choose 2:ℝ)≤N^2/2 := by
    simpa [N] using (Nat.choose_le_pow_div (α:=ℝ) 2 n)
  have c4 : (n.choose 4:ℝ)≤N^4/24 := by
    simpa [N, Nat.factorial] using (Nat.choose_le_pow_div (α:=ℝ) 4 n)
  rw [adjusted_reference_power]
  change (ρ^2*pairCoeff n)^2*(n.choose 2:ℝ)+(quadCoeff n)^2*(n.choose 4:ℝ)≤96/N^4
  calc
    _ ≤ (12/N^3)^2*(N^2/2)+(24/N^4)^2*(N^4/24) := by
      refine add_le_add ?_ ?_
      · exact mul_le_mul (pow_le_pow_left₀ ap ap' 2) c2 (by positivity) (by positivity)
      · unfold quadCoeff
        exact mul_le_mul_of_nonneg_left c4 (sq_nonneg _)
    _ = _ := by field_simp [pos.ne'];ring

theorem readout_density {ρ : ℝ} (h0 : 0≤ρ) (h1 : ρ≤1) (x y : D→Bool) :
    kernel ρ x y≤(1+ρ)^(Fintype.card D)*kernel 0 (fun _ => false) y := by
  unfold kernel
  calc
    _≤∏ i : D, (1+ρ)*weight 0 false (y i) := by
      apply Finset.prod_le_prod₀ (fun i _ => (site_law h0 h1 (x i)).1 (y i))
      intro i _
      rw [keep_replace ρ,keep_replace 0]
      split <;> nlinarith
    _=_ := by rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ]

theorem adjusted_uniform_second {ρ : ℝ} (h0 : 0≤ρ) (h1 : ρ≤1) (x : D→Bool)
    (hn : 0<Fintype.card D) (small : (1+ρ)^(Fintype.card D)≤2) :
    mean ρ x (fun y=>adjusted univ ρ y^2) ≤ 192/(Fintype.card D:ℝ)^4 := by
  have dom : mean ρ x (fun y => adjusted univ ρ y^2) ≤
      (1+ρ)^(Fintype.card D)*reference (fun y : D→Bool => adjusted univ ρ y^2) := by
    unfold reference mean
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum;intro y _
    simpa [mul_assoc] using mul_le_mul_of_nonneg_right (readout_density h0 h1 x y)
      (sq_nonneg (adjusted univ ρ y))
  have nc : 0≤(1+ρ)^(Fintype.card D) := by positivity
  have ref := adjusted_reference_le h0 h1 (univ : Finset D) (by simpa using hn)
  simp only [Finset.card_univ] at ref
  calc
    _≤_ := dom
    _≤(1+ρ)^(Fintype.card D)*(96/(Fintype.card D:ℝ)^4) := mul_le_mul_of_nonneg_left ref nc
    _≤2*(96/(Fintype.card D:ℝ)^4) := mul_le_mul_of_nonneg_right small (by positivity)
    _=_ := by ring

end C186AK
