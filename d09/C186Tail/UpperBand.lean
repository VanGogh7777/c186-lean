module
public import C186Tail.GroupCensus
public import C186Tail.ContactRates

@[expose] public section

/-! The original upper environmental threshold: one true mixed-law
window, the rare eight-site term, and the independent frozen groups
on the complement. All finite parameters are explicit for the limit. -/
noncomputable section
namespace C186Tail
open Classical Finset MeasureTheory C186AT C186Environment C186DenseCost C186Pivot
open scoped ENNReal C186AR C186AS
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3900000

section
variable {b₀ bstar ξ : ℝ} (b0 : 0<b₀) (b1 : b₀<1)
  (bs : bstar∈Set.Icc (0:ℝ) 1) (ξ0 : 0≤ξ)

include bs ξ0 in
/-- The upper-tail finite off-contact term uses complete padded groups.
If a selected color has too few groups to contain the excess its event
is empty, otherwise its Hoeffding exponent has the explicit bound. -/
theorem off_contact_full_scale {D N k g q : ℕ} {a : ℤ} {m : MaskGrid b0 b1 ξ}
    {t s : ℝ} (off : m∉nativeLongMaskEvent b0 b1 D a (4*N)) (D0 : 0<D)
    (g2 : 2≤g) (dist : D≤(g-2)*labelWidth k)
    (hk : k∈scales N) (qt : 0<q) (lt : 0<Real.log t)
    (gap : 0<(labelWidth k:ℝ)/Real.log t-2*(q:ℝ))
    (sp : 0<s) (mean : meshError k q t≤s/8)
    (rem : ((labelCount N k%g:ℕ):ℝ)≤s*(labelCount N k:ℝ)/2) :
    (fillMu b0 b1).real ((oldFill b0 b1 D m)⁻¹'{y | s<badFraction a N k t y})≤
      2*Real.exp (-(s^3*(labelCount N k/g:ℕ)/128)) := by
  let P := fillMu b0 b1 (ξ:=ξ)
  let : IsProbabilityMeasure P := by dsimp [P]; infer_instance
  let F := oldFill b0 b1 D m
  let M := labelCount N k/g
  let X (j : ℕ) (w : FrozenFill b0 b1 ξ) := groupFraction a k g j t (F w)
  let T (c : ℕ) := fullColors N k g c
  let E (c : ℕ) := {w : FrozenFill b0 b1 ξ | s*(M:ℝ)/4 < ∑ j∈T c,X j w}
  have E0 (c : ℕ) : P.real (E c)≤Real.exp (-(s^3*(M:ℝ)/128)) := by
    let R := T c
    have crN : R.card≤M := (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)
    have cr : (R.card:ℝ)≤(M:ℝ) := by exact_mod_cast crN
    by_cases too : (R.card:ℝ)≤s*(M:ℝ)/4
    · have ey : E c=∅ := by
        ext w; constructor
        · intro hw
          have value : ∑ j∈R,X j w≤(R.card:ℝ) := by
            calc
              _ ≤ ∑ _j∈R,(1:ℝ) := Finset.sum_le_sum (fun j _=>by
                unfold X
                rw [←group_response_exact]
                exact (group_response_unit ..).2)
              _ = _ := by simp
          change s*(M:ℝ)/4<∑ j∈R,X j w at hw
          exact (not_lt_of_ge (value.trans too) hw).elim
        · exact False.elim
      rw [ey,measureReal_empty]
      positivity
    have crp : 0<R.card := by
      by_contra! h0
      rw [Nat.eq_zero_of_le_zero h0,Nat.cast_zero] at too
      exact too (by positivity)
    let : Nonempty R := Finset.nonempty_coe_sort.mpr (Finset.card_pos.mp crp)
    let j : R→ℕ := Subtype.val
    have frac : meshError k q t≤(s/4)/2 := by linarith only [mean]
    have sub : E c⊆{w | (s/4)*(Fintype.card R:ℝ)<∑ i : R,X (j i) w} := by
      intro w hw
      change s*(M:ℝ)/4 < ∑ b∈R,X b w at hw
      change (s/4)*(Fintype.card R:ℝ)<∑ i : R,X (j i) w
      rw [Fintype.card_coe]
      rw [show (∑ i : R,X (j i) w)=∑ b∈R,X b w from Finset.sum_attach R (fun b=>X b w)]
      nlinarith only [hw,mul_le_mul_of_nonneg_left cr sp.le]
    have H := frozen_native_color_tail b0 b1 bs ξ0 j Subtype.val_injective off D0 g2 dist
      (fun i=>full_color_fit i.property) (fun i l=>
        ((Finset.mem_filter.mp i.property).2).trans ((Finset.mem_filter.mp l.property).2).symm)
          hk qt lt gap (show 0≤s/4 by positivity) frac
    apply (measureReal_mono (μ:=P) sub (measure_ne_top P _)).trans
    apply H.trans
    apply Real.exp_le_exp.mpr
    rw [Fintype.card_coe]
    have h := mul_le_mul_of_nonneg_right (le_of_lt (lt_of_not_ge too)) (sq_nonneg s)
    nlinarith only [h]
  have into : F⁻¹'{y | s<badFraction a N k t y}⊆E 0∪E 1 := by
    intro w hw
    have hw₁ : s<badFraction a N k t (F w) := hw
    obtain ⟨c,H,ok⟩:=original_many_bad_forces_color (F w) (by omega) sp.le rem hw₁
    have e : c=0∨c=1 := by omega
    rcases e with l|r
    · subst c; exact Or.inl ok
    · subst c; exact Or.inr ok
  calc
    _ ≤ P.real (E 0∪E 1) := measureReal_mono (μ:=P) into (measure_ne_top P _)
    _ ≤ P.real (E 0)+P.real (E 1) := measureReal_union_le _ _
    _ ≤ _ := (add_le_add (E0 0) (E0 1)).trans_eq (by ring)

end

theorem original_one_scale_upper_band {b₀ bstar ξ : ℝ} (b0 : 0<b₀) (b1 : b₀<1)
    (bs : bstar∈Set.Icc (0:ℝ) 1) (ξ1 : 1≤ξ)
    {D N k g q : ℕ} {a : ℤ} {t s v : ℝ} (D0 : 0<D)
    (g2 : 2≤g) (dist : D≤(g-2)*labelWidth k)
    (hk : k∈scales N) (qt : 0<q) (lt : 0<Real.log t)
    (gap : 0<(labelWidth k:ℝ)/Real.log t-2*(q:ℝ))
    (sp : 0<s) (mean : meshError k q t≤s/8)
    (rem : ((labelCount N k%g:ℕ):ℝ)≤s*(labelCount N k:ℝ)/2)
    (vp : 0<v) (base : 3*(labelCount N k:ℝ)/(labelWidth k:ℝ)≤v)
    (fit : 2*v*(meshColors k q).card≤s*(labelCount N k:ℝ)*
      (((labelWidth k:ℝ)/Real.log t-2*(q:ℝ))/(labelWidth k:ℝ))^2) :
    let μ := denseMixedMaterial b0 b1 ξ1 bs
    μ.real {y | s<badFraction a N k t y}≤
      (8*b₀)*contactEnvelope D (4*N) (ξ+3) +
        ((2*bstar+4*b₀)*contactEnvelope D (4*N) ξ)*
          ((meshColors k q).card*(3*(labelCount N k:ℝ)^2*12^4/v^4)) +
            2*Real.exp (-(s^3*(labelCount N k/g:ℕ)/128)) := by
  let ξ0 : 0≤ξ := zero_le_one.trans ξ1
  let μ := denseMixedMaterial b0 b1 ξ1 bs
  let S := {y | s<badFraction a N k t y}
  let A := (8*b₀)*contactEnvelope D (4*N) (ξ+3)
  let B := (2*bstar+4*b₀)*contactEnvelope D (4*N) ξ
  let C := (meshColors k q).card*(3*(labelCount N k:ℝ)^2*12^4/v^4)
  let E := 2*Real.exp (-(s^3*(labelCount N k/g:ℕ)/128))
  have fitS : supportsPad a (4*N) S := by
    unfold S
    rw [full_scale_is_manyBad sp.le]
    exact one_scale_pad_support a N k t s (starts N k) hk
  have rare (π : Measure BinaryLine) [IsProbabilityMeasure π] (fair : C186AJ.FairK π 8) :
      π S≤ENNReal.ofReal C := by
    rw [←ENNReal.ofReal_toReal (measure_ne_top π S)]
    apply ENNReal.ofReal_le_ofReal
    change π.real S≤C
    have hc : (starts N k).card=labelCount N k := by rw [starts_eq_range,Finset.card_range]
    unfold S C
    rw [full_scale_is_manyBad sp.le]
    have h := exact_eight_site_quadratic_label_tail π fair (a:=a) (N:=N) (s:=s)
      (starts N k) qt lt gap vp (hc.symm ▸ base) (hc.symm ▸ fit)
    simpa only [hc] using h
  have short (m : MaskGrid b0 b1 ξ) (off : m∉nativeLongMaskEvent b0 b1 D a (4*N)) :
      fillMu b0 b1 ((oldFill b0 b1 D m)⁻¹'S)≤ENNReal.ofReal E := by
    rw [←ENNReal.ofReal_toReal (measure_ne_top _ _)]
    exact ENNReal.ofReal_le_ofReal (off_contact_full_scale b0 b1 bs ξ0 off D0 g2 dist hk qt lt gap sp mean rem)
  have A0 : 0≤A := by unfold A contactEnvelope; positivity
  have B0 : 0≤B := by have bb := bs.1; unfold B contactEnvelope; positivity
  have C0 : 0≤C := by unfold C; positivity
  have E0 : 0≤E := by unfold E; positivity
  have H := original_environment_cut_bound b0 b1 bs ξ1 fitS (ENNReal.ofReal C) (ENNReal.ofReal E) rare short
  have rB : cutWorldLaw b0 b1 bs ξ0 (Attached.longContact (ξ:=ξ) b0 b1 D a (4*N))≤
      ENNReal.ofReal B := original_long_contact_power b0 b1 ξ1 bs D0 a (4*N)
  have mulBound :
    cutWorldLaw b0 b1 bs ξ0 (Attached.longContact (ξ:=ξ) b0 b1 D a (4*N))*ENNReal.ofReal C≤
      ENNReal.ofReal B*ENNReal.ofReal C := by gcongr
  have J := H.trans (add_le_add (add_le_add
    (original_mismatch_power b0 b1 ξ1 bs D0 a (4*N)) mulBound) le_rfl)
  have f : ENNReal.ofReal A+ENNReal.ofReal B*ENNReal.ofReal C+ENNReal.ofReal E=
    ENNReal.ofReal (A+B*C+E) := by
    rw [←ENNReal.ofReal_mul B0,←ENNReal.ofReal_add A0 (mul_nonneg B0 C0),
      ←ENNReal.ofReal_add (add_nonneg A0 (mul_nonneg B0 C0)) E0]
  change μ S≤ENNReal.ofReal A+ENNReal.ofReal B*ENNReal.ofReal C+ENNReal.ofReal E at J
  rw [f] at J
  have K := ENNReal.toReal_mono ENNReal.ofReal_ne_top J
  rwa [ENNReal.toReal_ofReal (add_nonneg (add_nonneg A0 (mul_nonneg B0 C0)) E0)] at K

end C186Tail
