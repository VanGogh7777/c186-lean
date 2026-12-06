/- SPDX-License-Identifier: Apache-2.0 -/
module
public import C186PellPaper
public import C186CountModel
public import C186AboveCap
public import C186Prop4

@[expose] public section

noncomputable section


namespace C186PellReview
open C186AG C186AI C186PellPaper Filter Set
open scoped Topology

theorem fixed_contrast_scaling {a b : ℝ} (ha : 0 < a) (hb : a < b)
    (w : ℕ → Width) (g : Tendsto (fun i => (w i).j) atTop atTop) (δ : ℕ → ℝ)
    (hd : ∀ i, 0 < δ i) (hc : ∀ i, δ i < (w i).cap) :
    ∃ τ : ℝ, (τ ∈ Ioo lo hi ∧ L τ = 0) ∧
      (∀ u : ℝ, u ∈ Ioo lo hi ∧ L u = 0 → u = τ) ∧
      PellOutcome (a := a) (b := b) w δ τ :=
  C186PellPaperProof.fixed_contrast_scaling ha hb w g δ hd hc
end C186PellReview

namespace C186PellReview
open C186AG C186F Finset Polynomial

theorem printedFace_iff (p : Width) {δ t s : ℝ} (hδ : 0 < δ) :
    printedFace p δ t s ↔ p.Face (p.stock / δ) t s := by
  constructor
  · rintro ⟨ht, _, hA, hB, hC, hs, hstock, _⟩
    exact ⟨ht, hA, hB, hC, hs, (le_div_iff₀ hδ).mpr (by rwa [mul_comm])⟩
  · intro H
    have hcap : δ ≤ p.cap := (le_div_iff₀ p.weights.2.1).mpr
      (by simpa only [mul_comm] using (le_div_iff₀ hδ).mp (p.stock_feasible.mp ⟨t, s, H⟩))
    have hmass : 0 ≤ p.massR t :=
      add_nonneg p.weights.2.1.le (mul_nonneg p.hpos.le H.nonneg)
    have hcenter : δ * (1 - p.massR t) ≤ flat p.n p.R :=
      (mul_le_of_le_one_right hδ.le (sub_le_self _ hmass)).trans
        (hcap.trans p.center_room.le)
    have ht : t ≤ 1 - p.c := by
      linarith only [H.down, mul_nonneg p.ratios_pos.1.le (abs_nonneg s)]
    exact ⟨H.nonneg, ht, H.down, H.rise, H.donor, H.endpt,
      (mul_comm _ _).trans_le ((le_div_iff₀ hδ).mp H.stockR), hcenter⟩

theorem first_calibration_regime (p : Width) (δ : ℝ) :
    (∀ q : Cube p.n → ℝ, admissible p.n 5 δ q →
      p.pure q ≤ 2 / (2 : ℝ)^p.n + p.c * δ) ∧
    (0 ≤ δ → δ ≤ p.cap →
      (∃ q : Cube p.n → ℝ, p.Primary δ q) ∧
        sSup (p.pure '' {q : Cube p.n → ℝ | admissible p.n 5 δ q}) =
          2 / (2 : ℝ)^p.n + p.c * δ) ∧
    (p.cap < δ → sSup (p.pure '' {q : Cube p.n → ℝ | admissible p.n 5 δ q}) <
      2 / (2 : ℝ)^p.n + p.c * δ) ∧
    (0 < δ → ∀ q : Cube p.n → ℝ, admissible p.n 5 δ q →
      (p.pure q = 2 / (2 : ℝ)^p.n + p.c * δ ↔
        ∃ t s, printedFace p δ t s ∧ ∀ i ≤ p.n, push q i = p.row δ t s i)) ∧
    (0 < δ → ∀ t s, printedFace p δ t s →
      ∃ q : Cube p.n → ℝ, p.Primary δ q ∧ wordTV q (uniform p.n) = δ ∧
        (∀ i ≤ p.n, push q i = p.row δ t s i) ∧
        (∀ w, q w = p.row δ t s w.card / (p.n.choose w.card : ℝ))) := by
  refine ⟨fun _ h => p.word_bound h, ?_, fun h => p.strict_sup_above_cap h, ?_, ?_⟩
  · intro hδ hcap
    have attainable : ∃ q : Cube p.n → ℝ, p.Primary δ q := by
      rcases hδ.eq_or_lt with e | hpos
      · subst δ
        exact ⟨uniform p.n, p.zero_attains.1, by simpa [mul_zero] using p.zero_attains.2⟩
      · exact (p.saturation_iff_cap hpos).mpr hcap
    obtain ⟨q, hq, he⟩ := attainable
    refine ⟨⟨q, hq, he⟩, IsGreatest.csSup_eq ⟨⟨q, hq, he⟩, ?_⟩⟩
    rintro _ ⟨u, hu, rfl⟩
    exact p.word_bound hu
  · intro hδ q hq
    constructor
    · intro h
      obtain ⟨t, s, H, row⟩ := (p.global_face hδ hq).mp h
      exact ⟨t, s, (printedFace_iff p hδ).mpr H, row⟩
    · rintro ⟨t, s, H, row⟩
      exact (p.global_face hδ hq).mpr ⟨t, s, (printedFace_iff p hδ).mp H, row⟩
  · intro hδ t s H
    have hf := (printedFace_iff p hδ).mp H
    let row := p.row δ t s
    have hrow (i : ℕ) (hi : i ≤ p.n) : push (lift row) i = row i :=
      push_lift row hi
    have hP : p.Primary δ (lift row) := by
      refine ⟨lift_feasible (p.row_law hδ hf), ?_⟩
      rw [p.pure_push, hrow 0 (Nat.zero_le _), hrow p.n le_rfl]
      exact p.row_end δ t s
    refine ⟨lift row, hP, ?_, hrow, fun _ => rfl⟩
    unfold wordTV
    rw [← flat_is_uniform p.n, lift_tv]
    exact p.row_l1 hδ.le hf

theorem unique_secondary_tilt (p : Width) :
    ∃ z : ℝ, 0 < z ∧ z < 1 ∧ p.Hpol.eval z = 0 ∧ rootMultiplicity z p.Hpol = 1 ∧
      (∀ x : ℝ, 0 < x → x < 1 → p.Hpol.eval x = 0 → x = z) ∧
      ∀ δ x t s : ℝ, 0 < δ → δ < p.cap → 0 < x → x < 1 →
        (winningCountRow p δ x t s ↔
          0 ≤ t ∧ t ≤ p.T (p.stock / δ) ∧ s = t / p.B ∧
            (x < z → t = p.T (p.stock / δ)) ∧ (z < x → t = 0)) := by
  obtain ⟨z, hz0, hz1, hz, hsimple, hleft, hright⟩ := p.unique_tilt
  refine ⟨z, hz0, hz1, hz, hsimple, ?_, ?_⟩
  · intro x hx0 hx1 he
    rcases lt_trichotomy x z with h | h | h
    · exact False.elim ((ne_of_gt (hleft x hx0 h)) he)
    · exact h
    · exact False.elim ((ne_of_lt (hright x h hx1)) he)
  · intro δ x t s hδ hcap hx0 hx1
    have hroom : p.rho < p.stock / δ := (lt_div_iff₀ hδ).mpr
      (by simpa only [mul_comm] using (lt_div_iff₀ p.weights.2.1).mp hcap)
    have hT := p.apex_pos hroom
    constructor
    · rintro ⟨q, hq, hw, hrow⟩
      obtain ⟨t', s', hf', hr'⟩ := (p.global_face hδ hq.1).mp hq.2
      obtain ⟨rfl, rfl⟩ := p.row_identifies hδ (fun i hi => (hrow i hi).symm.trans (hr' i hi))
      have win := (p.word_max_equiv hδ hrow).mp hw
      obtain ⟨neg, pos, tie⟩ := p.maxima hroom hf' hx0 hx1
      by_cases hl : x < z
      · obtain ⟨ht, hs⟩ := (pos (hleft x hx0 hl)).mp win
        exact ⟨ht.symm ▸ hT.le, ht.le, hs.trans (congrArg (fun v => v / p.B) ht.symm),
          fun _ => ht, fun hr => (not_lt_of_ge hl.le hr).elim⟩
      by_cases hr : z < x
      · obtain ⟨ht, hs⟩ := (neg (hright x hr hx1)).mp win
        exact ⟨ht.symm ▸ le_rfl, ht.symm ▸ hT.le, by simp [ht, hs],
          fun hl' => (not_lt_of_ge hr.le hl').elim, fun _ => ht⟩
      have he : x = z := le_antisymm (not_lt.mp hr) (not_lt.mp hl)
      obtain ⟨ht, hs⟩ := (tie (he ▸ hz)).mp win
      exact ⟨hf'.nonneg, ht, hs, fun contra => (hl contra).elim, fun contra => (hr contra).elim⟩
    · rintro ⟨ht0, htT, rfl, htLeft, htRight⟩
      have hf := (p.along_iff (b := p.stock / δ)).mpr ⟨ht0, htT⟩
      obtain ⟨q, hq, hp, _, hrow⟩ := p.realize_face hδ hf
      refine ⟨q, ⟨hq, hp⟩, (p.word_max_equiv hδ hrow).mpr ?_, hrow⟩
      obtain ⟨neg, pos, tie⟩ := p.maxima hroom hf hx0 hx1
      rcases lt_trichotomy x z with hl | he | hr
      · exact (pos (hleft x hx0 hl)).mpr ⟨htLeft hl, congrArg (fun v => v / p.B) (htLeft hl)⟩
      · exact (tie (he ▸ hz)).mpr ⟨htT, rfl⟩
      · exact (neg (hright x hr hx1)).mpr ⟨htRight hr, by simp [htRight hr]⟩

end C186PellReview
