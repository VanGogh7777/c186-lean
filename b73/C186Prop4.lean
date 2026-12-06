/- SPDX-License-Identifier: Apache-2.0 -/
module

public import C186AH.QuenchedExponent
public import C186AH.LargeWidth
import C186F.NoiseModes
import C186AH.Vertices

/-!
# Fixed-width spectral root for padded words

The open-box counting limits in Proposition 4 of C186 Pass B2 and the exact
iid limit at zero retention, on the B73 marked renewal model.
-/

@[expose] public section

noncomputable section

namespace C186Prop4

open C186AH C186F C186Q Finset Filter MeasureTheory
open scoped C186AH Topology

/-- The standard outer-measure instance for the marked-sequence measure. -/
theorem markOuterMeasure (W : C186AG.Width) :
    OuterMeasureClass (Measure (ℕ → Mark W.n)) (ℕ → Mark W.n) :=
  Measure.instOuterMeasureClass

/-- The ordered open-box limits, for the equilibrium expected count and for one iid
future mark stream simultaneously over all cutoffs and permitted initial fragments. -/
def CountingExponent {W : C186AG.Width} {Q : Cube W.n → ℝ}
    (hQ : law Q) {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) (a b z : ℝ) : Prop :=
  (∀ E : ℝ, 0 ≤ E →
    Tendsto (fun N => density Q r a b N E) atTop (𝓝 (expectedIDS Q r a b E))) ∧
  Tendsto (fun E : ℝ => Real.log (expectedIDS Q r a b E) / Real.log E) (𝓝[>] 0) (𝓝 z) ∧
  Filter.Eventually (fun ω => ∀ init : List ℝ, init.length ≤ W.n + 1 →
    (∀ E : ℝ, 0 ≤ E →
      Tendsto (fun N : ℕ => (C186B.observedBoxCount (streamHop a b init ω) N E : ℝ) / N)
        atTop (𝓝 (expectedIDS Q r a b E))) ∧
    Tendsto (fun E : ℝ => Real.log (sampleIDS (W := W) a b init ω E) / Real.log E)
      (𝓝[>] 0) (𝓝 z))
    (@MeasureTheory.ae _ _ _ (markOuterMeasure W) (seqLaw (weight_law hQ h0 h1)))

private theorem with_energy_limit {F : ℝ → ℝ} {z : ℝ}
    (h : Tendsto (fun T : ℝ => -Real.log (F (Real.exp (-T))) / T) atTop (𝓝 z)) :
    Tendsto (fun E : ℝ => Real.log (F E) / Real.log E) (𝓝[>] 0) (𝓝 z) := by
  have ht : Tendsto (fun E : ℝ => -Real.log E) (𝓝[>] 0) atTop :=
    tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  apply (h.comp ht).congr'
  filter_upwards [self_mem_nhdsWithin] with E hE
  have hpos : 0 < E := hE
  simp [Real.exp_log hpos, neg_div_neg_eq]

/-- Proposition 4 for a primary law at positive budget, at all admissible fixed widths
and on the closed retention interval. The ratio uses the physical singular energy. -/
private theorem spectral_root_positive_budget {W : C186AG.Width} {Q : Cube W.n → ℝ}
    {δ r a b : ℝ} (hd : 0 < δ) (hQ : W.Primary δ Q) (ha : 0 < a) (hb : a < b)
    (h0 : 0 ≤ r) (h1 : r ≤ 1) :
    (∀ z : ℝ, (0 < z ∧ psi Q r a b z = 1) ↔ z = root Q r a b) ∧
    CountingExponent hQ.1.1 h0 h1 a b (root Q r a b) := by
  have hr := root_is hd hQ ha hb h0 h1
  refine ⟨?_, fun E hE => fixed_energy_limit hQ.1.1 h0 h1 a b hE,
    with_energy_limit (expected_exponent_all hd hQ ha hb h0 h1), ?_⟩
  · intro z
    constructor
    · rintro ⟨hz, hψ⟩
      have ht := root_test hd hQ ha hb h0 h1 hz
      exact le_antisymm (le_of_not_gt ((not_congr ht.2).mp (by rw [hψ]; exact lt_irrefl 1)))
        (le_of_not_gt ((not_congr ht.1).mp (by rw [hψ]; exact lt_irrefl 1)))
    · rintro rfl
      exact ⟨hr.1, hr.2.1⟩
  · filter_upwards [quenched_all hQ.1.1 h0 h1 a b, quenched_exponent hd hQ ha hb h0 h1] with
      ω hω hExp
    intro init hi
    refine ⟨fun E hE => ?_, with_energy_limit (hExp init hi)⟩
    simpa only [sampleDensity, C186T.K, nested_boxes] using hω init hi E hE

private theorem psi_erasure {W : C186AG.Width} {Q : Cube W.n → ℝ}
    (hQ : law Q) (a b z : ℝ) :
    psi Q 0 a b z = ((1 + M a b z) / 2) * (M a b z) ^ W.n := by
  rw [exact_pgf (W := W) Q a b z (le_refl 0) zero_le_one]
  have hg : W.PGF Q (tiltX 0 a b z) = 1 := by
    simp [tiltX, xof, C186AG.Width.PGF, hQ.2]
  rw [hg, mul_one]
  have h0 := (factor_b 0 a b z).1
  simp at h0
  unfold amp
  rw [h0]
  congr 1
  simp only [M, Nat.cast_ofNat]
  ring

private theorem uniform_of_tv_nonpositive {n : ℕ} {Q : Cube n → ℝ}
    (hQ : wordTV Q (uniform n) ≤ 0) : Q = uniform n := by
  have hs : (∑ w, |Q w - uniform n w|) ≤ 0 := by
    unfold wordTV at hQ
    linarith
  have h0 := le_antisymm hs (sum_nonneg fun w _ => abs_nonneg (Q w - uniform n w))
  funext w
  exact sub_eq_zero.mp (abs_eq_zero.mp
    ((sum_eq_zero_iff_of_nonneg fun v _ => abs_nonneg (Q v - uniform n v)).mp
      h0 w (mem_univ w)))

private theorem refreshed_uniform (n : ℕ) (r : ℝ) : refreshed r (uniform n) = uniform n := by
  have hw : completeMatch n (refreshed r (uniform n)) (uniform n) := by
    apply (walsh_iff_patterns _ _).mp
    intro w _
    rw [refresh_diagonal]
    rcases w.eq_empty_or_nonempty with h | h
    · subst w
      simp
    · rw [iid_high_mode w h, mul_zero]
  funext w
  have hcard : w.card + (univ \ w).card ≤ n := by
    rw [card_sdiff_of_subset (subset_univ w), card_univ, Fintype.card_fin,
      Nat.add_sub_of_le (card_le w)]
  have h := hw w (univ \ w) disjoint_sdiff_self_right hcard
  rw [Finset.sdiff_sdiff_eq_self (subset_univ w)] at h
  have hprob (p : Cube n → ℝ) : prob p w w = p w := by
    unfold prob
    rw [sum_eq_single w]
    · simp [event]
    · intro v _ hv
      have hne : ¬(w ⊆ v ∧ v ⊆ w) := fun h => hv (Subset.antisymm h.2 h.1)
      simp [event, hne]
    · simp
  simpa only [hprob] using h

private theorem refreshed_erased {n : ℕ} {Q : Cube n → ℝ} (hQ : law Q) :
    refreshed 0 Q = uniform n := by
  funext w
  simp only [refreshed, fun v => congrFun (zero_channel v) w, ← sum_mul, hQ.2, one_mul]

private theorem seqLaw_congr {A : Type*} [Fintype A] [MeasurableSpace A]
    [MeasurableSingletonClass A] {P R : A → ℝ} (hP : law P) (hR : law R)
    (h : P = R) : seqLaw hP = seqLaw hR := by
  subst R
  rfl

private theorem spectra_congr {W : C186AG.Width} {Q R : Cube W.n → ℝ} {r s a b z : ℝ}
    {hQ : law Q} {hR : law R} {hr0 : 0 ≤ r} {hr1 : r ≤ 1} {hs0 : 0 ≤ s} {hs1 : s ≤ 1}
    (h : weight Q r = weight R s) :
    CountingExponent hQ hr0 hr1 a b z ↔ CountingExponent hR hs0 hs1 a b z := by
  have hcount (N : ℕ) (E : ℝ) :
      expCount (W := W) Q r a b N E = expCount (W := W) R s a b N E := by
    unfold expCount
    rw [h]
  have hD (N : ℕ) (E : ℝ) : density Q r a b N E = density R s a b N E := by
    simp only [density, hcount]
  have hE (E : ℝ) : expectedIDS Q r a b E = expectedIDS R s a b E := by
    simp only [expectedIDS, hcount]
  have hμ := seqLaw_congr (weight_law hQ hr0 hr1) (weight_law hR hs0 hs1) h
  simp only [CountingExponent, hD, hE, hμ]

private theorem spectral_root_core {W : C186AG.Width} {Q : Cube W.n → ℝ} {δ r a b : ℝ}
    (hQ : W.Primary δ Q) (ha : 0 < a) (hb : a < b) (h0 : 0 ≤ r) (h1 : r ≤ 1) :
    (∀ z : ℝ, (0 < z ∧ psi Q r a b z = 1) ↔ z = root Q r a b) ∧
    CountingExponent hQ.1.1 h0 h1 a b (root Q r a b) := by
  by_cases hd : 0 < δ
  · exact spectral_root_positive_budget hd hQ ha hb h0 h1
  have hU := uniform_of_tv_nonpositive (hQ.1.2.2.trans (le_of_not_gt hd))
  have hcap : 0 < W.cap := W.cap_pos
  obtain ⟨_, S, _, hS, _, _, _⟩ :=
    vertices (W := W) (δ := W.cap / 2) (half_pos hcap) (half_lt_self hcap)
  have hwt : weight Q r = weight S 0 := by
    funext c
    simp only [weight, hU, refreshed_uniform W.n r,
      congrFun (refreshed_erased hS.1.1)]
  have hψ : psi Q r a b = psi S 0 a b := by
    unfold psi
    rw [hwt]
  have hroot : root Q r a b = root S 0 a b := by
    unfold root
    rw [hψ]
  obtain ⟨hUnique, hCount⟩ :=
    spectral_root_positive_budget (half_pos hcap) hS ha hb (le_refl 0) zero_le_one
  rw [hroot, hψ]
  exact ⟨hUnique, (spectra_congr hwt).mpr hCount⟩

private theorem exact_erasure {W : C186AG.Width} {Q : Cube W.n → ℝ} {δ a b : ℝ}
    (hQ : W.Primary δ Q) (ha : 0 < a) (hb : a < b) :
    ∃ β : ℝ, (∀ z : ℝ, (0 < z ∧ M a b z = 1) ↔ z = β) ∧
      root Q 0 a b = β := by
  obtain ⟨β, hβ, hlarge, _⟩ := iid_root ha hb
  have hUnique := (spectral_root_core hQ ha hb (le_refl 0) zero_le_one).1
  have hEq : β = root Q 0 a b :=
    (hUnique β).1 ⟨hβ.1, by rw [psi_erasure (W := W) hQ.1.1, hβ.2.1]; norm_num⟩
  refine ⟨β, ?_, hEq.symm⟩
  intro z
  constructor
  · rintro ⟨hz, hM⟩
    rcases lt_trichotomy z β with h | h | h
    · exact ((hβ.2.2 z hz h).ne hM).elim
    · exact h
    · exact ((hlarge z h).ne hM.symm).elim
  · rintro rfl
    exact ⟨hβ.1, hβ.2.1⟩

/-- Proposition 4 for all admissible fixed widths, primary laws and retentions.
At exact erasure the spectral exponent is the positive iid one-site root. -/
theorem spectral_root {W : C186AG.Width} {Q : Cube W.n → ℝ} {δ r a b : ℝ}
    (hQ : W.Primary δ Q) (ha : 0 < a) (hb : a < b) (h0 : 0 ≤ r) (h1 : r ≤ 1) :
    (∀ z : ℝ, (0 < z ∧ psi Q r a b z = 1) ↔ z = root Q r a b) ∧
    CountingExponent hQ.1.1 h0 h1 a b (root Q r a b) ∧
    (r = 0 → ∃ β : ℝ, (∀ z : ℝ, (0 < z ∧ M a b z = 1) ↔ z = β) ∧
      root Q r a b = β) := by
  obtain ⟨hroot, hcount⟩ := spectral_root_core hQ ha hb h0 h1
  refine ⟨hroot, hcount, fun hr => ?_⟩
  subst r
  exact exact_erasure hQ ha hb

end C186Prop4
