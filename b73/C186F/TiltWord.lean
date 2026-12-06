/- SPDX-License-Identifier: Apache-2.0 -/
module
public import C186F.WordOptimum

@[expose] public section

namespace C186F
open C186X
def primaryLaw (δ : ℝ) (q : Cube 12 → ℝ) : Prop :=
  admissible 12 5 δ q ∧ pure q = 1/2048+(4/15)*δ
def best (δ x : ℝ) (q : Cube 12 → ℝ) : Prop :=
  primaryLaw δ q ∧ ∀ p, primaryLaw δ p → wordPGF p x ≤ wordPGF q x
theorem winning_iff {δ x t s : ℝ} (hd : 0 < δ) (hc : δ ≤ 125/13824)
    (h : Face ((24/4096)/δ) t s) (hm : ∀ a b, Face ((24/4096)/δ) a b → pgf a b x ≤ pgf t s x)
    {q : Cube 12 → ℝ} (hq : primaryLaw δ q) :
    best δ x q ↔ wordPGF q x = basePGF x + δ*pgf t s x := by
  have upper {p : Cube 12 → ℝ} (hp : primaryLaw δ p) : wordPGF p x ≤ basePGF x+δ*pgf t s x := by
    obtain ⟨a,b,hf,hr⟩ := (word_face hd hp.1).mp hp.2; rw [pgf_as_row hr]
    exact add_le_add_right (mul_le_mul_of_nonneg_left (hm a b hf) hd.le) _
  obtain ⟨v,ha,hp,_,_,hv⟩ := realize_face hd hc h
  constructor
  · intro hh; exact le_antisymm (upper hq) ((hv x) ▸ hh.2 v ⟨ha,hp⟩)
  · intro he; exact ⟨hq, fun p hp => he ▸ upper hp⟩
theorem actual_tilt_switch {δ x t s : ℝ} {q : Cube 12 → ℝ} (hd : 0 < δ) (hc : δ ≤ 125/13824)
    (hx : 0 < x) (h1 : x < 1) (hq : primaryLaw δ q) (hf : Face ((24/4096)/δ) t s)
    (hr : ∀ k ≤ 12, push q k=row δ t s k) :
    (0 < P x → (best δ x q ↔ t=0 ∧ s=0)) ∧
    (P x < 0 → (best δ x q ↔ t=headT ((24/4096)/δ) ∧ s=14/99*headT ((24/4096)/δ))) ∧
    (P x = 0 → (best δ x q ↔ t≤headT ((24/4096)/δ) ∧ s=14/99*t)) := by
  let b := (24/4096)/δ
  have hb : 81/125 ≤ b := (le_div_iff₀ hd).mpr (by linarith)
  have h0 : Face b 0 0 := by simpa using rising_feasible hb (le_refl 0) (head_bounds hb).1
  have hV := rising_feasible hb (head_bounds hb).1 (le_refl _)
  obtain ⟨hJ,hB⟩ := component_signs hx h1
  have canon (u v : ℝ) (hu : Face b u v) (hh : ∀ a c, Face b a c → pgf a c x ≤ pgf u v x) :
      best δ x q ↔ pgf t s x = pgf u v x := by
    rw [winning_iff hd hc hu hh hq,pgf_as_row hr]; simp [hd.ne']
  refine ⟨?_,?_,?_⟩
  · intro hp; have hs := (edge_signs h1).2.1.mpr hp
    exact (canon 0 0 h0 (fun _ _ hc => (symmetric_wins hc hB hs).1)).trans (symmetric_wins hf hB hs).2
  · intro hp; have hs := (edge_signs h1).1.mpr hp
    exact (canon _ _ hV (fun _ _ hc => (skew_wins hc hJ hB hs).1)).trans (skew_wins hf hJ hB hs).2
  · intro hp; have hs := (edge_signs h1).2.2.mpr hp
    exact (canon _ _ h0 (fun _ _ hc => (tie_edge hc hJ hB hs).1)).trans (tie_edge hf hJ hB hs).2
end C186F
