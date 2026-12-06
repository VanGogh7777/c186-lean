/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import C186AG.Regimes
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FunProp

/-!
# The first-regime upper line beyond the cap

The original finite word-law feasible set is compact. Therefore its maximum pure-word
mass lies strictly below the first-regime upper line beyond the saturation cap.
-/

@[expose] public section

namespace C186AG.Width

open C186F Finset Set

private theorem isClosed_wordLaw (n : ℕ) : IsClosed {q : Cube n → ℝ | law q} := by
  have nonneg : IsClosed (⋂ w : Cube n, {q : Cube n → ℝ | 0 ≤ q w}) :=
    isClosed_iInter fun w => isClosed_le continuous_const (continuous_apply w)
  have mass : IsClosed {q : Cube n → ℝ | ∑ w, q w = 1} :=
    isClosed_eq (continuous_finsetSum _ fun w _ => continuous_apply w) continuous_const
  convert nonneg.inter mass using 1
  ext q
  simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, law]

private theorem isClosed_fair (n : ℕ) :
    IsClosed {q : Cube n → ℝ | completeMatch 5 q (uniform n)} := by
  let test (P Z : Cube n) :=
    {q : Cube n → ℝ | prob q P (univ \ Z) = prob (uniform n) P (univ \ Z)}
  have closed (P Z : Cube n) : IsClosed (test P Z) :=
    isClosed_eq (by unfold prob; fun_prop) continuous_const
  have identity : {q : Cube n → ℝ | completeMatch 5 q (uniform n)} =
      ⋂ P : Cube n, ⋂ Z : Cube n, ⋂ _ : Disjoint P Z,
        ⋂ _ : P.card + Z.card ≤ 5, test P Z := by
    ext q
    simp only [mem_ofPred_eq, completeMatch, mem_iInter, test]
  rw [identity]
  exact isClosed_iInter fun P => isClosed_iInter fun Z =>
    isClosed_iInter fun _ => isClosed_iInter fun _ => closed P Z

private theorem isCompact_admissible (n : ℕ) (δ : ℝ) :
    IsCompact {q : Cube n → ℝ | admissible n 5 δ q} := by
  have tv : IsClosed {q : Cube n → ℝ | wordTV q (uniform n) ≤ δ} :=
    isClosed_le (by unfold wordTV; fun_prop) continuous_const
  have closed : IsClosed {q : Cube n → ℝ | admissible n 5 δ q} :=
    (isClosed_wordLaw n).inter ((isClosed_fair n).inter tv)
  refine (isCompact_Icc (a := fun _ : Cube n => (0 : ℝ))
    (b := fun _ : Cube n => (1 : ℝ))).of_isClosed_subset closed ?_
  intro q hq
  constructor
  · exact hq.1.1
  · intro w
    have single : q w ≤ ∑ v, q v :=
      Finset.single_le_sum (fun v _ => hq.1.1 v) (mem_univ w)
    exact single.trans_eq hq.1.2

/-- Beyond the first saturation cap, even the supremum of the pure-word mass is
strictly below the linear upper bound. The feasible competitors are arbitrary
five-wise fair word laws within the word-level TV budget. -/
theorem strict_sup_above_cap (p : Width) {δ : ℝ} (hd : p.cap < δ) :
    sSup (p.pure '' {q : Cube p.n → ℝ | admissible p.n 5 δ q}) <
      2 / (2 : ℝ)^p.n + p.c * δ := by
  have nonempty : {q : Cube p.n → ℝ | admissible p.n 5 δ q}.Nonempty :=
    ⟨uniform p.n, p.zero_attains.1.1, p.zero_attains.1.2.1,
      p.zero_attains.1.2.2.trans (p.cap_pos.trans hd).le⟩
  have continuous_pure : Continuous p.pure := by
    unfold pure
    fun_prop
  obtain ⟨q, hq, max_q⟩ :=
    (isCompact_admissible p.n δ).exists_isMaxOn nonempty continuous_pure.continuousOn
  have greatest : IsGreatest (p.pure '' {q : Cube p.n → ℝ | admissible p.n 5 δ q}) (p.pure q) :=
    ⟨⟨q, hq, rfl⟩, by rintro _ ⟨q', hq', rfl⟩; exact max_q hq'⟩
  rw [greatest.csSup_eq]
  exact p.strict_above_cap hd hq

end C186AG.Width
