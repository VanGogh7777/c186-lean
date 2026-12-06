/- SPDX-License-Identifier: Apache-2.0 -/
module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section


namespace C186X
open Finset
variable {ι : Type*} [Fintype ι]
noncomputable def mass (p f : ι → ℝ) : ℝ := ∑ i, p i * f i
noncomputable def oneF : ι → ℝ := fun _ => 1
theorem mass_nonneg {p f : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (hf : ∀ i, 0 ≤ f i) :
    0 ≤ mass p f := Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (hf i)
theorem mass_atom_le {p f : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (hf : ∀ i, 0 ≤ f i) (i : ι) :
    p i*f i ≤ mass p f :=
  Finset.single_le_sum (f := fun j => p j*f j) (fun j _ => mul_nonneg (hp j) (hf j)) (Finset.mem_univ i)
theorem slack_split (p n e c : ι → ℝ) (M W : ℝ)
    (hc : mass p c = mass n c) :
    M * mass n oneF - W*(mass p e - mass n e) =
      mass p (fun i => c i-W*e i) + mass n (fun i => M-(c i-W*e i)) := by
  unfold mass oneF at *
  simp only [mul_one, Finset.mul_sum, mul_sub, Finset.sum_sub_distrib] at *
  have h (v : ι → ℝ) : (∑ i, v i * (W * e i)) = ∑ i, W * (v i * e i) := by
    apply Finset.sum_congr rfl; intro i _; ring
  have k : (∑ i, n i * M) = ∑ i, M * n i := by
    apply Finset.sum_congr rfl; intro i _; ring
  rw [h p,h n,k]; linarith
theorem endpoint_dual {p n e c : ι → ℝ} {M W δ : ℝ}
    (hp : ∀ i, 0 ≤ p i) (hn : ∀ i, 0 ≤ n i) (hM : 0 ≤ M)
    (hb : mass n oneF ≤ δ) (hc : mass p c = mass n c)
    (hg : ∀ i, 0 ≤ c i-W*e i ∧ c i-W*e i ≤ M) :
    W*(mass p e - mass n e) ≤ M*δ := by
  have h := slack_split p n e c M W hc
  have ha := mass_nonneg hp (fun i => (hg i).1)
  have hz := mass_nonneg hn (fun i => sub_nonneg.mpr (hg i).2)
  linarith [mul_le_mul_of_nonneg_left hb hM]
theorem endpoint_contacts {p n e c : ι → ℝ} {M W δ : ℝ}
    (hp : ∀ i, 0 ≤ p i) (hn : ∀ i, 0 ≤ n i) (hM : 0 < M)
    (hb : mass n oneF ≤ δ) (hc : mass p c = mass n c)
    (hg : ∀ i, 0 ≤ c i-W*e i ∧ c i-W*e i ≤ M)
    (he : W*(mass p e-mass n e)=M*δ) :
    mass n oneF=δ ∧ (∀ i, 0<p i → c i-W*e i=0) ∧ (∀ i, 0<n i → c i-W*e i=M) := by
  have h := slack_split p n e c M W hc
  have ha := mass_nonneg hp (fun i => (hg i).1)
  have hz := mass_nonneg hn (fun i => sub_nonneg.mpr (hg i).2)
  have hm : mass n oneF=δ := le_antisymm hb (by
    by_contra! hlt; have hlt' := mul_lt_mul_of_pos_left hlt hM; linarith)
  refine ⟨hm, ?_, ?_⟩
  · intro i hi; apply le_antisymm _ (hg i).1
    by_contra! hx
    have h₁ := mass_atom_le hp (fun j => (hg j).1) i
    have h₂ := mul_pos hi hx; rw [hm,he] at h; linarith
  · intro i hi; apply le_antisymm (hg i).2
    by_contra! hx
    have h₁ := mass_atom_le hn (fun j => sub_nonneg.mpr (hg j).2) i
    have h₂ := mul_pos hi (sub_pos.mpr hx); rw [hm,he] at h; linarith
end C186X
