/- SPDX-License-Identifier: Apache-2.0 -/
module
public import C186T.Cut
public import C186T.Stationary
public import Mathlib.Analysis.Subadditive
public import C186L.Exponent

@[expose] public section


noncomputable section
namespace C186T
open Finset C186L C186B C186F U8V Filter
open scoped Topology

theorem K_local (n : ℕ) (t : ℝ) : Local n (K n t) := by
  intro xs tail hs
  unfold K
  congr 2
  apply box_congr; intro i hi
  simp [hop,List.getElem?_append_left (lt_of_lt_of_le hi hs)]

private theorem avg_mono {P : Mark→ℝ} (hP : law P) (a b : ℝ) (n : ℕ)
    {f g : List ℝ→ℝ} (H : ∀xs,f xs≤g xs) : avg P a b n f ≤ avg P a b n g := by
  apply offset_mono hP.1
  intro c i
  exact iid_mono _ hP.1 n _ _ (fun cs _ => H _)

private theorem avg_add (P : Mark→ℝ) (a b : ℝ) (n : ℕ) (f g : List ℝ→ℝ) :
    avg P a b n (fun xs => f xs+g xs)=avg P a b n f+avg P a b n g := by
  simp only [avg,offsetAvg,W,iid_add,sum_add_distrib,mul_add]

private theorem avg_const {Q : Cube 12→ℝ} (hQ : law Q) {r : ℝ} (h0 : 0≤r) (h1 : r≤1)
    (a b : ℝ) (n : ℕ) (v : ℝ) : avg (cycleP Q r) a b n (fun _ => v)=v := by
  simp only [avg,W,iid_const _ (cycle_law hQ h0 h1).2,offset_const hQ h0 h1]

/-- An O(1) surface error for the actual expectation and all n,m, including
an energy equal to a finite-volume singular value. -/
theorem expected_cut {Q : Cube 12→ℝ} (hQ : law Q) {r : ℝ} (h0 : 0≤r) (h1 : r≤1)
    (a b : ℝ) (m n : ℕ) {t : ℝ} (ht : 0≤t) :
    expCount Q r a b (m+n) t ≤ expCount Q r a b m t+expCount Q r a b n t+1 := by
  let P := cycleP Q r
  have hp := cycle_law hQ h0 h1
  change avg P a b (m+n) (K (m+n) t)≤avg P a b m (K m t)+avg P a b n (K n t)+1
  have H := avg_mono hp a b (m+n) (count_cut m n ht)
  change _ ≤ avg P a b (m+n) (fun xs => (K m t xs+K n t (xs.drop m))+1) at H
  rw [avg_add,avg_add,avg_extend hp a b (K_local m t),shift_window hp a b (K_local n t),
    avg_const hQ h0 h1] at H
  exact H

theorem expected_nonneg {Q : Cube 12→ℝ} (hQ : law Q) {r : ℝ} (h0 : 0≤r) (h1 : r≤1)
    (a b : ℝ) (n : ℕ) (t : ℝ) : 0≤expCount Q r a b n t := by
  have H := avg_mono (cycle_law hQ h0 h1) a b n
    (f:=fun _ => 0) (g:=K n t) (fun _ => Nat.cast_nonneg _)
  rw [avg_const hQ h0 h1] at H
  exact H

/-- Canonical expected IDOS per cell, defined by the Fekete infimum with
one boundary level correction. The formula is used at nonnegative energy. -/
def expectedIDS (Q : Cube 12→ℝ) (r a b t : ℝ) :=
  sInf ((fun n : ℕ => (expCount Q r a b n t+1)/n) '' Set.Ici 1)

theorem fixed_energy_limit {Q : Cube 12→ℝ} (hQ : law Q) {r : ℝ} (h0 : 0≤r) (h1 : r≤1)
    (a b : ℝ) {t : ℝ} (ht : 0≤t) :
    Tendsto (fun n => density Q r a b n t) atTop (𝓝 (expectedIDS Q r a b t)) := by
  let u := fun n : ℕ => expCount Q r a b n t+1
  have h : Subadditive u := by
    intro m n; dsimp [u]; linarith only [expected_cut hQ h0 h1 a b m n ht]
  have hb : BddBelow (Set.range fun n : ℕ => u n/n) := by
    refine ⟨0,?_⟩; rintro _ ⟨n,rfl⟩
    exact div_nonneg (by dsimp [u]; linarith only [expected_nonneg hQ h0 h1 a b n t]) (Nat.cast_nonneg n)
  have lim := h.tendsto_lim hb
  have inv : Tendsto (fun n : ℕ => (1:ℝ)/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have res := lim.sub inv
  rw [sub_zero,Subadditive.lim] at res
  apply res.congr
  intro n
  change (expCount Q r a b n t+1)/n-1/n=expCount Q r a b n t/n
  ring

/-- With z≤1, the logarithmic exponent of the actual expected thermodynamic
IDOS is z. No pointwise thermodynamic convergence premise remains. -/
theorem expected_exponent {Q : Cube 12→ℝ} {δ r a b : ℝ}
    (hd : 0<δ) (hQ : primaryLaw δ Q) (ha : 0<a) (hab : a<b)
    (h0 : 0≤r) (h1 : r≤1) (sub : cycleRoot Q r a b≤1) :
    Tendsto (fun T : ℝ => -Real.log (expectedIDS Q r a b (Real.exp (-T)))/T)
      atTop (𝓝 (cycleRoot Q r a b)) :=
  exponent_of_box_limit hd hQ ha hab h0 h1 sub _ <|
    Filter.Eventually.of_forall (fun _ => fixed_energy_limit hQ.1.1 h0 h1 a b (Real.exp_pos _).le)
end C186T
