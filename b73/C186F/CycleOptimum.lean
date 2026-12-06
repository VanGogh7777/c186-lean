/- SPDX-License-Identifier: Apache-2.0 -/
module
public import C186F.CycleLaw

@[expose] public section

namespace C186F
open Finset C186X
theorem b0_pos {r l h : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) (hl : 0 < l) (hh : 0 < h) : 0 < b0 r l h := by
  unfold b0; nlinarith [mul_pos (by linarith : 0 < 1+r) hl,mul_nonneg (sub_nonneg.mpr h1) hh.le]
theorem b_ratio {r l h : ℝ} (h0 : 0 < r) (h1 : r ≤ 1) (hl : 0 < h) (hh : h < l) :
    0 < b1 r l h / b0 r l h ∧ b1 r l h / b0 r l h < 1 := by
  have hB := b0_pos h0.le h1 (hl.trans hh) hl
  refine ⟨div_pos ?_ hB,(div_lt_one hB).mpr ?_⟩
  · unfold b1; nlinarith [mul_pos (by linarith : 0 < 1+r) hl,mul_nonneg (sub_nonneg.mpr h1) (hl.trans hh).le]
  · unfold b0 b1; nlinarith [mul_pos h0 (sub_pos.mpr hh)]
theorem physical_transform (q : Cube 12 → ℝ) (r a b z : ℝ) :
    cycleF q r a b z = ((2+Real.exp (a*z)+Real.exp (-b*z))/4)*
      transform q (b0 r (Real.exp (a*z)) (Real.exp (-b*z))) (b1 r (Real.exp (a*z)) (Real.exp (-b*z))) := by
  rw [←refresh_transform]; unfold cycleF mgf cycleP cycleU
  rw [Fintype.sum_prod_type]; unfold transform; rw [mul_sum]
  apply sum_congr rfl; intro w _
  have H (j : Fin 3) : Real.exp ((wordU a b w + padU a b j)*z) =
    (Real.exp (a*z)^(12-w.card)*Real.exp (-b*z)^w.card) * Real.exp (padU a b j*z) := by
    rw [←Real.exp_nat_mul,←Real.exp_nat_mul,←Real.exp_add,←Real.exp_add]; congr 1; unfold wordU; ring
  simp only [H]; norm_num [Fin.sum_univ_three,padP,padU]; ring
theorem physical_pgf (q : Cube 12 → ℝ) {r : ℝ} (a b z : ℝ) (h0 : 0 ≤ r) (h1 : r ≤ 1) :
    let l := Real.exp (a*z); let h := Real.exp (-b*z)
    cycleF q r a b z = ((2+l+h)/4)*(b0 r l h)^12 * wordPGF q (b1 r l h / b0 r l h) := by
  dsimp only; rw [physical_transform,transform_pgf _ _ _ (b0_pos h0 h1 (Real.exp_pos _) (Real.exp_pos _)).ne']
  unfold wordPGF; ring
open Classical in
noncomputable def cycleRoot (p : Cube 12 → ℝ) (r a b : ℝ) :=
  if h : ∃ z, Crossing (cycleF p r a b) z then h.choose else 0
theorem cycleRoot_is {q : Cube 12 → ℝ} {δ a b r : ℝ} (hd : 0<δ) (hq : primaryLaw δ q)
    (ha : 0<a) (hb : a<b) (h0 : 0≤r) (h1 : r≤1) : Crossing (cycleF q r a b) (cycleRoot q r a b) := by
  have hh := (positive_cycle_root hd hq ha hb h0 h1).exists; rw [cycleRoot,dite_eq_left hh]; exact hh.choose_spec
theorem root_extremizers {δ r a b : ℝ} (hd : 0<δ) (hc : δ≤125/13824)
    (ha : 0<a) (hb : a<b) (h0 : 0<r) (h1 : r≤1) :
    ∃ S V : Cube 12 → ℝ, primaryLaw δ S ∧ primaryLaw δ V ∧
      (∀ k ≤ 12, push S k=row δ 0 0 k) ∧
      (∀ k ≤ 12, push V k=row δ (headT ((24/4096)/δ)) (14/99*headT ((24/4096)/δ)) k) ∧
      ∀ q, primaryLaw δ q → min (cycleRoot S r a b) (cycleRoot V r a b) ≤ cycleRoot q r a b := by
  let B := (24/4096)/δ
  have hB : 81/125 ≤ B := (le_div_iff₀ hd).mpr (by linarith)
  have hS : Face B 0 0 := by simpa using rising_feasible hB (le_refl 0) (head_bounds hB).1
  have hV := rising_feasible hB (head_bounds hB).1 (le_refl _)
  obtain ⟨S,sa,su,_,sr,sg⟩ := realize_face hd hc hS
  obtain ⟨V,va,vu,_,vr,vg⟩ := realize_face hd hc hV
  refine ⟨S,V,⟨sa,su⟩,⟨va,vu⟩,sr,vr,?_⟩
  intro q hq; obtain ⟨t,s,hf,hr⟩ := (word_face hd hq.1).mp hq.2
  let z := cycleRoot q r a b
  have hz : Crossing (cycleF q r a b) z := cycleRoot_is hd hq ha hb h0.le h1
  have zs := cycleRoot_is hd (q:=S) ⟨sa,su⟩ ha hb h0.le h1
  have zv := cycleRoot_is hd (q:=V) ⟨va,vu⟩ ha hb h0.le h1
  by_contra! hn
  have ls := zs.2.2 z hz.1 (lt_of_lt_of_le hn (min_le_left _ _))
  have lv := zv.2.2 z hz.1 (lt_of_lt_of_le hn (min_le_right _ _))
  have iz := hz.2.1
  rw [physical_pgf _ _ _ _ h0.le h1,sg] at ls
  rw [physical_pgf _ _ _ _ h0.le h1,vg] at lv
  rw [physical_pgf _ _ _ _ h0.le h1,pgf_as_row hr] at iz
  let l := Real.exp (a*z); let h := Real.exp (-b*z); let x := b1 r l h / b0 r l h
  have hl : h<l := Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_right (by linarith) hz.1)
  have hx := b_ratio h0 h1 (Real.exp_pos _) hl
  have H := tilt_envelope hf hx.1 hx.2
  let f := (2+l+h)/4*(b0 r l h)^12
  have hf0 : 0≤f := by dsimp [f,l,h]; positivity
  change f*(basePGF x+δ*pgf 0 0 x) < 1 at ls
  change f*(basePGF x+δ*pgf (headT B) (14/99*headT B) x) < 1 at lv
  change f*(basePGF x+δ*pgf t s x)=1 at iz
  have reach (v : ℝ) (hv : pgf t s x ≤ v) : 1 ≤ f*(basePGF x+δ*v) := by
    rw [←iz]; exact mul_le_mul_of_nonneg_left (add_le_add_right (mul_le_mul_of_nonneg_left hv hd.le) _) hf0
  rcases le_max_iff.mp H with h|h
  · exact (not_le.mpr ls) (reach _ h)
  · exact (not_le.mpr lv) (reach _ h)
end C186F
