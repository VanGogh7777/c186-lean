/- SPDX-License-Identifier: Apache-2.0 -/
module
public import C186AG.Fewnomial
public import C186AG.Jet
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section
namespace C186AG
open Set Polynomial
theorem positive_from_left (P : ℝ[X]) {x : ℝ} (hx : 0<x) (h0 : 0<P.eval 0)
    (h : ∀ y, 0<y → y≤x → P.eval y≠0) : 0<P.eval x := by
  by_contra! hn
  obtain ⟨z,⟨hz,hzx⟩,e⟩ := intermediate_value_Icc' hx.le P.continuous.continuousOn ⟨hn,h0.le⟩
  have hpos : 0<z := lt_of_le_of_ne hz (by rintro rfl; linarith)
  exact h z hpos hzx e
theorem negative_from_right (P : ℝ[X]) {x : ℝ} (hx : x<1) (h1 : P.eval 1<0)
    (h : ∀ y, x≤y → y<1 → P.eval y≠0) : P.eval x<0 := by
  by_contra! hn
  obtain ⟨z,⟨hxz,hz⟩,e⟩ := intermediate_value_Icc' hx.le P.continuous.continuousOn ⟨h1.le,hn⟩
  have hlt : z<1 := lt_of_le_of_ne hz (by rintro rfl; linarith)
  exact h z hxz hlt e
theorem no_positive {Q : ℝ[X]} (hn : Q≠0) (h : Q.roots.countP (0<·)≤0) {x : ℝ} (hx : 0<x) : Q.eval x≠0 := by
  intro e
  exact (not_lt_of_ge h) (Multiset.countP_pos_of_mem ((mem_roots hn).mpr e) hx)
namespace Width
variable (p : Width)
theorem sides {x : ℝ} (hx : 0<x) (h1 : x<1) : p.Jpol.eval x<0 ∧ 0<p.Dpol.eval x := by
  obtain ⟨Q,he,hneg⟩ := p.factored_edge 0
  have hn : Q≠0 := by rintro rfl; simpa using hneg
  have hp : p.Jpol≠0 := by rw [show p.Jpol=_ from he]; exact mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero _)) hn
  have cnt := spare_roots (m:=0) he hp p.support_bounds.1
  have neg := negative_from_right Q h1 hneg (fun y hy _ => no_positive hn cnt (hx.trans_le hy))
  obtain ⟨D,hD⟩ := p.factored_odd
  have atZero := p.inc_constant 0 1
  change p.Dpol.eval 0=1/2 at atZero
  have hdp : p.Dpol≠0 := by intro eq; rw [eq,eval_zero] at atZero; norm_num at atZero
  have hdn : D≠0 := by rintro rfl; simp [hD] at hdp
  have cd := spare_roots (m:=0) hD hdp p.support_bounds.2.1
  constructor
  · change (p.poly (p.inc 1 0)).eval x<0; rw [he]; simp only [eval_mul,eval_pow,eval_sub,eval_X,eval_C]
    exact mul_neg_of_pos_of_neg ((show Even 6 by decide).pow_pos (sub_ne_zero.mpr h1.ne)) neg
  · apply positive_from_left _ hx (by rw [atZero]; norm_num)
    intro y hyl hy; rw [hD]; simp [sub_ne_zero.mpr (hy.trans_lt h1).ne,no_positive hdn cd hyl]
/-- Interior unit-tilt root is simple and the signs on either side are strict. -/
theorem unique_tilt : ∃ z : ℝ, 0<z ∧ z<1 ∧ p.Hpol.eval z=0 ∧ rootMultiplicity z p.Hpol=1 ∧
    (∀ x : ℝ, 0<x → x<z → 0<p.Hpol.eval x) ∧ (∀ x : ℝ, z<x → x<1 → p.Hpol.eval x<0) := by
  obtain ⟨Q,he,hneg⟩ := p.factored_edge (1/p.B)
  have hb := p.ratios_pos.2.1
  have hp0 : 0<p.Hpol.eval 0 := by rw [p.inc_constant]; positivity
  have hp : p.Hpol≠0 := by intro h; simp [h] at hp0
  have hQ : Q≠0 := by rintro rfl; simp at hneg
  have h0 : 0<Q.eval 0 := by change 0<(p.poly _).eval 0 at hp0; rw [he] at hp0; norm_num at hp0; exact hp0
  obtain ⟨z,⟨hl,hu⟩,e⟩ := intermediate_value_Icc' (zero_le_one : (0:ℝ)≤1)
    Q.continuous.continuousOn ⟨hneg.le,h0.le⟩
  change Q.eval z=0 at e
  have hz : 0<z := lt_of_le_of_ne hl (by rintro rfl; linarith)
  have hz' : z<1 := lt_of_le_of_ne hu (by rintro rfl; linarith)
  have cnt := spare_roots (m:=1) he hp p.support_bounds.2.2
  let pos : Multiset ℝ := Q.roots.filter (0<·)
  have m : z∈pos := Multiset.mem_filter.mpr ⟨(mem_roots hQ).mpr e,hz⟩
  rw [Multiset.countP_eq_card_filter] at cnt
  have card : pos.card=1 := le_antisymm cnt (Multiset.card_pos_iff_exists_mem.mpr ⟨z,m⟩)
  obtain ⟨a,ha⟩ := Multiset.card_eq_one.mp card
  have same : z=a := by simpa [ha] using m
  subst a
  have onlyZ {y : ℝ} (hy : 0<y) (neq : y≠z) : Q.eval y≠0 := by
    intro ey; have hh : y∈pos := Multiset.mem_filter.mpr ⟨(mem_roots hQ).mpr ey,hy⟩
    exact neq (by simpa [ha] using hh)
  have mulf (x : ℝ) : p.Hpol.eval x=(x-1)^6*Q.eval x := by rw [show p.Hpol=(X-Polynomial.C 1)^6*Q from he]; simp
  have multQ : rootMultiplicity z Q=1 := by
    rw [←count_roots,←Multiset.count_filter_of_pos (p:=(0<·)) hz]; change pos.count z=1; simp [ha]
  refine ⟨z,hz,hz',by rw [mulf,e,mul_zero],?_,?_,?_⟩
  · rw [show p.Hpol=(X-Polynomial.C 1)^6*Q from he,rootMultiplicity_mul (he ▸ hp),rootMultiplicity_eq_zero,multQ,zero_add]
    simp [Polynomial.IsRoot,sub_ne_zero.mpr hz'.ne]
  · intro x hx hxz
    rw [mulf]
    exact mul_pos ((show Even 6 by decide).pow_pos (sub_ne_zero.mpr (hxz.trans hz').ne))
        (positive_from_left Q hx h0 (fun y hyl hy => onlyZ hyl (hy.trans_lt hxz).ne))
  · intro x hzx hx
    rw [mulf]; exact mul_neg_of_pos_of_neg ((show Even 6 by decide).pow_pos (sub_ne_zero.mpr hx.ne))
        (negative_from_right Q hx hneg (fun y hy _ => onlyZ (hz.trans (hzx.trans_le hy)) (hzx.trans_le hy).ne'))
end Width
end C186AG
