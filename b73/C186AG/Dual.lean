/- SPDX-License-Identifier: Apache-2.0 -/
module
public import C186AG.Grid

@[expose] public section
namespace C186AG.Width
open Finset C186F
variable (p : Width)
noncomputable def gain (d : ℕ → ℝ) := avg p.n d p.endpoint
noncomputable def negMass (x : ℝ) := (|x|-x)/2
noncomputable def slack (d : ℕ → ℝ) (i : ℕ) := p.u*p.v*negMass (d i)-d i*p.resid i
def Contacts (d : ℕ → ℝ) := ∀ i ≤ p.n,
    (0<d i → p.rad i=p.j ∨ p.rad i=p.j+1 ∨ p.rad i=p.R) ∧
    (d i<0 → p.rad i=0 ∨ p.rad i=p.r)
theorem atom_slack (d : ℕ → ℝ) {i : ℕ} (hi : i≤p.n) : 0≤p.slack d i := by
  obtain ⟨⟨hl,hu⟩,_⟩ := p.residual_grid hi
  unfold slack negMass; rcases le_total 0 (d i) with h|h
  · rw [abs_of_nonneg h]; nlinarith [mul_nonpos_of_nonneg_of_nonpos h hu]
  · rw [abs_of_nonpos h]; nlinarith [mul_nonpos_of_nonpos_of_nonneg h (sub_nonneg.mpr hl)]
theorem residual_pairing {d : ℕ → ℝ} (h : ∀ l ≤ 5, avg p.n d (fun i => ((i:ℝ)-p.R')^l)=0) :
    avg p.n d p.resid=p.den*p.gain d := by
  have h0 := h 0 (by decide); have h2 := h 2 (by decide); have h4 := h 4 (by decide)
  have pair : avg p.n d (fun i => U8X.cert p.u p.v (p.y i)) =
      avg p.n d (fun i => ((i:ℝ)-p.R')^4) -
      p.w*avg p.n d (fun i => ((i:ℝ)-p.R')^2) +
      (p.u*p.v)*avg p.n d (fun i => ((i:ℝ)-p.R')^0) := by
    unfold avg; rw [mul_sum,mul_sum,←sum_sub_distrib,←sum_add_distrib]
    apply sum_congr rfl; intro i _
    simp only; rw [p.rad_sq]; unfold U8X.cert w; ring
  rw [h0,h2,h4] at pair
  calc _ = p.den*p.gain d - avg p.n d (fun i => U8X.cert p.u p.v (p.y i)) := by
              unfold gain avg resid; rw [mul_sum,←sum_sub_distrib]; apply sum_congr rfl; intro i _; ring
       _ = _ := by rw [pair]; ring
theorem gap_identity {d : ℕ → ℝ} (h : ∀ l ≤ 5, avg p.n d (fun i => ((i:ℝ)-p.R')^l)=0) :
    (∑ i ∈ range (p.n+1), p.slack d i) =
      p.den*(p.c*((∑ i ∈ range (p.n+1), |d i|)/2)-p.gain d) := by
  have h0 := h 0 (by decide)
  simp only [avg,pow_zero,mul_one] at h0
  have hp := p.residual_pairing h
  calc _ = p.u*p.v*((∑ i ∈ range (p.n+1), |d i|) - ∑ i ∈ range (p.n+1), d i)/2 -
           avg p.n d p.resid := by
              unfold slack negMass avg; rw [sum_sub_distrib]
              congr 1
              rw [←sum_sub_distrib, mul_sum, div_eq_mul_inv, sum_mul]
              apply sum_congr rfl; intro i _; ring
       _ = _ := by rw [h0,hp,←p.den_c]; ring
theorem contacts_iff {d : ℕ → ℝ} : p.Contacts d ↔ ∀ i ≤ p.n, p.slack d i=0 := by
  constructor
  · intro H i hi; have e := H i hi; have g := p.residual_grid hi
    unfold slack negMass
    rcases lt_trichotomy 0 (d i) with h|h|h
    · rw [abs_of_pos h,g.2.1.mpr (e.1 h)]; ring
    · rw [←h]; norm_num
    · rw [abs_of_neg h,g.2.2.mpr (e.2 h)]; ring
  · intro H i hi; have e := H i hi; unfold slack negMass at e
    obtain ⟨_,g1,g2⟩ := p.residual_grid hi; constructor
    · intro h; apply g1.mp; rw [abs_of_pos h] at e
      exact (mul_eq_zero.mp (show d i*p.resid i=0 by linarith)).resolve_left h.ne'
    · intro h; apply g2.mp; rw [abs_of_neg h] at e
      have hz : d i*(p.resid i+p.u*p.v)=0 := by linarith only [e]
      linarith [(mul_eq_zero.mp hz).resolve_left h.ne]
theorem gain_cap {d : ℕ → ℝ} (h : ∀ l ≤ 5, avg p.n d (fun i => ((i:ℝ)-p.R')^l)=0) :
    p.gain d ≤ p.c*((∑ i ∈ range (p.n+1), |d i|)/2) := by
  have hs := sum_nonneg (s:=range (p.n+1)) (f:=p.slack d)
    (fun i hi => p.atom_slack d (by have := mem_range.mp hi; omega))
  rw [p.gap_identity h] at hs; exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_left p.den_pos).mp hs)
theorem exact_gain {d : ℕ → ℝ} (h : ∀ l ≤ 5, avg p.n d (fun i => ((i:ℝ)-p.R')^l)=0) :
    p.gain d = p.c*((∑ i ∈ range (p.n+1), |d i|)/2) ↔ p.Contacts d := by
  rw [p.contacts_iff]; constructor
  · intro he i hi
    have z := p.gap_identity h; rw [he,sub_self,mul_zero] at z
    exact (sum_eq_zero_iff_of_nonneg (fun j hj => p.atom_slack d (by have := mem_range.mp hj; omega))).mp z i (mem_range.mpr (by omega))
  · intro H; have z := p.gap_identity h
    rw [sum_eq_zero (fun i hi => H i (by have := mem_range.mp hi; omega))] at z
    linarith [(mul_eq_zero.mp z.symm).resolve_left p.den_pos.ne']
end C186AG.Width
