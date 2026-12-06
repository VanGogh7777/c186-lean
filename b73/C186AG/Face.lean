/- SPDX-License-Identifier: Apache-2.0 -/
module
public import C186AG.Stock

@[expose] public section
namespace C186AG.Width
variable (p : Width)
/-- Upper bound b is the actual near-end donor mass divided by the TV budget. -/
structure Face (b t s : ℝ) : Prop where
  nonneg : 0≤t
  down : p.A*|s| ≤ 1-p.c-t
  rise : p.B*|s| ≤ t
  donor : p.C*|s| ≤ p.massR t
  endpt : |s| ≤ p.c
  stockR : p.massR t + p.C*|s| ≤ b
noncomputable def T (b : ℝ) :=
  min (p.B*p.baseS) ((b-p.rho)/(p.h+p.C/p.B))
theorem slope_pos : 0 < p.h+p.C/p.B :=
  add_pos p.hpos (div_pos p.ratios_pos.2.2 p.ratios_pos.2.1)
theorem apex_pos {b : ℝ} (hb : p.rho<b) : 0<p.T b :=
  lt_min (mul_pos p.ratios_pos.2.1 p.hidden_caps.1) (div_pos (sub_pos.mpr hb) p.slope_pos)
theorem along_iff {b t : ℝ} : p.Face b t (t/p.B) ↔ 0≤t ∧ t≤p.T b := by
  have hp := p.ratios_pos
  have hB := hp.2.1; have hA := hp.1; have hC := hp.2.2
  have he := p.cap_identities.1
  have had (t : ℝ) : (p.h+p.C/p.B)*t=p.h*t+p.C*(t/p.B) := by ring
  have hx (t : ℝ) : (p.A+p.B)*(t/p.B)=p.A*(t/p.B)+t := by field_simp
  constructor
  · intro H; refine ⟨H.nonneg,le_min ?_ ?_⟩
    have e := H.down; rw [abs_of_nonneg (div_nonneg H.nonneg hB.le)] at e
    have hh : (p.A+p.B)*(t/p.B) ≤ (p.A+p.B)*p.baseS := by rw [hx,he]; linarith
    have hh' := (mul_le_mul_iff_right₀ (add_pos hA hB)).mp hh
    simpa [mul_comm] using (div_le_iff₀ hB).mp hh'
    have e := H.stockR; rw [abs_of_nonneg (div_nonneg H.nonneg hB.le)] at e
    unfold massR at e; apply (le_div_iff₀ p.slope_pos).mpr
    rw [mul_comm,had]; linarith
  · rintro ⟨ht,hT⟩
    have h1 := hT.trans (min_le_left _ _)
    have h2 := hT.trans (min_le_right _ _)
    have hs : t/p.B ≤ p.baseS := (div_le_iff₀ hB).mpr (by simpa [mul_comm] using h1)
    have e := mul_le_mul_of_nonneg_left hs (add_pos hA hB).le; rw [hx,he] at e
    have f := (le_div_iff₀ p.slope_pos).mp h2; rw [mul_comm,had] at f
    have ht' := div_nonneg ht hB.le
    constructor
    · exact ht
    · rw [abs_of_nonneg ht']; linarith
    · rw [abs_of_nonneg ht']; exact le_of_eq (by field_simp)
    · rw [abs_of_nonneg ht']; unfold massR
      linarith [mul_le_mul_of_nonneg_left hs hC.le,p.hidden_caps.2.2,mul_nonneg p.hpos.le ht]
    · rw [abs_of_nonneg ht']; exact hs.trans p.hidden_caps.2.1.le
    · rw [abs_of_nonneg ht']; unfold massR; linarith
theorem after_apex {b t s : ℝ} (H : p.Face b t s) (ht : p.T b<t) : s<p.T b/p.B := by
  have hp := p.ratios_pos; have hB := hp.2.1; have hA := hp.1; have hC := hp.2.2
  have hd := H.down; have hc := H.stockR; unfold massR at hc
  have e1 := mul_le_mul_of_nonneg_left (le_abs_self s) hA.le
  have e2 := mul_le_mul_of_nonneg_left (le_abs_self s) hC.le
  rcases le_total (p.B*p.baseS) ((b-p.rho)/(p.h+p.C/p.B)) with hh|hh
  · unfold T at *; rw [min_eq_left hh] at ht ⊢
    have he := p.cap_identities.1
    rw [mul_div_cancel_left₀ _ hB.ne']
    apply (mul_lt_mul_iff_right₀ hA).mp
    nlinarith only [he,ht,hd,e1]
  · unfold T at *; rw [min_eq_right hh] at ht ⊢
    let t' := (b-p.rho)/(p.h+p.C/p.B)
    have e : t'*(p.h+p.C/p.B)=b-p.rho := div_mul_cancel₀ _ p.slope_pos.ne'
    have eq : t'*(p.h+p.C/p.B)=p.h*t'+p.C*(t'/p.B) := by ring
    change t'<t at ht; change s<t'/p.B
    rw [eq] at e
    apply (mul_lt_mul_iff_right₀ hC).mp
    linarith [mul_lt_mul_of_pos_left ht p.hpos]
theorem stock_feasible {b : ℝ} : (∃ t s, p.Face b t s) ↔ p.rho≤b := by
  constructor
  · rintro ⟨t,s,H⟩; have e := H.stockR; unfold massR at e
    linarith [mul_nonneg p.hpos.le H.nonneg,mul_nonneg p.ratios_pos.2.2.le (abs_nonneg s)]
  · intro h; refine ⟨0,0,?_⟩; constructor <;> simp [massR] <;>
      first | linarith [p.weights.1.1,p.weights.1.2,p.weights.2.1] | assumption
theorem at_cap {t s : ℝ} (H : p.Face p.rho t s) : t=0 ∧ s=0 := by
  have e := H.stockR; unfold massR at e
  have a := mul_nonneg p.hpos.le H.nonneg
  have b := mul_nonneg p.ratios_pos.2.2.le (abs_nonneg s)
  have et : p.h*t=0 := by linarith
  have es : p.C*|s|=0 := by linarith
  exact ⟨(mul_eq_zero.mp et).resolve_left p.hpos.ne',
         abs_eq_zero.mp ((mul_eq_zero.mp es).resolve_left p.ratios_pos.2.2.ne')⟩
end C186AG.Width
