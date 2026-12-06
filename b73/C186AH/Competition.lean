/- SPDX-License-Identifier: Apache-2.0 -/
module
public import C186AH.Roots

@[expose] public section
noncomputable section
namespace C186AH
open Finset C186F
variable {W : C186AG.Width}
def low (a z : ℝ) := Real.exp (a*z)
def high (b z : ℝ) := Real.exp (-b*z)
def M (a b z : ℝ) := (low a z+high b z)/((2:ℕ):ℝ)
def nu (a b z : ℝ) := (low a z-high b z)/(low a z+high b z)
def xof (u : ℝ) := (1-u)/(1+u)
def tiltX (r a b z : ℝ) := xof (r*nu a b z)
def amp (n : ℕ) (r a b z : ℝ) := ((2+low a z+high b z)/4)*(b0 r (low a z) (high b z))^n
theorem factor_b (r a b z : ℝ) : b0 r (low a z) (high b z)=M a b z*(1+r*nu a b z) ∧
    b1 r (low a z) (high b z)=M a b z*(1-r*nu a b z) := by
  have h : 0<low a z+high b z := add_pos (Real.exp_pos _) (Real.exp_pos _)
  unfold b0 b1 M nu; constructor <;> field_simp <;> ring
theorem exact_pgf (Q : Cube W.n → ℝ) {r : ℝ} (a b z : ℝ) (h0 : 0≤r) (h1 : r≤1) :
    psi Q r a b z=amp W.n r a b z*W.PGF Q (tiltX r a b z) := by
  rw [physical_pgf Q a b z h0 h1]; change _=amp W.n r a b z*(∑ w,Q w * _ ^ w.card)
  congr 2
  have hh := factor_b r a b z
  have hm : M a b z≠0 := ne_of_gt (half_pos (add_pos (Real.exp_pos _) (Real.exp_pos _)))
  have eq : b1 r (low a z) (high b z)/b0 r (low a z) (high b z)=tiltX r a b z := by
    rw [hh.1,hh.2]; unfold tiltX xof; exact mul_div_mul_left _ _ hm
  simp only [low,high] at eq; rw [eq]
theorem amp_pos (n : ℕ) {r : ℝ} (a b z : ℝ) (h0 : 0≤r) (h1 : r≤1) : 0<amp n r a b z := by
  have h := b0_pos h0 h1 (Real.exp_pos (a*z)) (Real.exp_pos (-b*z))
  unfold amp low high; positivity
theorem nu_range {a b z : ℝ} (ha : 0<a) (hb : a<b) (hz : 0<z) : 0<nu a b z ∧ nu a b z<1 := by
  have e : high b z<low a z := Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_right (by linarith) hz)
  have h := add_pos (Real.exp_pos (a*z)) (Real.exp_pos (-b*z))
  unfold nu; refine ⟨div_pos (sub_pos.mpr e) h,(div_lt_one h).mpr ?_⟩
  change low a z-high b z<low a z+high b z; linarith only [show 0<high b z from Real.exp_pos _]
theorem tilt_range {r a b z : ℝ} (hr : 0<r) (h1 : r≤1) (ha : 0<a) (hb : a<b) (hz : 0<z) :
    0<tiltX r a b z ∧ tiltX r a b z<1 := by
  obtain ⟨p,q⟩ := nu_range ha hb hz; have h := mul_pos hr p
  have h' : r*nu a b z<1 := (mul_le_mul_of_nonneg_right h1 p.le).trans_lt (by simpa using q)
  unfold tiltX xof; exact ⟨div_pos (by linarith) (by linarith),(div_lt_one (by linarith)).mpr (by linarith)⟩
theorem min_iff_pgf {δ r a b : ℝ} {Q : Cube W.n → ℝ} (hd : 0<δ) (hQ : W.Primary δ Q)
    (ha : 0<a) (hb : a<b) (h0 : 0≤r) (h1 : r≤1) :
    (∀ V, W.Primary δ V → root Q r a b ≤ root V r a b) ↔
      W.WordWins δ (tiltX r a b (root Q r a b)) Q := by
  let z := root Q r a b
  have hz := root_is hd hQ ha hb h0 h1
  have hT (V : Cube W.n → ℝ) (hV : W.Primary δ V) : z≤root V r a b ↔
      W.PGF V (tiltX r a b z)≤W.PGF Q (tiltX r a b z) := by
    have he := (root_test hd hV ha hb h0 h1 hz.1).2
    have ee : psi Q r a b z=1 := hz.2.1
    rw [←not_lt,←he,not_lt,←ee,exact_pgf V a b z h0 h1,exact_pgf Q a b z h0 h1]
    exact mul_le_mul_iff_right₀ (amp_pos _ a b z h0 h1)
  exact ⟨fun h V hv => (hT V hv).mp (h V hv),fun h V hv => (hT V hv).mpr (h V hv)⟩
theorem cycle_gap {δ t r a b z : ℝ} {S V : Cube W.n → ℝ}
    (hs : ∀ i≤W.n, push S i=W.row δ 0 0 i) (hv : ∀ i≤W.n, push V i=W.row δ t (t/W.B) i)
    (h0 : 0≤r) (h1 : r≤1) :
    psi V r a b z-psi S r a b z=amp W.n r a b z*δ*t*W.Hpol.eval (tiltX r a b z) := by
  rw [exact_pgf V a b z h0 h1,exact_pgf S a b z h0 h1]
  unfold C186AG.Width.PGF; rw [W.pgf_word hs,W.pgf_word hv]
  have eq := W.score_rise t (tiltX r a b z)
  unfold C186AG.Width.score at eq; rw [eq]; ring
end C186AH
