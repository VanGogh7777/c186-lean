/- SPDX-License-Identifier: Apache-2.0 -/
module
public import C186AG.Crossing

@[expose] public section
namespace C186AG.Width
open Polynomial
variable (p : Width)
noncomputable def score (t s x : ℝ) := (p.poly (p.coords t s)).eval x
theorem score_rise (t x : ℝ) : p.score t (t/p.B) x = p.score 0 0 x+t*p.Hpol.eval x := by
  rw [score,p.tilt_affine,p.edge_eval]; change _=(p.poly (p.coords 0 0)).eval x+_; ring
theorem upper_edge {b t s x : ℝ} (H : p.Face b t s) (hx : 0<x) (h1 : x<1) :
    p.score t s x≤p.score t (t/p.B) x ∧ (p.score t s x=p.score t (t/p.B) x ↔ s=t/p.B) := by
  have hh := (p.sides hx h1).2
  have hs : s≤t/p.B := (le_div_iff₀ p.ratios_pos.2.1).mpr (by
    linarith only [H.rise,mul_le_mul_of_nonneg_left (le_abs_self s) p.ratios_pos.2.1.le])
  unfold score; rw [p.tilt_affine t s x,p.tilt_affine t (t/p.B) x]
  constructor
  · linarith [mul_le_mul_of_nonneg_right hs hh.le]
  · constructor
    · intro e; apply mul_right_cancel₀ hh.ne'; linarith
    · rintro rfl; rfl
theorem beyond_loses {b t s x : ℝ} (H : p.Face b t s) (hx : 0<x) (h1 : x<1) (ht : p.T b<t) :
    p.score t s x < p.score (p.T b) (p.T b/p.B) x := by
  obtain ⟨hj,hd⟩ := p.sides hx h1
  have a := mul_lt_mul_of_neg_right ht hj; have z := mul_lt_mul_of_pos_right (p.after_apex H ht) hd
  unfold score; rw [p.tilt_affine t s x,p.tilt_affine (p.T b) (p.T b/p.B) x]; linarith
theorem tilt_selection {b t s x : ℝ} (H : p.Face b t s) (hx : 0<x) (h1 : x<1) :
    (p.Hpol.eval x<0 → p.score t s x≤p.score 0 0 x ∧
      (p.score t s x=p.score 0 0 x ↔ t=0 ∧ s=0)) ∧
    (0<p.Hpol.eval x → p.score t s x≤p.score (p.T b) (p.T b/p.B) x ∧
      (p.score t s x=p.score (p.T b) (p.T b/p.B) x ↔ t=p.T b ∧ s=p.T b/p.B)) ∧
    (p.Hpol.eval x=0 → p.score t s x≤p.score 0 0 x ∧
      (p.score t s x=p.score 0 0 x ↔ t≤p.T b ∧ s=t/p.B)) := by
  have U := p.upper_edge H hx h1
  have ur := p.score_rise t x
  have vr := p.score_rise (p.T b) x
  refine ⟨?_,?_,?_⟩
  · intro he
    have mt := mul_nonpos_of_nonneg_of_nonpos H.nonneg he.le
    refine ⟨by linarith [U.1],?_,?_⟩
    · intro wt; have h0 : t=0 := by
        by_contra nt; linarith [mul_neg_of_pos_of_neg (lt_of_le_of_ne H.nonneg (Ne.symm nt)) he,U.1]
      have hs := U.2.mp (by rw [ur]; simpa [h0] using wt)
      exact ⟨h0,by simpa [h0] using hs⟩
    · rintro ⟨rfl,rfl⟩; rfl
  · intro he; by_cases tt : p.T b<t
    · have e := p.beyond_loses H hx h1 tt
      exact ⟨e.le,⟨fun a => (e.ne a).elim,fun h => (tt.ne h.1.symm).elim⟩⟩
    · have tt' := le_of_not_gt tt
      have mt := mul_le_mul_of_nonneg_right tt' he.le
      refine ⟨by linarith [U.1],?_,?_⟩
      · intro wt; have h0 : t=p.T b := by
          by_contra nt; linarith [mul_lt_mul_of_pos_right (lt_of_le_of_ne tt' nt) he,U.1]
        exact ⟨h0,by simpa [h0] using U.2.mp (by simpa [h0] using wt)⟩
      · rintro ⟨rfl,hs⟩; rw [hs]
  · intro he; rw [he,mul_zero,add_zero] at ur vr
    refine ⟨U.1.trans_eq ur,?_,fun h => (U.2.mpr h.2).trans ur⟩
    intro wt; refine ⟨?_,U.2.mp (wt.trans ur.symm)⟩
    by_contra! tt; have e := p.beyond_loses H hx h1 tt; rw [wt,vr] at e; exact lt_irrefl _ e
end C186AG.Width
