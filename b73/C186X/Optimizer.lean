/- SPDX-License-Identifier: Apache-2.0 -/
module
public import C186X.Apex
public import C186X.Tilt

@[expose] public section

namespace C186X
noncomputable def edge (x : ℝ) := J x+14/99*B x
theorem along_edge (t x : ℝ) : pgf t (14/99*t) x=pgf 0 0 x+t*edge x := by
  rw [pgf_affine]; unfold edge; ring
theorem under_edge {b t s x : ℝ} (h : Face b t s) (hB : 0<B x) :
    pgf t s x ≤ pgf 0 0 x+t*edge x ∧ (pgf t s x=pgf 0 0 x+t*edge x ↔ s=14/99*t) := by
  have H := below_rise h
  rw [pgf_affine]; unfold edge
  have a := mul_le_mul_of_nonneg_right H hB.le
  constructor
  · nlinarith
  · constructor
    · intro hs; by_contra! hn
      have := mul_lt_mul_of_pos_right (lt_of_le_of_ne H hn) hB; nlinarith
    · intro hs; rw [hs]; ring
theorem descending_loses {b t s x : ℝ} (h : Face b t s) (ht : headT b<t)
    (hJ : J x<0) (hB : 0<B x) :
    pgf t s x < pgf (headT b) (14/99*headT b) x := by
  have a := mul_lt_mul_of_neg_right ht hJ
  have c := mul_lt_mul_of_pos_right (after_apex h ht) hB
  rw [pgf_affine t s x,pgf_affine (headT b)]; linarith
theorem symmetric_wins {b t s x : ℝ} (h : Face b t s) (hB : 0<B x)
    (hH : edge x<0) : pgf t s x≤pgf 0 0 x ∧ (pgf t s x=pgf 0 0 x ↔ t=0 ∧ s=0) := by
  have hU := under_edge h hB
  have ht := h.1
  have H := mul_nonpos_of_nonneg_of_nonpos ht hH.le
  constructor
  · linarith [hU.1]
  · constructor
    · intro he
      have h0 : t=0 := by
        by_contra! hh; have := mul_neg_of_pos_of_neg (lt_of_le_of_ne ht (Ne.symm hh)) hH
        linarith [hU.1]
      have hs := hU.2.mp (by simpa only [h0,zero_mul,add_zero] using he)
      exact ⟨h0,by rw [h0] at hs; linarith⟩
    · rintro ⟨rfl,rfl⟩; rfl
theorem skew_wins {b t s x : ℝ} (h : Face b t s) (hJ : J x<0) (hB : 0<B x)
    (hH : 0<edge x) :
    pgf t s x≤pgf (headT b) (14/99*headT b) x ∧
    (pgf t s x=pgf (headT b) (14/99*headT b) x ↔ t=headT b ∧ s=14/99*headT b) := by
  by_cases ht : headT b<t
  · have hh := descending_loses h ht hJ hB
    exact ⟨hh.le,⟨fun he => False.elim (hh.ne he),fun h0 => False.elim (ht.ne h0.1.symm)⟩⟩
  · have hT : t≤headT b := le_of_not_gt ht
    have H := under_edge h hB
    have A := mul_le_mul_of_nonneg_right hT hH.le
    rw [along_edge]
    refine ⟨by linarith [H.1],?_,?_⟩
    · intro he
      have eq : t=headT b := by
        by_contra! hn; have := mul_lt_mul_of_pos_right (lt_of_le_of_ne hT hn) hH; linarith [H.1]
      subst t; exact ⟨rfl,H.2.mp he⟩
    · rintro ⟨rfl,rfl⟩; exact along_edge _ _
theorem tie_edge {b t s x : ℝ} (h : Face b t s) (hJ : J x<0) (hB : 0<B x)
    (hH : edge x=0) :
    pgf t s x≤pgf 0 0 x ∧ (pgf t s x=pgf 0 0 x ↔ t≤headT b ∧ s=14/99*t) := by
  have H := under_edge h hB; rw [hH,mul_zero,add_zero] at H
  refine ⟨H.1,?_,fun p => H.2.mpr p.2⟩
  intro he; refine ⟨?_,H.2.mp he⟩
  by_contra! ht; have A := descending_loses h ht hJ hB
  rw [along_edge,hH,mul_zero,add_zero,he] at A; exact lt_irrefl _ A
theorem edge_signs {x : ℝ} (h1 : x<1) :
    (0<edge x ↔ P x<0) ∧ (edge x<0 ↔ 0<P x) ∧ (edge x=0 ↔ P x=0) := by
  have hp : 0<(1-x)^6/2475 := by
    have : 0<1-x := by linarith
    positivity
  rw [edge,edge_factor]; constructor
  · constructor <;> intro h
    · by_contra! hn; linarith [mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hp.le) hn]
    · exact mul_pos_of_neg_of_neg (neg_neg_of_pos hp) h
  · constructor
    · constructor <;> intro h
      · by_contra! hn; linarith [mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hp.le) hn]
      · exact mul_neg_of_neg_of_pos (neg_neg_of_pos hp) h
    · simp [hp.ne']
end C186X
