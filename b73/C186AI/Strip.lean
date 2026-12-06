/- SPDX-License-Identifier: Apache-2.0 -/
module
public import C186AI.Pairing
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section
noncomputable section
namespace C186AI
open C186AH Real Set
theorem Y_smooth_at (z : ℝ×ℝ) (hz : 0≤z.1) (n : WithTop ℕ∞) :
    ContDiffAt ℝ n (fun v : ℝ×ℝ => Y v.1 v.2) z := by
  have hs : 0<sigma z.1 := by unfold sigma; positivity
  have b : 0<nB (sigma z.1) z.1 := by unfold nB; positivity
  have s0 : 0<1+(1+z.1)^2 := by positivity
  unfold Y hyper
  have sigs : ContDiffAt ℝ n (fun v : ℝ×ℝ => sigma v.1) z := by unfold sigma; fun_prop (disch := positivity)
  have aa : ContDiffAt ℝ n (fun v : ℝ×ℝ => nA (sigma v.1) v.1) z := by unfold nA; fun_prop (disch := positivity)
  have bb : ContDiffAt ℝ n (fun v : ℝ×ℝ => nB (sigma v.1) v.1) z := by unfold nB; fun_prop (disch := positivity)
  have cc : ContDiffAt ℝ n (fun v : ℝ×ℝ => nC (sigma v.1) v.1) z := by unfold nC; fun_prop (disch := positivity)
  have hh : ContDiffAt ℝ n (fun v : ℝ×ℝ => nh v.1) z := by unfold nh; fun_prop (disch := positivity)
  fun_prop (disch := positivity)
def d1 (F : (ℝ×ℝ)→ℝ) (z : ℝ×ℝ) := deriv (fun e => F (e,z.2)) z.1
theorem d1_smooth_at {F : (ℝ×ℝ)→ℝ} {z : ℝ×ℝ} {n : WithTop ℕ∞}
    (hf : ContDiffAt ℝ (n+1) F z) : ContDiffAt ℝ n (d1 F) z := by
  have h : ContDiffAt ℝ (n+1) (Function.uncurry fun (v : ℝ×ℝ) (u : ℝ) => F (u,v.2)) (z,z.1) := by
    change ContDiffAt ℝ (n+1) (fun a : (ℝ×ℝ)×ℝ => F (a.2,a.1.2)) (z,z.1)
    exact hf.comp _ (by fun_prop)
  have g := h.fderiv (g:=fun v : ℝ×ℝ => v.1) (by fun_prop : ContDiffAt ℝ n _ z) le_rfl
  exact g.clm_apply (contDiffAt_const (c:=(1:ℝ)))
theorem horizontal_diff {F : (ℝ×ℝ)→ℝ} {e t : ℝ}
    (hf : ContDiffAt ℝ 1 F (e,t)) : DifferentiableAt ℝ (fun u => F (u,t)) e :=
  (hf.comp e (by fun_prop)).differentiableAt (by decide)
theorem compact_secant {F : (ℝ×ℝ)→ℝ}
    (H : ∀ z : ℝ×ℝ, 0≤z.1 → ContDiffAt ℝ 2 F z) (K : Set ℝ) (hK : IsCompact K) :
    ∃ C : ℝ, 0≤C ∧ ∀ t∈K, ∀ e : ℝ, 0<e → e≤1 →
        |(F (e,t)-F (0,t))/e-d1 F (0,t)|≤C*e := by
  let I := Icc (0:ℝ) 1 ×ˢ K
  have c : IsCompact I := isCompact_Icc.prod hK
  have h (z : ℝ×ℝ) (hz : 0≤z.1) : ContDiffAt ℝ 1 (d1 F) z := d1_smooth_at (H z hz)
  have h2 : ContinuousOn (fun z => |d1 (d1 F) z|) I := by
    intro z hz; exact ((d1_smooth_at (n:=0) (h z hz.1.1)).continuousAt.abs).continuousWithinAt
  obtain ⟨B,hB⟩ := c.bddAbove_image h2
  refine ⟨max B 0, le_max_right ..,?_⟩
  intro t ht e he he1
  have f (u : ℝ) (hu : 0≤u) := horizontal_diff ((H (u,t) hu).of_le (by decide : (1:WithTop ℕ∞)≤2))
  have g (u : ℝ) (hu : 0≤u) := horizontal_diff (h (u,t) hu)
  obtain ⟨u,hu,su⟩ := exists_deriv_eq_slope (fun v => F (v,t)) he
    (fun v hv => (f v hv.1).continuousAt.continuousWithinAt)
    (fun v hv => (f v hv.1.le).differentiableWithinAt)
  obtain ⟨v,hv,sv⟩ := exists_deriv_eq_slope (fun v => d1 F (v,t)) hu.1
    (fun v hv => (g v hv.1).continuousAt.continuousWithinAt)
    (fun v hv => (g v hv.1.le).differentiableWithinAt)
  simp only [sub_zero] at su sv
  change d1 F (u,t)=_ at su
  change d1 (d1 F) (v,t)=_ at sv
  rw [←su,←(eq_div_iff hu.1.ne').mp sv,abs_mul,abs_of_pos hu.1]
  exact mul_le_mul ((hB (mem_image_of_mem _ (show (v,t)∈I from ⟨⟨hv.1.le,hv.2.le.trans (hu.2.le.trans he1)⟩,ht⟩))).trans (le_max_left ..)) hu.2.le hu.1.le (le_max_right ..)
end C186AI
