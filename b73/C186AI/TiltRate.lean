/- SPDX-License-Identifier: Apache-2.0 -/
module
public import C186AI.RootBracket
public import C186AI.CompactScaling

@[expose] public section
noncomputable section
namespace C186AI
open C186AG C186AH Real Set Filter
open scoped Topology
theorem lo_lt_hi : lo<hi := by norm_num [lo,hi]
theorem L_continuous : Continuous L := by unfold L; fun_prop
theorem inverse_bound {s t : ℝ} (hs : s∈Icc lo hi) (ht : t∈Icc lo hi) :
    100*|t-s|≤|L t-L s| := by
  have go (u v : ℝ) (hle : lo≤u) (hge : v≤hi) (hu : u<v) :
      100*|v-u|≤|L v-L u| := by
    obtain ⟨d,hd,D⟩ := exists_deriv_eq_slope L hu L_continuous.continuousOn
      (fun z _ => (L_has_deriv z).differentiableAt.differentiableWithinAt)
    rw [(L_has_deriv d).deriv] at D
    have h := derivative_lower d ⟨hle.trans hd.1.le,hd.2.le.trans hge⟩
    have q := (lt_div_iff₀ (sub_pos.mpr hu)).mp (h.trans_eq D)
    rw [abs_of_pos (sub_pos.mpr hu)]; exact q.le.trans (le_abs_self _)
  rcases lt_trichotomy s t with v|v|v
  · exact go _ _ hs.1 ht.2 v
  · rw [v]; simp
  · rw [abs_sub_comm t s,abs_sub_comm (L t) (L s)]; exact go _ _ ht.1 hs.2 v
theorem simple_root : ∃! τ : ℝ, τ∈Ioo lo hi ∧ L τ=0 := by
  have l : L lo<0 := by linarith only [low_sign]
  have h : 0<L hi := by linarith only [high_sign]
  obtain ⟨τ,hτ,e⟩ := intermediate_value_Icc lo_lt_hi.le L_continuous.continuousOn (show 0∈Icc (L lo) (L hi) from ⟨l.le,h.le⟩)
  refine ⟨τ,⟨⟨lt_of_le_of_ne hτ.1 (by rintro rfl; linarith),lt_of_le_of_ne hτ.2 (by rintro rfl; linarith)⟩,e⟩,?_⟩
  intro v xv
  have g := inverse_bound hτ (Ioo_subset_Icc_self xv.1)
  rw [e,xv.2,sub_zero,abs_zero] at g
  have zz := abs_nonneg (v-τ)
  exact sub_eq_zero.mp (abs_eq_zero.mp (by linarith))
def tau : ℝ := simple_root.exists.choose
theorem tau_spec : tau∈Ioo lo hi ∧ L tau=0 := simple_root.exists.choose_spec
theorem bracket_of_tilt (p : Width) {x : ℝ} (hx : 0<x) (h1 : x<1) (hr : p.Hpol.eval x=0)
    (hl : scaled p lo<0) (hh : 0<scaled p hi) : -p.J*log x∈Ioo lo hi := by
  obtain ⟨z,zp,z1,zr,_,zl,zh⟩ := p.unique_tilt
  have ex : z=x := by
    rcases lt_trichotomy x z with h|h|h
    · linarith only [zl x hx h,hr]
    · exact h.symm
    · linarith only [zh x h h1,hr]
  subst z
  have xp (t : ℝ) : 0<xj p t := exp_pos _
  have xh (t : ℝ) (ht : 0<t) : xj p t<1 := Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_neg_of_pos ht) p.jpos)
  have ll : p.Hpol.eval (xj p lo)<0 := by unfold scaled at hl; exact neg_of_div_neg_left (neg_of_mul_neg_right hl p.jpos.le) (pow_pos (xp lo) _).le
  have rh : 0<p.Hpol.eval (xj p hi) := by unfold scaled at hh; exact (div_pos_iff_of_pos_right (pow_pos (xp hi) _)).mp (pos_of_mul_pos_right hh p.jpos.le)
  have l : x<xj p lo := by
    rcases lt_trichotomy x (xj p lo) with h|h|h
    · exact h
    · rw [←h,hr] at ll; exact False.elim (lt_irrefl _ ll)
    · linarith only [zl _ (xp lo) h,ll]
  have u : xj p hi<x := by
    rcases lt_trichotomy (xj p hi) x with h|h|h
    · exact h
    · rw [h,hr] at rh; exact False.elim (lt_irrefl _ rh)
    · linarith only [zh _ h (xh hi (by norm_num [hi])),rh]
  have a := log_lt_log hx l; have b := log_lt_log (xp hi) u
  simp only [xj,log_exp] at a b
  constructor
  · linarith only [(lt_div_iff₀ p.jpos).mp a]
  · linarith only [(div_lt_iff₀ p.jpos).mp b]
theorem tilt_rate : ∃ C J₀ : ℝ, 0≤C ∧ ∀ (p : Width), J₀≤p.J →
    ∀ x : ℝ, 0<x → x<1 → p.Hpol.eval x=0 → |-p.J*log x-tau|≤C/p.J := by
  obtain ⟨C,hC,H⟩ := compact_scaling (Icc lo hi) isCompact_Icc
  refine ⟨C,100*C+1,hC,?_⟩
  intro p hj x hx h1 hr
  have small : C/p.J<1/100 := (div_lt_iff₀ p.jpos).mpr (by linarith)
  have l := (abs_le.mp (H lo (left_mem_Icc.mpr lo_lt_hi.le) p)).2
  have u := (abs_le.mp (H hi (right_mem_Icc.mpr lo_lt_hi.le) p)).1
  have mem := bracket_of_tilt p hx h1 hr (by linarith only [l,small,low_sign]) (by linarith only [u,small,high_sign])
  set t := -p.J*log x
  have e : xj p t=x := by
    unfold xj t; rw [show -(-p.J*log x)/p.J=log x by field_simp [p.jpos.ne'],exp_log hx]
  have z : scaled p t=0 := by simp [scaled,e,hr]
  have D := inverse_bound (Ioo_subset_Icc_self tau_spec.1) (Ioo_subset_Icc_self mem)
  have E := H t (Ioo_subset_Icc_self mem) p
  rw [tau_spec.2,sub_zero] at D; rw [z,zero_sub,abs_neg] at E
  change |t-tau|≤_; linarith only [D,E,abs_nonneg (t-tau)]
end C186AI
