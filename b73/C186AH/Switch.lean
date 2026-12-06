/- SPDX-License-Identifier: Apache-2.0 -/
module
public import C186AH.Tangent
public import C186AH.Continuity
public import C186AH.Vertices
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section
noncomputable section
namespace C186AH
open C186F Set Filter
open scoped Topology
theorem tilt_decreases {W : C186AG.Width} {δ a b : ℝ} {S : Cube W.n → ℝ}
    (hd : 0<δ) (hS : W.Primary δ S) (ha : 0<a) (hb : a<b)
    (hm : ∀ r ∈ Ioo (0:ℝ) 1, deriv (M a b) (root S r a b) ≠ 0) :
    let X := fun s=>tiltX s a b (root S s a b)
    ContinuousOn X (Icc 0 1) ∧ StrictAntiOn X (Icc 0 1) := by
  let Z := fun s=>root S s a b; let X := fun s=>tiltX s a b (Z s)
  have c := root_cont_ret hd hS ha hb
  have cn : Continuous (nu a b) := by unfold nu low high; fun_prop (disch := intro x; positivity)
  have cu : ContinuousOn (fun s=>s*nu a b (Z s)) (Icc 0 1) := continuousOn_id.mul (cn.comp_continuousOn c)
  have cx : ContinuousOn X (Icc 0 1) := by
    unfold X tiltX xof
    exact (continuousOn_const.sub cu).div (continuousOn_const.add cu) (fun r hr =>
      ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hr.1 (nu_range ha hb (root_is hd hS ha hb hr.1 hr.2).1).1.le)))
  have x0 : X 0=1 := by simp [X,tiltX,xof]
  have x1 : X 1<1 := (tilt_range zero_lt_one le_rfl ha hb (root_is hd hS ha hb zero_le_one le_rfl).1).2
  refine ⟨cx,cx.strictAntiOn_of_injOn_Icc zero_le_one (x0 ▸ x1.le) ?_⟩
  have no (u v : ℝ) (hu : 0≤u) (hv : v≤1) (h : u<v) (e : X u=X v) : False := by
    obtain ⟨w,hw,ed⟩ := exists_deriv_eq_zero h (cx.mono (Icc_subset_Icc hu hv)) e
    have f : w∈Ioo (0:ℝ) 1 := ⟨hu.trans_lt hw.1,hw.2.trans_le hv⟩
    exact (tilt_moves hd hS ha hb f.1 f.2 (hm w f)).2 ed
  intro u hu v hv eq; rcases lt_trichotomy u v with h|h|h
  · exact (no u v hu.1 hv.2 h eq).elim
  · exact h
  · exact (no v u hv.1 hu.2 h eq.symm).elim

theorem switch_rule {W : C186AG.Width} {δ a b t x : ℝ} {S V : Cube W.n → ℝ}
    (hd : 0<δ) (ht : 0<t) (HS : W.Primary δ S) (HV : W.Primary δ V)
    (hs : ∀ i≤W.n,push S i=W.row δ 0 0 i) (hv : ∀ i≤W.n,push V i=W.row δ t (t/W.B) i)
    (ha : 0<a) (hb : a<b) (hx : 0<x) (h1x : x<1) (he : W.Hpol.eval x=0)
    (hm : ∀ r ∈ Ioo (0:ℝ) 1, deriv (M a b) (root S r a b) ≠ 0)
    (full : tiltX 1 a b (root S 1 a b)<x) :
    ∃ r ∈ Ioo (0:ℝ) 1, root S r a b=root V r a b ∧
      deriv (fun s=>root S s a b) r≠deriv (fun s=>root V s a b) r ∧
      (∀ s, 0<s → s<r → root S s a b<root V s a b) ∧
      (∀ s, r<s → s≤1 → root V s a b<root S s a b) ∧
      r=xof x/nu a b (root S r a b) := by
  let X := fun s => tiltX s a b (root S s a b)
  obtain ⟨c,strict⟩ := tilt_decreases hd HS ha hb hm
  have x0 : X 0=1 := by simp [X,tiltX,xof]
  have fr : X 1<x := full
  obtain ⟨r,hr,er⟩ := intermediate_value_Icc' zero_le_one c (show x∈Icc (X 1) (X 0) by rw [x0]; exact ⟨fr.le,h1x.le⟩)
  change X r=x at er
  have rr : r∈Ioo (0:ℝ) 1 := ⟨lt_of_le_of_ne hr.1 (by rintro rfl; linarith),lt_of_le_of_ne hr.2 (by rintro rfl; linarith)⟩
  have test := branch_test hd ht HS HV hs hv ha hb hr.1 hr.2
  have meet := test.2.2.mpr (show W.Hpol.eval (X r)=0 by rw [er,he])
  obtain ⟨y,_,_,_,_,lo,hi⟩ := W.unique_tilt
  have yy : y=x := by
    rcases lt_trichotomy x y with h|h|h
    · linarith only [lo x hx h,he]
    · exact h.symm
    · linarith only [hi x h h1x,he]
  subst y
  refine ⟨r,rr,meet,transverse hd ht HS HV hs hv ha hb rr.1 rr.2 meet (hm r rr),?_,?_,?_⟩
  · intro s hs0 hsr; have hs1 := hsr.trans rr.2
    have ex : x<X s := er ▸ strict ⟨hs0.le,hs1.le⟩ hr hsr
    exact (branch_test hd ht HS HV hs hv ha hb hs0.le hs1.le).2.1.mpr
      (hi _ ex (tilt_range hs0 hs1.le ha hb (root_is hd HS ha hb hs0.le hs1.le).1).2)
  · intro s hrs hs1; have hs0 := rr.1.trans hrs
    have ex : X s<x := er ▸ strict hr ⟨hs0.le,hs1⟩ hrs
    exact (branch_test hd ht HS HV hs hv ha hb hs0.le hs1).1.mpr
      (lo _ (tilt_range hs0 hs1 ha hb (root_is hd HS ha hb hs0.le hs1).1).1 ex)
  · let v := nu a b (root S r a b)
    have vp : 0<v := (nu_range ha hb (root_is hd HS ha hb hr.1 hr.2).1).1
    change (1-r*v)/(1+r*v)=x at er
    have e := (div_eq_iff (ne_of_gt (add_pos zero_lt_one (mul_pos rr.1 vp)))).mp er
    apply (eq_div_iff vp.ne').mpr
    unfold xof; apply (eq_div_iff (by linarith : 1+x≠0)).mpr; nlinarith only [e]
end C186AH
