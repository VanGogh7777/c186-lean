/- SPDX-License-Identifier: Apache-2.0 -/
module
public import C186AH.RealizedSwitch
public import C186AH.TiltLimit

@[expose] public section
noncomputable section
namespace C186AH
open C186F Set Filter
open scoped Topology
theorem each_ret {P : ℕ→ℝ→Prop} (h : ∀ r : ℕ→ℝ, (∀i,r i∈Icc 0 1) → ∀ᶠ i in atTop,P i (r i)) :
    ∀ᶠ i in atTop,∀r∈Icc (0:ℝ) 1,P i r := by
  classical
  let r := fun i => if e : ∃s∈Icc (0:ℝ) 1, ¬P i s then e.choose else 0
  have bound (i : ℕ) : r i ∈ Icc 0 1 := by
    dsimp [r]; split
    next e => exact e.choose_spec.1
    next => exact ⟨le_rfl,zero_le_one⟩
  filter_upwards [h r bound] with i hi
  by_contra! bad
  have ee : ∃s∈Icc (0:ℝ) 1, ¬P i s := bad
  simp only [r,dif_pos ee] at hi
  exact ee.choose_spec.2 hi

theorem fixed_regular {a b : ℝ} (ha : 0<a) (hb : a<b) (w : ℕ→C186AG.Width)
    (g : Tendsto (fun i=>(w i).j) atTop atTop) (δ x : ℕ→ℝ) (S : (i:ℕ)→Cube (w i).n→ℝ)
    (d : ∀i,0<δ i) (hs : ∀i,(w i).Primary (δ i) (S i))
    (xp : ∀i,0<x i) (x1 : ∀i,x i<1) (xr : ∀i,(w i).Hpol.eval (x i)=0) :
    ∀ᶠ i in atTop,(∀r∈Icc (0:ℝ) 1,0<deriv (M a b) (root (S i) r a b)) ∧
      tiltX 1 a b (root (S i) 1 a b)<x i := by
  obtain ⟨β,hβ,hi,der⟩ := iid_root ha hb
  have reg : ∀ᶠ i in atTop,∀r∈Icc (0:ℝ) 1,0<deriv (M a b) (root (S i) r a b) := by
    apply each_ret; intro r hr
    have c : ContDiff ℝ 1 (M a b) := by unfold M low high; fun_prop
    exact ((c.continuous_deriv_one.continuousAt.tendsto).comp
      (uniform_roots ha hb hβ hi w (width_grows w g) δ r S d hs (fun i=>(hr i).1) (fun i=>(hr i).2))).eventually (lt_mem_nhds der)
  have xt : ContinuousAt (tiltX 1 a b) β := by
    have nn : ContinuousAt (nu a b) β := by unfold nu low high; fun_prop (disch := positivity)
    have un : 1+1*nu a b β≠0 := by linarith [(nu_range ha hb hβ.1).1]
    unfold tiltX xof; exact (continuousAt_const.sub (continuousAt_const.mul nn)).div (continuousAt_const.add (continuousAt_const.mul nn)) un
  have b1 := (tilt_range zero_lt_one le_rfl ha hb hβ.1).2
  obtain ⟨v,v1,v2⟩ := exists_between b1
  have lim := xt.tendsto.comp (uniform_roots ha hb hβ hi w (width_grows w g) δ (fun _=>1) S d hs (fun _=>zero_le_one) (fun _=>le_rfl))
  have limx := crossing_tends_one w g x xp x1 xr
  filter_upwards [reg,lim.eventually (gt_mem_nhds v1),limx.eventually (lt_mem_nhds v2)] with i rr lo up
  exact ⟨rr,lo.trans up⟩

theorem fixed_contrast_switch {a b : ℝ} (ha : 0<a) (hb : a<b) (w : ℕ→C186AG.Width)
    (g : Tendsto (fun i=>(w i).j) atTop atTop) (δ : ℕ→ℝ) (d : ∀i,0<δ i) (cap : ∀i,δ i<(w i).cap) :
    ∀ᶠ i in atTop,∃ (S V : Cube (w i).n→ℝ) (HS : (w i).Primary (δ i) S) (HV : (w i).Primary (δ i) V),
      (∀ s ∈ Ioo (0:ℝ) 1, ∀(Q : Cube (w i).n→ℝ) (H : (w i).Primary (δ i) Q),
        min (root S s a b) (root V s a b)≤root Q s a b) ∧
      ∃r∈Ioo (0:ℝ) 1, root S r a b=root V r a b ∧
        deriv (fun s=>root S s a b) r≠deriv (fun s=>root V s a b) r ∧
        (∀s,0<s→s<r→ root S s a b<root V s a b) ∧
        (∀s,r<s→s≤1→ root V s a b<root S s a b) ∧
        ∃x,0<x ∧ x<1 ∧ (w i).Hpol.eval x=0 ∧ r=xof x/nu a b (root S r a b) := by
  classical
  choose S V HS HV sr vr using fun i=>(vertices (W:=w i) (d i) (cap i)).2
  choose x xp x1 xr xd xl xh using fun i=>(w i).unique_tilt
  filter_upwards [fixed_regular ha hb w g δ x S d HS xp x1 xr] with i hi
  obtain ⟨r,hr,eq,dt,l,h,form⟩ := switch_rule (d i) (vertices (W:=w i) (d i) (cap i)).1 (HS i) (HV i) (sr i) (vr i)
    ha hb (xp i) (x1 i) (xr i) (fun s ss => (hi.1 s ⟨ss.1.le,ss.2.le⟩).ne') hi.2
  exact ⟨S i,V i,HS i,HV i,fun s ss Q H=> vertex_floor (d i) (HS i) (HV i) H (sr i) (vr i) ha hb ss.1 ss.2.le,
    r,hr,eq,dt,l,h,x i,xp i,x1 i,xr i,form⟩

theorem threshold_vanishes {a b : ℝ} (ha : 0<a) (hb : a<b) (w : ℕ→C186AG.Width)
    (g : Tendsto (fun i=>(w i).j) atTop atTop) (δ r x : ℕ→ℝ) (S : (i:ℕ)→Cube (w i).n→ℝ)
    (d : ∀i,0<δ i) (hs : ∀i,(w i).Primary (δ i) (S i)) (hr : ∀i,r i∈Icc 0 1)
    (xp : ∀i,0<x i) (x1 : ∀i,x i<1) (xr : ∀i,(w i).Hpol.eval (x i)=0)
    (eq : ∀ᶠ i in atTop,r i=xof (x i)/nu a b (root (S i) (r i) a b)) :
    Tendsto r atTop (𝓝 0) := by
  obtain ⟨β,hβ,hi,der⟩ := iid_root ha hb
  have z := uniform_roots ha hb hβ hi w (width_grows w g) δ r S d hs (fun i=>(hr i).1) (fun i=>(hr i).2)
  have cn : Continuous (nu a b) := by unfold nu low high; fun_prop (disch := intro t; positivity)
  have xx := crossing_tends_one w g x xp x1 xr
  have c1 : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have xx0 := (c1.sub xx).div (c1.add xx) (by norm_num : (1:ℝ)+1≠0)
  have lim := xx0.div (cn.continuousAt.tendsto.comp z) (nu_range ha hb hβ.1).1.ne'
  apply Tendsto.congr' (eq.mono fun i e=>e.symm)
  change Tendsto (fun i=>(1-x i)/(1+x i)/nu a b (root (S i) (r i) a b)) atTop (𝓝 (((1:ℝ)-1)/(1+1)/nu a b β)) at lim
  simpa only [xof,sub_self,zero_div] using lim
end C186AH
