/- SPDX-License-Identifier: Apache-2.0 -/
module
public import C186AI.CompactScaling
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section
noncomputable section
namespace C186AI
open C186AG C186AH C186F Filter Real Set
open scoped Topology
structure Phase (w : ℕ→Width) where
  δ : ℕ→ℝ
  r : ℕ→ℝ
  Q : (i:ℕ)→Cube (w i).n→ℝ
  budget : ∀ i, 0<δ i
  primary : ∀ i,(w i).Primary (δ i) (Q i)
  retention : ∀ i, r i∈Icc 0 1
structure Material where
  a : ℝ
  b : ℝ
  β : ℝ
  ha : 0<a
  hb : a<b
  cross : C186X.Crossing (M a b) β
  above : ∀ z, β<z → 1<M a b z
  rise : 0<deriv (M a b) β
namespace Material
abbrev m (d : Material) := M d.a d.b
abbrev v (d : Material) := nu d.a d.b
theorem vcont (d : Material) : ContDiff ℝ 2 d.v := by unfold v nu low high; fun_prop (disch := intro t; positivity)
theorem mcont (d : Material) : ContDiff ℝ 2 d.m := by unfold m M low high; fun_prop
theorem mpos (d : Material) (z : ℝ) : 0<d.m z := half_pos (add_pos (exp_pos _) (exp_pos _))
theorem log_jet (d : Material) : HasDerivAt (fun z => log (d.m z)) (deriv d.m d.β) d.β := by
  have h := ((d.mcont.differentiable (by decide) d.β).hasDerivAt.log (d.mpos _).ne')
  simpa only [show d.m d.β=1 from d.cross.2.1,div_one] using h
end Material
namespace Phase
variable {w : ℕ→Width} (P : Phase w) (d : Material)
abbrev q (i : ℕ) := root (P.Q i) (P.r i) d.a d.b
abbrev u (i : ℕ) (z : ℝ) := P.r i*d.v z
abbrev pay (i : ℕ) (z : ℝ) := profile (P.Q i) (P.u d i z)
theorem qlim (g : Tendsto (fun i=>(w i).j) atTop atTop) : Tendsto (P.q d) atTop (𝓝 d.β) :=
  uniform_roots d.ha d.hb d.cross d.above w (width_grows w g) P.δ P.r P.Q P.budget P.primary
    (fun i=>(P.retention i).1) (fun i=>(P.retention i).2)
theorem edit_bound {z : ℕ→ℝ} (hz : Tendsto z atTop (𝓝 d.β)) :
    ∃ ρ : ℝ, 0<ρ ∧ ρ<1 ∧ ∀ᶠ i in atTop, 0≤P.u d i (z i) ∧ P.u d i (z i)≤1 ∧
      (1+P.u d i (z i))/2≤ρ ∧ |P.pay d i (z i)-1|≤12*((w i).n:ℝ)*ρ^(w i).n := by
  let v := d.v d.β
  obtain ⟨vp,v1⟩ := nu_range d.ha d.hb d.cross.1
  let ρ := (3+v)/4
  have rp : 0<ρ := by dsimp [ρ,v]; linarith
  have rh : ρ<1 := by dsimp [ρ,v]; linarith
  refine ⟨ρ,rp,rh,?_⟩
  have h := (d.vcont.continuous.continuousAt.tendsto.comp hz).eventually (gt_mem_nhds (show v<2*ρ-1 by dsimp [ρ,v]; linarith))
  filter_upwards [h,hz.eventually (lt_mem_nhds d.cross.1)] with i hi zi
  obtain ⟨np,nu1⟩ := nu_range d.ha d.hb zi
  have n0 : 0≤P.u d i (z i) := mul_nonneg (P.retention i).1 np.le
  have n1 : P.u d i (z i)≤d.v (z i) := (mul_le_mul_of_nonneg_right (P.retention i).2 np.le).trans_eq (one_mul _)
  have e : (1+P.u d i (z i))/2≤ρ := by dsimp [Function.comp_def] at hi; linarith
  exact ⟨n0,n1.trans nu1.le,e,exponential_edit (P.budget i) (P.primary i) n0 (n1.trans nu1.le) e⟩
theorem pay_lim (g : Tendsto (fun i=>(w i).j) atTop atTop) {z : ℕ→ℝ} (hz : Tendsto z atTop (𝓝 d.β)) :
    Tendsto (fun i => P.pay d i (z i)) atTop (𝓝 1) := by
  obtain ⟨ρ,rp,r1,h⟩ := P.edit_bound d hz
  have r := ((tendsto_self_mul_const_pow_of_abs_lt_one (by rwa [abs_of_pos rp] : |ρ|<1)).comp (width_grows w g)).const_mul 12
  have z0 : Tendsto (fun i=>P.pay d i (z i)-1) atTop (𝓝 0) := by
    apply squeeze_zero_norm' (h.mono (fun i hi => hi.2.2.2)); simpa [Function.comp_def,mul_assoc] using r
  simpa using z0.add_const 1
theorem nonlinear_root_rate (g : Tendsto (fun i=>(w i).j) atTop atTop) :
    ∃ C ρ : ℝ, 0<C ∧ 0<ρ ∧ ρ<1 ∧ ∀ᶠ i in atTop, |P.q d i-d.β|≤C*ρ^(w i).n := by
  let q := P.q d
  let F := fun z => log (d.m z)
  let k := deriv d.m d.β
  have kp : 0<k := d.rise
  have Q := P.qlim d g
  have Z : Tendsto (fun i => dslope F d.β (q i)) atTop (𝓝 k) := by
    simpa [dslope_same,d.log_jet.deriv,F,k,q,Function.comp_def] using ((continuousAt_dslope_same.mpr d.log_jet.differentiableAt).tendsto.comp Q)
  obtain ⟨ρ,rp,rh,edit⟩ := P.edit_bound d Q
  let V := fun i => P.pay d i (q i)
  have Vlim := P.pay_lim d g Q
  have ld := Real.hasDerivAt_log (by norm_num : (1:ℝ)≠0)
  have lnlim : Tendsto (fun i => dslope log 1 (V i)) atTop (𝓝 1) := by
    simpa [V,q,Function.comp_def] using (continuousAt_dslope_same.mpr ld.differentiableAt).tendsto.comp Vlim
  refine ⟨48/k,ρ,by positivity,rp,rh,?_⟩
  filter_upwards [edit,Z.eventually (lt_mem_nhds (show k/2<k by linarith)),
      lnlim.abs.eventually (gt_mem_nhds (by norm_num : |(1:ℝ)|<2)),Vlim.eventually (lt_mem_nhds zero_lt_one)] with i E D B vpos
  have dx := sub_smul_dslope F d.β (q i)
  change (q i-d.β)*dslope F d.β (q i)=F (q i)-F d.β at dx
  have F0 : F d.β=0 := by simp [F,d.cross.2.1]
  rw [F0,sub_zero] at dx
  have fac : |q i-d.β| *(k/2)≤|F (q i)| := by rw [←dx,abs_mul,abs_of_pos (by linarith : 0<dslope F d.β (q i))]; gcongr
  have dv := sub_smul_dslope log 1 (V i)
  change (V i-1)*dslope log 1 (V i)=log (V i)-log 1 at dv
  rw [log_one,sub_zero] at dv
  have lv : |log (V i)|≤2*|V i-1| := by rw [←dv,abs_mul,mul_comm 2]; apply mul_le_mul_of_nonneg_left _ (abs_nonneg _); exact B.le
  let N : ℝ := (w i).n
  let m := d.m (q i)
  have mp : 0<m := d.mpos _
  have hp : 0<(1+m)/2 := by positivity
  have idn : common (w i).n m*V i=1 := (separated (P.Q i) (P.r i) d.a d.b (q i)).symm.trans
      (root_is (P.budget i) (P.primary i) d.ha d.hb (P.retention i).1 (P.retention i).2).2.1
  have idlog := congrArg log idn
  change log (((1+m)/2*m^(w i).n)*V i)=log 1 at idlog
  rw [log_mul (mul_pos hp (pow_pos mp _)).ne' (show 0<V i from vpos).ne',log_mul hp.ne' (pow_pos mp _).ne',log_pow,log_one] at idlog
  change log ((1+m)/2)+N*log m+log (V i)=0 at idlog
  have nn : 0<N := by dsimp [N,Width.n,Width.R]; positivity
  have bound : N*|F (q i)|≤|log (V i)| := by
    change N*|log m|≤_
    rcases le_total 1 m with h|h
    · have x := log_nonneg (show 1≤(1+m)/2 by linarith)
      rw [abs_of_nonneg (log_nonneg h)]
      linarith only [idlog,x,neg_le_abs (log (V i))]
    · have x := log_nonpos hp.le (show (1+m)/2≤1 by linarith)
      rw [abs_of_nonpos (log_nonpos mp.le h)]
      linarith only [idlog,x,le_abs_self (log (V i))]
  have brt := (mul_le_mul_of_nonneg_left fac nn.le).trans (bound.trans (lv.trans (mul_le_mul_of_nonneg_left E.2.2.2 (by norm_num))))
  change N*(|q i-d.β| *(k/2)) ≤ 2*(12*N*ρ^(w i).n) at brt
  have e : |q i-d.β| *(k/2) ≤ 24*ρ^(w i).n := (mul_le_mul_iff_right₀ nn).mp (by linarith only [brt])
  rw [div_mul_eq_mul_div]; apply (le_div_iff₀ kp).2; linarith only [e]
end Phase
end C186AI
