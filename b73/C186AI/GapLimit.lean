/- SPDX-License-Identifier: Apache-2.0 -/
module
public import C186AI.ConvexLimit
public import C186AI.SignedNumerator
public import C186AH.SignedGap

@[expose] public section
noncomputable section
namespace C186AI
open C186AG C186AH C186F Filter Real Set
open scoped Topology
theorem phase_normalization {w : ℕ→Width} (g : Tendsto (fun i=>(w i).j) atTop atTop) :
    Tendsto (fun i=>(((w i).n:ℝ)+1/2)/((w i).n:ℝ)) atTop (𝓝 1) := by
  have n := tendsto_natCast_atTop_atTop (R:=ℝ) |>.comp (width_grows w g)
  have h := ((tendsto_const_nhds (x:=(1/2:ℝ))).div_atTop n).const_add 1
  rw [add_zero] at h
  apply h.congr; intro i
  have np : (0:ℝ)<(w i).n := by dsimp [Width.n,Width.R]; positivity
  simp only [Function.comp_apply]; field_simp [np.ne']
theorem signed_gap_limit {w : ℕ→Width} (g : Tendsto (fun i=>(w i).j) atTop atTop)
    (d : Material) (P : Phase w) (ℓ : ℝ) (sc : ∀ᶠ i in atTop,P.r i=ℓ/(w i).J)
    (V : (i:ℕ)→Cube (w i).n→ℝ) (hv : ∀ i,(w i).Primary (P.δ i) (V i))
    (hc : ∀ i,P.δ i<(w i).cap)
    (hs : ∀ i,∀ k≤(w i).n,push (P.Q i) k=(w i).row (P.δ i) 0 0 k)
    (hr : ∀ i, let T := (w i).T ((w i).stock/P.δ i)
      ∀ k≤(w i).n,push (V i) k=(w i).row (P.δ i) T (T/(w i).B) k) :
    Tendsto (fun i=>
      ((w i).J*(((w i).n:ℝ)+1/2)*deriv d.m d.β / (P.δ i*((w i).T ((w i).stock/P.δ i)))) *
        (P.q d i-root (V i) (P.r i) d.a d.b)) atTop (𝓝 (L (2*(ℓ*d.v d.β)))) := by
  let Vp : Phase w := {P with Q:=V, primary:=hv}
  let T := fun i=>(w i).T ((w i).stock/P.δ i)
  let N := fun i=>((w i).n:ℝ)
  let D := fun i z=> deriv (psi (V i) (P.r i) d.a d.b) z
  have Tpos (i : ℕ) : 0<T i := (vertices (W:=w i) (P.budget i) (hc i)).1
  choose z hmem eq using fun i=>signed_gap (W:=w i) (P.budget i) (P.primary i) (hv i) (hs i) (hr i) d.ha d.hb
    (P.retention i).1 (P.retention i).2
  have tiny := tiny_between (P.root_tiny d g) (Vp.root_tiny d g) hmem
  have den := Vp.derivative_limit d g tiny
  change Tendsto (fun i=>D i (z i)/N i) atTop (𝓝 (deriv d.m d.β)) at den
  have h1 := (phase_normalization g).const_mul (deriv d.m d.β)
  rw [mul_one] at h1
  have target := (P.signed_numerator d g ℓ sc).mul (h1.div den d.rise.ne')
  rw [div_self d.rise.ne',mul_one] at target
  apply target.congr'
  filter_upwards [den.eventually (lt_mem_nhds d.rise)] with i pos
  have n : 0<N i := by dsimp [N,Width.n,Width.R]; positivity
  have dd : 0<D i (z i) := (div_pos_iff_of_pos_right n).mp pos
  have E := eq i
  change (P.q d i-Vp.q d i)*D i (z i)=P.δ i*T i*(amp (w i).n (P.r i) d.a d.b (P.q d i)*(w i).Hpol.eval (tiltX (P.r i) d.a d.b (P.q d i))) at E
  let A := amp (w i).n (P.r i) d.a d.b (P.q d i)*(w i).Hpol.eval (tiltX (P.r i) d.a d.b (P.q d i))
  change (P.q d i-Vp.q d i)*D i (z i)=P.δ i*T i*A at E
  change (w i).J*A*(deriv d.m d.β*((N i+1/2)/N i)/(D i (z i)/N i))= 
    (w i).J*(N i+1/2)*deriv d.m d.β/(P.δ i*T i)*(P.q d i-Vp.q d i)
  rw [show P.q d i-Vp.q d i=P.δ i*T i*A/D i (z i) from (eq_div_iff dd.ne').mpr E]
  field_simp [n.ne',dd.ne',(P.budget i).ne',(Tpos i).ne']
end C186AI
