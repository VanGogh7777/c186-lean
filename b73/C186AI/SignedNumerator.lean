/- SPDX-License-Identifier: Apache-2.0 -/
module
public import C186AI.FiniteAmplitude

@[expose] public section
noncomputable section
namespace C186AI
open C186AG C186AH C186F Filter Real Set
open scoped Topology
theorem Phase.signed_numerator {w : ℕ→Width} (P : Phase w) (d : Material) (g : Tendsto (fun i=>(w i).j) atTop atTop)
    (ℓ : ℝ) (sc : ∀ᶠ i in atTop,P.r i=ℓ/(w i).J) :
    Tendsto (fun i=>(w i).J*(amp (w i).n (P.r i) d.a d.b (P.q d i)*
      (w i).Hpol.eval (tiltX (P.r i) d.a d.b (P.q d i)))) atTop (𝓝 (L (2*(ℓ*d.v d.β)))) := by
  let u := fun i=> P.u d i (P.q d i)
  let x := fun i=>xof (u i)
  let t := fun i=>(w i).J*timeMap (u i)
  have h := P.root_tiny d g
  have H := (d.vcont.continuous.continuousAt.tendsto.comp h.1).const_mul ℓ
  have Ju : Tendsto (fun i=>(w i).J*u i) atTop (𝓝 (ℓ*d.v d.β)) := by
    apply H.congr'
    filter_upwards [sc] with i eq; dsimp [u,Phase.u,Function.comp_def]; rw [eq]; field_simp [(w i).jpos.ne']
  obtain ⟨_,ht,hpow⟩ := small_amp_limit g Ju
  have M := moving_profile w g ht
  have full := ((common_lim d h).mul hpow).mul M
  rw [one_mul,one_mul] at full
  apply full.congr
  intro i
  have z := (root_is (P.budget i) (P.primary i) d.ha d.hb (P.retention i).1 (P.retention i).2).1
  obtain ⟨vp,v1⟩ := nu_range d.ha d.hb z
  have u0 : 0≤u i := mul_nonneg (P.retention i).1 vp.le
  have u1 : u i<1 := (mul_le_mul_of_nonneg_right (P.retention i).2 vp.le).trans_lt (by simpa using v1)
  have hp : 0<1+u i := by linarith
  have hm : 0<1-u i := by linarith
  have xp : 0<x i := div_pos hm hp
  have ex : xj (w i) (t i)=x i := by
    dsimp [xj,t,timeMap,x]; rw [show -((w i).J * -log (xof (u i))) /(w i).J=log (xof (u i)) by field_simp [(w i).jpos.ne'],exp_log xp]
  have A := amp_factor (w i) (P.r i) d.a d.b (P.q d i)
  change _*(x i)^(w i).R = common _ _*(1-u i^2)^(w i).R at A
  change common _ _*(1-u i^2)^(w i).R*scaled (w i) (t i) = (w i).J*(_*(w i).Hpol.eval (x i))
  rw [←A,scaled,ex]; field_simp [(pow_pos xp (w i).R).ne']
end C186AI
