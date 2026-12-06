/- SPDX-License-Identifier: Apache-2.0 -/
module
public import C186AI.ApexScale
public import C186AI.SmallShift

@[expose] public section
noncomputable section
namespace C186AI
open C186AG C186AH C186F Filter Real Set
open scoped Topology
/-- Applies to the crossing formula for the actual stationary IDOS switch (B69), including moving positive sub-cap budgets. -/
theorem physical_threshold_rate {w : ℕ→Width} (d : Material) (P : Phase w)
    (g : Tendsto (fun i=>(w i).j) atTop atTop) (x : ℕ→ℝ)
    (xp : ∀ i, 0<x i) (x1 : ∀ i,x i<1) (xr : ∀ i,(w i).Hpol.eval (x i)=0)
    (switch : ∀ᶠ i in atTop,P.r i=xof (x i)/d.v (P.q d i)) :
    ∃ C : ℝ, 0≤C ∧ ∀ᶠ i in atTop, |P.r i-tau/(2*d.v d.β*(w i).J)|≤C/(w i).J^2 := by
  have h := P.root_tiny d g
  let f := fun z => 1/d.v z
  have v := (nu_range d.ha d.hb d.cross.1).1
  have df : DifferentiableAt ℝ f d.β := (differentiableAt_const _).div (d.vcont.differentiable (by decide) _) v.ne'
  have tiny := mult_delta h.1 (tiny_j h) df.hasDerivAt
  rw [zero_mul] at tiny
  have bound := (df.continuousAt.tendsto.comp h.1).abs.eventually (gt_mem_nhds (show |f d.β| < |f d.β|+1 by linarith))
  obtain ⟨A,J,hA,H⟩ := apex_rate
  let B := |f d.β|+1
  refine ⟨A*B+|tau|/2,by dsimp [B]; positivity,?_⟩
  have grows : Tendsto (fun i=>(w i).J) atTop atTop := tendsto_natCast_atTop_atTop.comp g
  filter_upwards [grows.eventually_ge_atTop J,switch,bound,tiny.abs.eventually (gt_mem_nhds (by norm_num : |(0:ℝ)|<1))] with i hj eq b s
  let j := (w i).J
  have jp : 0<j := (w i).jpos
  have rate := H (w i) hj _ (xp i) (x1 i) (xr i)
  change |j*(f (P.q d i)-f d.β)|<1 at s
  rw [abs_mul,abs_of_pos jp] at s
  have e : |f (P.q d i)-f d.β|≤1/j := (le_div_iff₀ jp).mpr (by linarith)
  have fbd : |f (P.q d i)|≤B := b.le
  have ee : P.r i-tau/(2*d.v d.β*j)=(xof (x i)-tau/(2*j))*f (P.q d i)+tau/(2*j)*(f (P.q d i)-f d.β) := by rw [eq]; dsimp [f]; ring
  rw [ee]
  calc _ ≤ |(xof (x i)-tau/(2*j))*f (P.q d i)|+|tau/(2*j)*(f (P.q d i)-f d.β)| := abs_add_le .. 
       _ ≤ A/j^2*B+(|tau|/(2*j))*(1/j) := by
          simp only [abs_mul,abs_div,abs_of_pos jp,abs_of_pos (by norm_num : (0:ℝ)<2)]
          exact add_le_add (mul_le_mul rate fbd (abs_nonneg _) (by positivity)) (mul_le_mul_of_nonneg_left e (by positivity))
       _ = _ := by ring
end C186AI
