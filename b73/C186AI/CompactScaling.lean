/- SPDX-License-Identifier: Apache-2.0 -/
module
public import C186AI.Strip
public import C186AI.ProfileJet

@[expose] public section
noncomputable section
namespace C186AI
open C186AG C186AH Real Set Filter
open scoped Topology
def scaled (p : Width) (t : ℝ) := p.J * (p.Hpol.eval (xj p t)/(xj p t)^p.R)
theorem compact_scaling (K : Set ℝ) (hK : IsCompact K) :
    ∃ C : ℝ, 0≤C ∧ ∀ t∈K, ∀ p : Width, |scaled p t-L t| ≤ C/p.J := by
  obtain ⟨C,hC,h⟩ := compact_secant (F:=fun z => Y z.1 z.2) (fun z hz => Y_smooth_at z hz 2) K hK
  refine ⟨C,hC,?_⟩
  intro t ht p
  have e := h t ht (eps p) (one_div_pos.mpr p.jpos)
    ((div_le_iff₀ p.jpos).mpr (by linarith only [p.jge]))
  change |(Y (eps p) t-Y 0 t)/eps p-deriv (fun u => Y u t) 0|≤_ at e
  rw [profile_zero,sub_zero,(profile_jet t).deriv] at e
  rw [scaled,finite_pairing]; simpa [eps,div_eq_mul_inv,mul_comm] using e
theorem eps_limit (w : ℕ→Width) (hg : Tendsto (fun i=>(w i).j) atTop atTop) :
    Tendsto (fun i => eps (w i)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hg)
theorem moving_profile (w : ℕ→Width) (hg : Tendsto (fun i=>(w i).j) atTop atTop)
    {t : ℕ→ℝ} {v : ℝ} (ht : Tendsto t atTop (𝓝 v)) :
    Tendsto (fun i => scaled (w i) (t i)) atTop (𝓝 (L v)) := by
  obtain ⟨C,_,h⟩ := compact_scaling (Icc (v-1) (v+1)) isCompact_Icc
  have b := (eps_limit w hg).const_mul C
  have z : Tendsto (fun i => scaled (w i) (t i)-L (t i)) atTop (𝓝 0) := by
    apply squeeze_zero_norm'
    · filter_upwards [ht.eventually (Icc_mem_nhds (by linarith : v-1<v) (by linarith : v<v+1))] with i hi
      simpa [Real.norm_eq_abs,eps,div_eq_mul_inv] using h (t i) hi (w i)
    · simpa [eps] using b
  have c : Continuous L := by unfold L; fun_prop
  simpa using z.add (c.continuousAt.tendsto.comp ht)
end C186AI
