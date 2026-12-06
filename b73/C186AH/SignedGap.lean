/- SPDX-License-Identifier: Apache-2.0 -/
module
public import C186AH.Vertices
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section
noncomputable section
namespace C186AH
open C186F Set Filter
open scoped Topology
theorem signed_gap {W : C186AG.Width} {δ a b r t : ℝ} {S V : Cube W.n → ℝ}
    (hd : 0<δ) (hs0 : W.Primary δ S) (hv0 : W.Primary δ V)
    (hs : ∀ i≤W.n,push S i=W.row δ 0 0 i) (hv : ∀ i≤W.n,push V i=W.row δ t (t/W.B) i)
    (ha : 0<a) (hb : a<b) (h0 : 0≤r) (h1 : r≤1) :
    let s := root S r a b; let v := root V r a b
    ∃ q∈uIcc s v, (s-v)*deriv (psi V r a b) q =
       δ*t*(amp W.n r a b s*W.Hpol.eval (tiltX r a b s)) := by
  let s := root S r a b; let v := root V r a b; let F := psi V r a b
  have c : Differentiable ℝ F := fun q=>(mgf_hasDeriv (weight V r) (gain a b) q).differentiableAt
  have v1 : F v=1 := (root_is hd hv0 ha hb h0 h1).2.1
  have g := cycle_gap (a:=a) (b:=b) (z:=s) hs hv h0 h1
  have s1 : psi S r a b s=1 := (root_is hd hs0 ha hb h0 h1).2.1
  rw [s1] at g
  have aux : ∃ q∈uIcc s v, (s-v)*deriv F q=F s-F v := by
    rcases lt_trichotomy s v with h|h|h
    · obtain ⟨q,hq,e⟩ := exists_deriv_eq_slope F h c.continuous.continuousOn c.differentiableOn
      exact ⟨q,Icc_subset_uIcc (Ioo_subset_Icc_self hq),by linarith only [(eq_div_iff (sub_ne_zero.mpr h.ne')).mp e]⟩
    · exact ⟨s,left_mem_uIcc,by rw [h]; simp⟩
    · obtain ⟨q,hq,e⟩ := exists_deriv_eq_slope F h c.continuous.continuousOn c.differentiableOn
      rw [uIcc_comm]; exact ⟨q,Icc_subset_uIcc (Ioo_subset_Icc_self hq),by linarith only [(eq_div_iff (sub_ne_zero.mpr h.ne')).mp e]⟩
  obtain ⟨q,hq,e⟩ := aux; refine ⟨q,hq,?_⟩
  change (s-v)*deriv F q=_
  rw [e,v1]; change psi V r a b s-1=_; rw [g]; ring
end C186AH
