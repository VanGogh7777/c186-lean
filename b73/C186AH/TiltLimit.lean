/- SPDX-License-Identifier: Apache-2.0 -/
module
public import C186AH.RadiusLimit

@[expose] public section
noncomputable section
namespace C186AH
open Filter C186AG Finset
open scoped Topology
def edgeVector (A B C h : ℝ) : Fin 9 → ℝ :=
  ![1/(2*B),(-h-C/B)/2,1,(-1-A/B)/2,h,(-1+A/B)/2,0,(-h+C/B)/2,-1/(2*B)]
theorem edge_entry (p : Width) (k : Fin 9) :
    p.inc 1 (1/p.B) k=edgeVector p.A p.B p.C p.h k := by
  fin_cases k <;> simp [Width.inc,Width.coords,Width.massR,edgeVector,p.ratios_pos.2.1.ne'] <;> ring
theorem site_grows (w : ℕ→Width) (g : Tendsto (fun i=>(w i).j) atTop atTop) (k : Fin 9) (hk : 2≤k.val) :
    Tendsto (fun i=>(w i).site k) atTop atTop := by
  apply tendsto_atTop.mpr; intro v
  filter_upwards [g.eventually_ge_atTop (4*v+8)] with i hi
  let p := w i; change 4*v+8≤p.j at hi; change v≤p.site k
  have rad := p.radii
  have pell := p.pell; unfold U8X.admissible at pell
  have h : 5*p.j≤4*p.r := by
    by_contra! hn
    have hh := Nat.pow_lt_pow_left hn (by decide : (2:ℕ)≠0)
    nlinarith only [hh,pell,Nat.zero_le (p.j^2),Nat.zero_le p.j]
  fin_cases k <;> norm_num at hk <;> simp [Width.site,Width.n,Width.R] <;> omega
theorem width_grows (w : ℕ→Width) (g : Tendsto (fun i=>(w i).j) atTop atTop) :
    Tendsto (fun i=>(w i).n) atTop atTop := by
  have t := site_grows w g 8 (by decide); exact t
theorem edge_limit (w : ℕ→Width) (g : Tendsto (fun i=>(w i).j) atTop atTop) {x:ℝ} (hx : 0<x) (hx1 : x<1) :
    Tendsto (fun i=>(w i).Hpol.eval x) atTop (𝓝 ((1-x)/4)) := by
  obtain ⟨A,B,C,h⟩ := geom_limits w g
  have coef (k : Fin 9) : Tendsto (fun i=>edgeVector (w i).A (w i).B (w i).C (w i).h k) atTop (𝓝 (edgeVector 2 2 1 0 k)) := by
    have c (v:ℝ) : Tendsto (fun _ : ℕ=>v) atTop (𝓝 v) := tendsto_const_nhds
    have dB := (c 1).div ((c 2).mul B) (by norm_num)
    have rat := C.div B (by norm_num)
    have ab := A.div B (by norm_num)
    fin_cases k
    · exact dB
    · exact (h.neg.sub rat).div_const 2
    · exact c 1
    · exact ((c (-1)).sub ab).div_const 2
    · exact h
    · exact ((c (-1)).add ab).div_const 2
    · exact c 0
    · exact (h.neg.add rat).div_const 2
    · exact (c (-1)).div ((c 2).mul B) (by norm_num)
  let f := fun k : Fin 9=> if k=0 then 1 else if k=1 then x else 0
  have pw (k : Fin 9) : Tendsto (fun i=>x^((w i).site k)) atTop (𝓝 (f k)) := by
    by_cases k0 : k=0
    · subst k; simpa [Width.site,f] using (tendsto_const_nhds (x:=(1:ℝ)) (f:=atTop (α:=ℕ)))
    by_cases k1 : k=1
    · subst k; simpa [Width.site,f] using (tendsto_const_nhds (x:=x) (f:=atTop (α:=ℕ)))
    have h2 : 2≤k.val := by omega
    rw [show f k=0 by simp [f,k0,k1]]
    exact (tendsto_pow_atTop_nhds_zero_of_lt_one hx.le hx1).comp (site_grows w g k h2)
  have total := tendsto_finsetSum univ (fun k _=>(coef k).mul (pw k))
  have v : (∑ k, edgeVector 2 2 1 0 k*f k)=(1-x)/4 := by
    simp [f,edgeVector,Fin.sum_univ_succ]; ring
  rw [v] at total
  apply total.congr; intro i; rw [(w i).pol_eval]; apply sum_congr rfl; intro k _; rw [edge_entry]
theorem crossing_tends_one (w : ℕ→Width) (g : Tendsto (fun i=>(w i).j) atTop atTop)
    (x : ℕ→ℝ) (xp : ∀ i,0<x i) (x1 : ∀ i,x i<1) (xr : ∀ i,(w i).Hpol.eval (x i)=0) :
    Tendsto x atTop (𝓝 1) := by
  apply tendsto_order.mpr; constructor
  · intro v hv
    by_cases h : 0<v
    · filter_upwards [(edge_limit w g h hv).eventually (lt_mem_nhds (by linarith : 0<(1-v)/4))] with i e
      obtain ⟨z,_,_,_,_,l,r⟩ := (w i).unique_tilt
      have eq : z=x i := by
        rcases lt_trichotomy (x i) z with k|k|k
        · linarith only [l (x i) (xp i) k,xr i]
        · exact k.symm
        · linarith only [r (x i) k (x1 i),xr i]
      subst z
      rcases lt_trichotomy v (x i) with k|k|k
      · exact k
      · subst v; linarith only [e,xr i]
      · linarith only [e,r v k hv]
    · exact Eventually.of_forall fun i => (le_of_not_gt h).trans_lt (xp i)
  · intro v hv; exact Eventually.of_forall fun i=>(x1 i).trans hv
end C186AH
