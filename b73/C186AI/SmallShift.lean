/- SPDX-License-Identifier: Apache-2.0 -/
module
public import C186AI.RootControl

@[expose] public section
noncomputable section
namespace C186AI
open C186AG C186AH C186F Filter Real Set
open scoped Topology
theorem mult_delta {a : ℝ} {z K : ℕ→ℝ} (hz : Tendsto z atTop (𝓝 a))
    {u : ℝ} (h : Tendsto (fun i=>K i*(z i-a)) atTop (𝓝 u))
    {f : ℝ→ℝ} {f' : ℝ} (D : HasDerivAt f f' a) :
    Tendsto (fun i=>K i*(f (z i)-f a)) atTop (𝓝 (u*f')) := by
  have g := (continuousAt_dslope_same.mpr D.differentiableAt).tendsto.comp hz
  simp only [dslope_same,D.deriv] at g
  apply (h.mul g).congr
  intro i; change K i*(z i-a)*dslope f a (z i)=_
  rw [mul_assoc]; congr 1; exact sub_smul_dslope f a (z i)
theorem j_le_n (p : Width) : p.J≤(p.n:ℝ) := by
  exact_mod_cast (by have := p.radii; dsimp [Width.n,Width.R]; omega : p.j≤p.n)
def tiny (w : ℕ→Width) (z : ℕ→ℝ) (β : ℝ) :=
  Tendsto z atTop (𝓝 β) ∧ Tendsto (fun i=>((w i).n:ℝ)*(z i-β)) atTop (𝓝 0)
theorem Phase.root_tiny {w : ℕ→Width} (P : Phase w) (d : Material) (g : Tendsto (fun i=>(w i).j) atTop atTop) :
    tiny w (P.q d) d.β := by
  obtain ⟨C,ρ,cp,rp,rh,H⟩ := P.nonlinear_root_rate d g
  refine ⟨P.qlim d g,?_⟩
  apply squeeze_zero_norm' (a:=fun i:ℕ => ((w i).n:ℝ)*(C*ρ^(w i).n))
  · filter_upwards [H] with i hi
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg _)
  · have h := ((tendsto_self_mul_const_pow_of_abs_lt_one (by rwa [abs_of_pos rp] : |ρ|<1)).comp (width_grows w g)).const_mul C
    simpa [Function.comp_def,mul_left_comm,mul_assoc] using h
theorem tiny_j {w : ℕ→Width} {z : ℕ→ℝ} {β : ℝ} (h : tiny w z β) :
    Tendsto (fun i=>(w i).J*(z i-β)) atTop (𝓝 0) := by
  apply squeeze_zero_norm'
  · exact Eventually.of_forall fun i => (show ‖(w i).J*(z i-β)‖≤|((w i).n:ℝ)*(z i-β)| by
      simp only [Real.norm_eq_abs,abs_mul,abs_of_pos (w i).jpos,abs_of_nonneg (Nat.cast_nonneg (w i).n : (0:ℝ)≤_)]; gcongr; exact j_le_n _)
  · simpa using h.2.abs
theorem tiny_between {w : ℕ→Width} {x y z : ℕ→ℝ} {β : ℝ} (hx : tiny w x β) (hy : tiny w y β)
    (h : ∀ i,z i∈uIcc (x i) (y i)) : tiny w z β := by
  constructor
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using hx.1.min hy.1) (by simpa using hx.1.max hy.1)
      (fun i => (h i).1) (fun i => (h i).2)
  · let f := fun i t => ((w i).n:ℝ)*(t-β)
    have o (i : ℕ) : Monotone (f i) := by intro a b e; apply mul_le_mul_of_nonneg_left (sub_le_sub_right e _) (Nat.cast_nonneg _)
    have h' (i : ℕ) := (o i).mapsTo_uIcc (h i)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa [f] using hx.2.min hy.2) (by simpa [f] using hx.2.max hy.2)
      (fun i => (h' i).1) (fun i => (h' i).2)
theorem common_lim {w : ℕ→Width} (d : Material) {z : ℕ→ℝ} (h : tiny w z d.β) :
    Tendsto (fun i=>common (w i).n (d.m (z i))) atTop (𝓝 1) := by
  have e := mult_delta h.1 h.2 d.log_jet
  simp only [show d.m d.β=1 from d.cross.2.1,log_one,sub_zero,zero_mul] at e
  have E := Real.continuous_exp.continuousAt.tendsto.comp e
  change Tendsto (fun i=>exp (((w i).n:ℝ)*log (d.m (z i)))) atTop (𝓝 (exp 0)) at E
  simp only [exp_zero,exp_nat_mul,exp_log (d.mpos _)] at E
  have m := d.mcont.continuous.continuousAt.tendsto.comp h.1
  rw [show d.m d.β=1 from d.cross.2.1] at m
  have g := ((m.const_add 1).div_const 2).mul E
  simpa [common,Function.comp_def] using g
end C186AI
