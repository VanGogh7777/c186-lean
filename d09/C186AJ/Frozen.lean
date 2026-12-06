module
public import C186AJ.Moment
public import C186T.Cut

@[expose] public section

noncomputable section
namespace C186AJ
open Finset C186B C186F C186G U8V
def obs (a b : ℝ) (N : ℕ) (E : ℝ) (xs : List Bool) := C186T.K N E (siteList a b xs)
def frozen (γ a b : ℝ) (y : ℕ→Bool) (N : ℕ) (E : ℝ) := draw γ y N (obs a b N E)
theorem frozen_upper {γ a b p : ℝ} (h0 : 0≤γ) (h1 : γ≤1) (ha : 0<a) (hb : a<b)
    (drift : a<(1-γ)*(a+b)/2) (hp : 0<p) (hk : p<kappa γ a b) :
    ∃ C : ℝ, 0<C ∧ ∀ (y : ℕ→Bool) (N : ℕ) (E : ℝ), 0<E →
        frozen γ a b y N E ≤ C*E^p*N := by
  obtain ⟨d,hd,hW⟩ := discount h0 h1 ha drift hp hk
  let u := d/(2*p)
  have hu : 0<u := div_pos hd (mul_pos (by norm_num) hp)
  let A := 1/(1-Real.exp (-(d/2)))
  have hA : 0<A := div_pos one_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith)))
  have hc := coeff_pos hu
  refine ⟨A/(coeff u)^p,by positivity,?_⟩
  intro y N E hE
  let Y := fun (j i : Fin N) xs=>Real.exp ((u*p)*L i j)*|ent (hop (siteList a b xs)) i j|^p
  have B := draw_mono h0 h1 y N (obs a b N E) (fun xs=>(E/coeff u)^p*∑j,∑i,Y j i xs)
    (fun xs _=>weighted_count (hop (siteList a b xs)) (fun _=>(Real.exp_pos _).ne') N hu hp hE)
  rw [draw_smul,draw_sum] at B
  simp_rw [draw_sum] at B
  apply B.trans
  calc _ ≤ (E/coeff u)^p*(∑ _j : Fin N,A) := by
         apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (div_nonneg hE.le hc.le) _)
         apply sum_le_sum; intro j _
         exact (sum_le_sum fun i _=>frozen_compensated h0 h1 ha hb hp hW y i j).trans
           (env_col (by linarith : 0<d/2) N j.val)
       _ = _ := by simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Real.div_rpow hE.le hc.le]; ring

theorem frozen_nonneg {γ : ℝ} (h0 : 0≤γ) (h1 : γ≤1) (a b : ℝ) (y : ℕ→Bool) (N : ℕ) (E : ℝ) :
    0≤frozen γ a b y N E := by
  rw [←draw_const h0 h1 y N 0]
  exact draw_mono h0 h1 _ _ _ _ (fun _ _ => Nat.cast_nonneg _)
end C186AJ
