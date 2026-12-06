/- SPDX-License-Identifier: Apache-2.0 -/
module
public import C186G.Schur

@[expose] public section


noncomputable section
namespace C186G
open Finset U8V C186B
/-- At lower triangular entries L counts the inclusive physical interval length. -/
def L (i j : ℕ) : ℝ := ↑(i-j+1)
def env (u : ℝ) (i j : ℕ) :=
  if j≤ i then Real.exp (-u*L i j) else 0

theorem env_nonneg (u : ℝ) (i j : ℕ) : 0≤env u i j := by
  unfold env; split <;> positivity

theorem env_col {u : ℝ} (hu : 0<u) (N s : ℕ) :
    (∑i : Fin N,env u i s)≤1/(1-Real.exp (-u)) := by
  have hh := geomColumn (Real.exp_pos (-u)).le (Real.exp_lt_one_iff.mpr (by linarith : -u<0)) N s
  simpa only [env,L,mul_comm (-u),Real.exp_nat_mul] using hh

theorem env_row {u : ℝ} (hu : 0<u) {N : ℕ} (i : Fin N) :
    (∑j : Fin N,env u i j)≤1/(1-Real.exp (-u)) := by
  rw [←Equiv.sum_comp Fin.revPerm (fun j : Fin N => env u i j)]
  apply le_trans _ (env_col hu N i.rev.val)
  apply sum_le_sum; intro j _
  simp only [Fin.revPerm_apply,Fin.val_rev,env,L]
  split_ifs <;> first | exact le_rfl | (exfalso; omega) | (apply le_of_eq; congr 4; omega)

def coeff (u : ℝ) := (1-Real.exp (-u))/2
theorem coeff_pos {u : ℝ} (hu : 0<u) : 0<coeff u := by
  unfold coeff; have := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hu); linarith

/-- Weighted inverse-entry moment counting estimate for the literal open box,
valid for all p>0 (no convexity or quasi-norm argument). -/
theorem weighted_count (h : ℕ→ℝ) (hh : ∀i,h i≠0) (N : ℕ)
    {u p t : ℝ} (hu : 0<u) (hp : 0<p) (ht : 0<t) :
    (svCount (boxD h N) t:ℝ) ≤
      (t/coeff u)^p*∑j : Fin N,∑i : Fin N,Real.exp ((u*p)*L i j)*|ent h i j|^p := by
  classical
  let w := fun i j : Fin N => coeff u * env u i j
  have hc := coeff_pos hu
  have unit : coeff u*(1/(1-Real.exp (-u)))=1/2 := by
    dsimp [coeff]; field_simp [ne_of_gt (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hu)))]
  have cnt := count_bad_columns h hh ht w (fun i j => mul_nonneg hc.le (env_nonneg ..))
    (fun i => by simpa only [w,←mul_sum,←unit] using mul_le_mul_of_nonneg_left (env_row hu i) hc.le)
    (fun j => by simpa only [w,←mul_sum,←unit] using mul_le_mul_of_nonneg_left (env_col hu N j.val) hc.le)
  let Bad := fun j : Fin N => ∃i : Fin N,w i j < t*|ent h i j|
  let Y := fun j i : Fin N => (t/coeff u)^p*(Real.exp ((u*p)*L i j)*|ent h i j|^p)
  have yn (j i : Fin N) : 0≤Y j i := by dsimp [Y]; positivity
  have bound (j : Fin N) (hj : Bad j) : 1≤∑i,Y j i := by
    obtain ⟨i,hi⟩ := hj
    have hij : j.val≤ i.val := by
      by_contra no
      simp only [w,env,ent,ite_eq_right no,abs_zero,mul_zero,lt_self_iff_false] at hi
    simp only [w,env,ite_eq_left hij] at hi
    have hi' := mul_lt_mul_of_pos_right hi (Real.exp_pos (u*L i j))
    have can : Real.exp (-u*L i j)*Real.exp (u*L i j)=1 := by rw [←Real.exp_add]; ring_nf; simp
    rw [mul_assoc,can,mul_one] at hi'
    have one : 1 ≤ (t*|ent h i j| *Real.exp (u*L i j))/coeff u := by
      exact (one_le_div hc).mpr hi'.le
    have a := Real.one_le_rpow one hp.le
    have eq : (t*|ent h i j| *Real.exp (u*L i j))/coeff u =
        (t/coeff u)*(Real.exp (u*L i j)*|ent h i j|) := by ring
    rw [eq,Real.mul_rpow (div_pos ht hc).le (mul_nonneg (Real.exp_pos _).le (abs_nonneg _)),
      Real.mul_rpow (Real.exp_pos _).le (abs_nonneg _),←Real.exp_mul] at a
    rw [show (u*L i j)*p=(u*p)*L i j by ring] at a
    exact a.trans (single_le_sum (f:=Y j) (fun k _ => yn j k) (mem_univ i))
  have c : (svCount (boxD h N) t:ℝ) ≤ ((univ.filter Bad).card:ℝ) := by
    exact_mod_cast (show svCount (boxD h N) t≤(univ.filter Bad).card by simpa only [Fintype.card_subtype,Bad] using cnt)
  calc _ ≤ ((univ.filter Bad).card:ℝ) := c
       _ = ∑_j∈univ.filter Bad,(1:ℝ) := by simp
       _ ≤ ∑j∈univ.filter Bad,∑i,Y j i := sum_le_sum (fun j hj => bound j (mem_filter.mp hj).2)
       _ ≤ ∑j,∑i,Y j i := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _ => sum_nonneg (fun i _ => yn j i))
       _ = _ := by simp only [Y,mul_sum]
end C186G
