/- SPDX-License-Identifier: Apache-2.0 -/
module
public import C186AH.Box
public import C186G.Envelope

@[expose] public section

noncomputable section
namespace C186AH
open Finset C186F C186B U8V C186G
variable {W : C186AG.Width}
theorem compensated_moment {Q : Cube W.n→ℝ} {r a b p K d : ℝ}
    (hlaw : law (weight Q r)) (hp : 0<p) (_hd : 0<d)
    (base : ∀n j:ℕ,j≤n → ∀c i,markMoment Q r a b p n j c i≤K*Real.exp (-d*j))
    (N : ℕ) (c : (Mark W.n)) (o : Fin (sites (W:=W) a b c).length) (j i : Fin N) :
    let u := d/(2*p)
    iid (weight Q r) N (fun cs =>
      Real.exp ((u*p)*L i j)*|ent (hop (path (W:=W) a b c o cs)) i j|^p)
      ≤ K*env (d/2) i j := by
  let P := weight Q r
  let u := d/(2*p)
  change iid P N (fun cs => Real.exp ((u*p)*L i j)*|ent (hop (path (W:=W) a b c o cs)) i j|^p) ≤ _
  rw [iid_smul]
  by_cases hij : j.val ≤ i.val
  · have H := shifted_windows (W:=W) hlaw base N j.val (i.val-j.val+1) (by omega) c o.val o.isLt
    have Hle := iid_mono P hlaw.1 N (fun cs => |ent (hop (path (W:=W) a b c o cs)) i j|^p) _ (fun cs hcs => by
      have enough := enough_cells (sites (W:=W) a b) (fun c => (by have := (sites_bounds (W:=W) a b c).1; omega)) cs
      have hlen : i.val<(path (W:=W) a b c o cs).length := by
        dsimp [path]; rw [List.length_append]; omega
      exact le_of_eq (powered_entry _ _ _ hlen hij p))
    have m := mul_le_mul_of_nonneg_left (Hle.trans H) (Real.exp_pos ((u*p)*L i j)).le
    apply m.trans_eq
    simp only [env,ite_eq_left hij]
    change Real.exp ((u*p)*L i j)*(K*Real.exp (-d*L i j))=_
    rw [mul_left_comm,←Real.exp_add]
    congr 2
    have e : u*p=d/2 := by dsimp [u]; field_simp
    rw [e]; ring
  · simp only [env,ent,ite_eq_right hij,abs_zero,Real.zero_rpow hp.ne',iid_const P hlaw.2,mul_zero,le_refl]

/-- Uniform finite-volume count for every p strictly below the actual
cycle root. In particular there is no p≤1 or z≤1 assumption. -/
theorem true_count_bound_all {Q : Cube W.n→ℝ} {δ r a b p : ℝ}
    (hδ : 0<δ) (hQ : W.Primary δ Q) (ha : 0<a) (hb : a<b)
    (h0 : 0≤r) (h1 : r≤1) (hp : 0<p) (hpR : p<root Q r a b) :
    ∃ C : ℝ, 0<C ∧ ∀N:ℕ,0<N → ∀t:ℝ,0<t → expCount Q r a b N t/N ≤ C*t^p := by
  obtain ⟨K,d,hK,hd,hm⟩ := physical_window_moment hδ hQ ha hb h0 h1 hp hpR
  let u := d/(2*p)
  have hu : 0<u := div_pos hd (mul_pos (by norm_num) hp)
  let A := 1/(1-Real.exp (-(d/2)))
  have hA : 0<A := div_pos one_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith)))
  have hc := coeff_pos hu
  let P := weight Q r
  have lawP := weight_law hQ.1.1 h0 h1
  refine ⟨K*A/(coeff u)^p,by positivity,?_⟩
  intro N hN t ht
  have hbnd (c : (Mark W.n)) (o : Fin (sites (W:=W) a b c).length) :
      iid P N (fun cs => (svCount (boxD (hop (path (W:=W) a b c o cs)) N) t:ℝ)) ≤
        (K*A/(coeff u)^p*t^p)*N := by
    let Y := fun (j i : Fin N) cs => Real.exp ((u*p)*L i j)*|ent (hop (path (W:=W) a b c o cs)) i j|^p
    have B := iid_mono P lawP.1 N _ (fun cs => (t/coeff u)^p * ∑j,∑i,Y j i cs) (fun cs _ =>
      weighted_count (hop (path (W:=W) a b c o cs)) (fun _ => (Real.exp_pos _).ne') N hu hp ht)
    rw [iid_smul,iid_sum] at B
    simp_rw [iid_sum] at B
    apply B.trans
    calc _ ≤ (t/coeff u)^p*(∑_j:Fin N,K*A) := by
           apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (div_nonneg ht.le hc.le) _)
           apply sum_le_sum; intro j _
           calc _ ≤ ∑i : Fin N,K*env (d/2) i j := sum_le_sum (fun i _ =>
                  compensated_moment (W:=W) lawP hp hd (fun n j hj => (hm n j hj).1) N c o j i)
                _ ≤ K*A := by rw [←mul_sum]; exact mul_le_mul_of_nonneg_left (env_col (by linarith : 0<d/2) N j.val) hK.le
         _ = _ := by simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Real.div_rpow ht.le hc.le]; ring
  have B := (offset_mono (W:=W) lawP.1 a b _ _ hbnd).trans (le_of_eq (offset_const (W:=W) hQ.1.1 h0 h1 a b _))
  exact (div_le_iff₀ (by exact_mod_cast hN : 0<(N:ℝ))).mpr B

end C186AH
