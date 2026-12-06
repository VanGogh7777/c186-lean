/- SPDX-License-Identifier: Apache-2.0 -/
module
public import C186AH.Sites

@[expose] public section

noncomputable section
namespace C186AH
open Finset C186F C186B
variable {W : C186AG.Width}
private theorem positive_tilt {J : Type*} [Fintype J] {P : J → ℝ}
    (hp : law P) (f : J → ℝ) : 0<∑c,P c * Real.exp (f c) := by
  have ex : ∃c, 0<P c := by
    by_contra! hz
    have hzero (c : J) : P c=0 := le_antisymm (hz c) (hp.1 c)
    have hh := hp.2
    simp only [hzero,sum_const_zero] at hh
    exact zero_ne_one hh
  obtain ⟨c,hc⟩ := ex
  exact sum_pos' (s:=univ) (f:=fun x => P x*Real.exp (f x))
    (fun x _ => mul_nonneg (hp.1 x) (Real.exp_pos _).le)
    ⟨c,mem_univ c,mul_pos hc (Real.exp_pos _)⟩

theorem physical_discount {Q : Cube W.n → ℝ} {δ r a b q : ℝ}
    (hδ : 0<δ) (hQ : W.Primary δ Q) (ha : 0<a) (hb : a<b)
    (h0 : 0≤r) (h1 : r≤1) (hq : 0<q) (hqR : q<root Q r a b) :
    ∃ d : ℝ, 0<d ∧ (∑c,weight Q r c*pay q d (sites (W:=W) a b c))<1 := by
  let P := weight Q r
  let B := psi Q r a b q
  have lawP := weight_law hQ.1.1 h0 h1
  have hlt : B<1 := (root_test hδ hQ ha hb h0 h1 hq).1.mpr hqR
  have hpos : 0<B := positive_tilt lawP (fun c => gain a b c*q)
  let d := -Real.log B/(2*((W.n:ℝ)+1))
  have blog := Real.log_neg hpos hlt
  have hd : 0<d := div_pos (neg_pos.mpr blog) (by positivity)
  refine ⟨d,hd,?_⟩
  calc (∑c,P c * pay q d (sites (W:=W) a b c)) ≤
        ∑c,(P c*Real.exp (gain a b c*q))*Real.exp (d*((W.n:ℝ)+1)) := by
          apply sum_le_sum; intro c _
          rw [pay,sites_sum (W:=W),mul_assoc,←Real.exp_add]
          apply mul_le_mul_of_nonneg_left _ (lawP.1 c)
          apply Real.exp_le_exp.mpr
          have hl : ((sites (W:=W) a b c).length:ℝ)≤(W.n+1) := by exact_mod_cast (sites_bounds (W:=W) a b c).2
          nlinarith only [mul_le_mul_of_nonneg_left hl hd.le]
       _ = B*Real.exp (d*((W.n:ℝ)+1)) := by rw [←sum_mul]; rfl
       _ < 1 := by
         calc _ = Real.exp (Real.log B+d*((W.n:ℝ)+1)) := by rw [Real.exp_add,Real.exp_log hpos]
              _ < 1 := Real.exp_lt_one_iff.mpr (by dsimp [d]; field_simp; nlinarith [mul_neg_of_neg_of_pos blog (show 0<(W.n:ℝ)+1 by positivity)])

/-- The same constants work for all n≥j, arbitrary fixed initial cycle and
offset, and the normalized equilibrium length-biased offset mixture. -/
theorem physical_window_moment {Q : Cube W.n → ℝ} {δ r a b q : ℝ}
    (hδ : 0<δ) (hQ : W.Primary δ Q) (ha : 0<a) (hb : a<b)
    (h0 : 0≤r) (h1 : r≤1) (hq : 0<q) (hqR : q<root Q r a b) :
    ∃ K d : ℝ, 0<K ∧ 0<d ∧ ∀n j:ℕ,j≤n →
      (∀c i,markMoment Q r a b q n j c i ≤ K*Real.exp (-d*j)) ∧
      eqMoment Q r a b q n j ≤ K*Real.exp (-d*j) := by
  obtain ⟨d,hd,ht⟩ := physical_discount hδ hQ ha hb h0 h1 hq hqR
  let A := Real.exp (((W.n:ℝ)+1)*(q*a+d))
  have hA : 1≤A := Real.one_le_exp_iff.mpr (by positivity)
  let S := sites (W:=W) a b
  let P := weight Q r
  let K := A*A/(1-∑c,P c*pay q d (S c))
  have hK : 0<K := div_pos (mul_pos (Real.exp_pos _) (Real.exp_pos _)) (sub_pos.mpr ht)
  have hP := weight_law hQ.1.1 h0 h1
  have edge (xs : List ℝ) (hs : xs.length≤(W.n+1)) (hu : ∀v∈xs,v≤a) : pay q d xs≤A := by
    apply Real.exp_le_exp.mpr
    have hh : xs.sum ≤ (xs.length:ℝ)*a := by
      simpa [nsmul_eq_mul] using xs.sum_le_length_nsmul a hu
    have hlen : (xs.length:ℝ)≤(W.n+1) := by exact_mod_cast hs
    nlinarith only [mul_le_mul_of_nonneg_left hh hq.le,
      mul_le_mul_of_nonneg_right hlen (show 0≤q*a+d by positivity)]
  have hab : -b≤a := by linarith
  have hbnd (c : (Mark W.n)) (i j : ℕ) : pay q d (((S c).drop i).take j)≤A := by
    apply edge
    · have H := (sites_bounds (W:=W) a b c).2
      simp only [List.length_take,List.length_drop]; dsimp [S]; omega
    · intro v hv; exact site_upper hab c (List.mem_of_mem_drop (List.mem_of_mem_take hv))
  refine ⟨K,d,hK,hd,?_⟩
  intro n j hj
  have H (c : (Mark W.n)) (i : ℕ) : markMoment Q r a b q n j c i≤K*Real.exp (-d*j) := by
    apply finite_prefix_bound P S q d A hP.1 hP.2 (fun c => (by
      have := (sites_bounds (W:=W) a b c).1; dsimp [S]; omega)) hA _ ht _ (hbnd c i) hj
    intro c k; simpa using hbnd c 0 k
  refine ⟨H,?_⟩
  exact (offset_mono (W:=W) hP.1 a b _ _ (fun c i => H c i)).trans
    (le_of_eq (offset_const (W:=W) hQ.1.1 h0 h1 a b _))


end C186AH
