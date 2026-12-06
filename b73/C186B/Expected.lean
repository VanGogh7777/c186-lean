/- SPDX-License-Identifier: Apache-2.0 -/
module
public import C186B.Material
public import C186B.Box
public import Mathlib.Algebra.Ring.GeomSum

@[expose] public section


noncomputable section
namespace C186B
open Finset C186F U8V

def path (a b : ℝ) (c : Mark) (i : ℕ) (cs : List Mark) :=
  (sites a b c).drop i ++ cs.flatMap (sites a b)

/-- Rebase on any deterministic position in the *same* N-mark sample law.
Only the first fresh iid mark is integrated in the recursion, never a mark
conditional on a derived stopping count. -/
theorem shifted_windows {Q : Cube 12 → ℝ} {r a b q K d : ℝ}
    (hP : law (cycleP Q r))
    (hbase : ∀n j : ℕ,j≤n → ∀c i,markMoment Q r a b q n j c i ≤ K*Real.exp (-d*j))
    (n s j : ℕ) (hs : s+j≤n) (c : Mark) (i : ℕ) (hi : i<(sites a b c).length) :
    iid (cycleP Q r) n (fun cs => Real.exp (q*((((path a b c i cs).drop s).take j).sum))) ≤
      K*Real.exp (-d*j) := by
  let S := sites a b
  let P := cycleP Q r
  induction n generalizing c i s with
  | zero =>
    have hs0 : s=0 := by omega
    subst s
    simpa [markMoment,path] using hbase 0 j (by omega) c i
  | succ n ih =>
    by_cases hsmall : s≤((S c).drop i).length
    · have Hs (cs : List Mark) : (path a b c i cs).drop s =
          (S c).drop (i+s) ++ cs.flatMap S := by
        change (((S c).drop i) ++ cs.flatMap S).drop s = _
        rw [List.drop_append_of_le_length hsmall,List.drop_drop]
      simp_rw [Hs]
      exact hbase (n+1) j (by omega) c (i+s)
    · let k := s-((S c).drop i).length
      have hlen : 0<((S c).drop i).length := by change i<(S c).length at hi; simp only [List.length_drop]; omega
      have hk : k+j≤n := by dsimp [k]; omega
      have hsplit (c' : Mark) (cs : List Mark) :
          (path a b c i (c'::cs)).drop s = (path a b c' 0 cs).drop k := by
        change ((((S c).drop i)++(S c'++cs.flatMap S)).drop s) = _
        rw [show s=((S c).drop i).length+k by dsimp [k]; omega,List.drop_length_add_append]
        simp [path,S]
      change (∑c',P c'*iid P n _)≤_
      simp_rw [hsplit]
      calc _ ≤ ∑c',P c'*(K*Real.exp (-d*j)) := by
             apply sum_le_sum; intro c' _
             apply mul_le_mul_of_nonneg_left _ (hP.1 c')
             apply ih k hk c' 0
             have := (sites_bounds a b c').1; omega
           _ = _ := by rw [←sum_mul,hP.2,one_mul]

theorem iid_sum {A J : Type*} [Fintype A] [Fintype J] (P : A→ℝ) (n : ℕ) (F : J → List A→ℝ) :
    iid P n (fun cs => ∑j,F j cs) = ∑j,iid P n (F j) := by
  induction n generalizing F with
  | zero => rfl
  | succ n ih =>
    simp only [iid,ih,mul_sum]; rw [sum_comm]

theorem geomColumn {z : ℝ} (hz : 0≤z) (hz1 : z<1) (N s : ℕ) :
    (∑i : Fin N, if s ≤ i.val then z^(i.val-s+1) else 0)≤1/(1-z) := by
  induction N generalizing s with
  | zero => simpa using (div_nonneg (by norm_num : (0:ℝ)≤1) (sub_pos.mpr hz1).le)
  | succ N ih =>
    cases s with
    | zero =>
      simp only [Nat.zero_le,ite_true,Nat.sub_zero]
      rw [Fin.sum_univ_eq_sum_range (fun i => z^(i+1))]
      calc (∑i∈range (N+1),z^(i+1)) ≤ ∑i∈range (N+1),z^i := by
             apply sum_le_sum; intro i _
             rw [pow_succ]; simpa only [mul_one] using
               mul_le_mul_of_nonneg_left hz1.le (pow_nonneg hz i)
           _ ≤ 1/(1-z) := (le_div_iff₀ (sub_pos.mpr hz1)).mpr (by
               rw [geom_sum_mul_neg]; linarith [pow_nonneg hz (N+1)])
    | succ s => simpa [Fin.sum_univ_succ] using ih s

def expCount (Q : Cube 12 → ℝ) (r a b : ℝ) (N : ℕ) (t : ℝ) : ℝ :=
  offsetAvg (cycleP Q r) a b (fun c i => iid (cycleP Q r) N (fun cs =>
    (svCount (boxD (hop (path a b c i cs)) N) t:ℝ)))

/-- Expected true positive singular-value count per cell. No ergodic limit,
lower bound, unrestricted high exponent, or spectral input in the hypotheses. -/
theorem true_count_bound {Q : Cube 12 → ℝ} {δ r a b q : ℝ}
    (hδ : 0<δ) (hQ : primaryLaw δ Q) (ha : 0<a) (hb : a<b)
    (h0 : 0≤r) (h1 : r≤1) (hq : 0<q) (hq1 : q≤1) (hqR : q<cycleRoot Q r a b) :
    ∃ C : ℝ, 0<C ∧ ∀N:ℕ,0<N → ∀t:ℝ,0<t → expCount Q r a b N t/N ≤ C*t^q := by
  obtain ⟨K,d,hK,hd,hm⟩ := physical_window_moment hδ hQ ha hb h0 h1 hq hqR
  let z := Real.exp (-d)
  have hz : 0<z := Real.exp_pos _
  have hz1 : z<1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hlaw := cycle_law hQ.1.1 h0 h1
  let P := cycleP Q r
  refine ⟨K/(1-z),div_pos hK (sub_pos.mpr hz1),?_⟩
  intro N hN t ht
  have hbnd (c : Mark) (o : Fin (sites a b c).length) :
      iid P N (fun cs => (svCount (boxD (hop (path a b c o cs)) N) t:ℝ)) ≤ (K/(1-z)*t^q)*N := by
    let h := fun cs => hop (path a b c o cs)
    let X := fun (j i : Fin N) cs => |ent (h cs) i j|^q
    have H (j i : Fin N) : iid P N (X j i)≤K*(if j.val ≤ i.val then z^(i.val-j.val+1) else 0) := by
      by_cases hij : j.val ≤ i.val
      · rw [ite_eq_left hij]
        have H' := shifted_windows hlaw (fun n j hj => (hm n j hj).1)
          N j.val (i.val-j.val+1) (by omega) c o.val o.isLt
        have Hle := iid_mono P hlaw.1 N (X j i) _ (fun cs hcs => by
          have enough := enough_cells (sites a b) (fun c => (by have := (sites_bounds a b c).1; omega)) cs
          have hlen : i.val<(path a b c o cs).length := by
            dsimp [path]; rw [List.length_append]; omega
          exact le_of_eq (powered_entry _ _ _ hlen hij q))
        apply Hle.trans
        simpa only [z,mul_comm (-d),Real.exp_nat_mul] using H'
      · simp only [ite_eq_right hij,mul_zero]
        simpa only [X,ent,ite_eq_right hij,abs_zero,Real.zero_rpow hq.ne',iid_const P hlaw.2] using (le_refl (0:ℝ))
    have Hp := iid_mono P hlaw.1 N _ (fun cs => t^q * ∑j,∑i,X j i cs) (fun cs _ =>
      physical_count_entries (h cs) (fun _ => (Real.exp_pos _).ne') N ht hq hq1)
    rw [iid_smul,iid_sum] at Hp
    simp_rw [iid_sum] at Hp
    apply Hp.trans
    calc t^q*(∑j,∑i,iid P N (X j i)) ≤ t^q*(∑_j:Fin N,K*(1/(1-z))) := by
           apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg ht.le _)
           apply sum_le_sum; intro j _
           calc _ ≤ ∑i:Fin N,K*(if j.val ≤ i.val then z^(i.val-j.val+1) else 0) := sum_le_sum (fun i _ => H j i)
                _ ≤ K*(1/(1-z)) := by rw [←mul_sum]; exact mul_le_mul_of_nonneg_left (geomColumn hz.le hz1 N j.val) hK.le
         _ = _ := by simp; ring
  have H := (offset_mono hlaw.1 a b _ _ hbnd).trans (le_of_eq (offset_const hQ.1.1 h0 h1 a b _))
  exact (div_le_iff₀ (by exact_mod_cast hN : 0<(N:ℝ))).mpr H

end C186B
