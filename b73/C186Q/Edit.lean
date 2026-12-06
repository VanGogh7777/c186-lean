/- SPDX-License-Identifier: Apache-2.0 -/
module
public import C186Q.Rank

@[expose] public section

noncomputable section
namespace C186Q
open C186B C186L C186T C186F

private theorem K_zero (t : ℝ) (xs : List ℝ) : K 0 t xs=0 :=
  le_antisymm (by simpa using (K_cap 0 t xs).2) (K_cap 0 t xs).1

private theorem front (N : ℕ) {t : ℝ} (ht : 0≤t) (w xs : List ℝ) :
    |K N t (w++xs) - (K (min N w.length) t w + K (N-w.length) t xs)|≤1 := by
  by_cases e : N≤w.length
  · rw [Nat.sub_eq_zero_of_le e,min_eq_left e,K_zero, K_local N t w xs e]; simp
  · have e' : w.length ≤ N := by omega
    have H := count_defect w.length (N-w.length) ht (w++xs)
    rw [min_eq_right e']; simpa only [Nat.add_sub_of_le e',List.drop_left,K_local w.length t w xs le_rfl] using H

/-- Cost of changing a physical box endpoint, including the cut error. -/
theorem endpoint_change {t : ℝ} (ht : 0≤t) (xs : List ℝ) {m n d : ℕ}
    (h1 : m≤n+d) (h2 : n≤m+d) : |K m t xs-K n t xs|≤(d:ℝ)+1 := by
  have H (i j : ℕ) (ij : i≤j) (dd : j ≤ i+d) :
      |K j t xs-K i t xs|≤(d:ℝ)+1 := by
    have b := abs_le.mp (count_defect i (j-i) ht xs)
    rw [Nat.add_sub_of_le ij] at b
    have c := K_cap (j-i) t (xs.drop i)
    have h : ((j-i:ℕ):ℝ)≤d := by exact_mod_cast (show j-i≤d by omega)
    exact abs_le.mpr ⟨by linarith [b.1,c.1],by linarith [b.2,c.2]⟩
  rcases le_total n m with hi|hi
  · exact H _ _ hi h1
  · rw [abs_sub_comm]; exact H _ _ hi h2

/-- A whole variable-length physical cycle may be replaced. Trailing hopping
indices shift, so this is not a fixed-coordinate diagonal perturbation. -/
theorem block_edit (N : ℕ) {t : ℝ} (ht : 0≤t) (pre u v xs : List ℝ)
    (hu : u.length≤13) (hv : v.length≤13) :
    |K N t (pre++(u++xs))-K N t (pre++(v++xs))|≤50 := by
  let n := N-pre.length
  have p := abs_le.mp (front N ht pre (u++xs))
  have q := abs_le.mp (front N ht pre (v++xs))
  have U := abs_le.mp (front n ht u xs)
  have V := abs_le.mp (front n ht v xs)
  have E := abs_le.mp (endpoint_change ht xs (m:=n-u.length) (n:=n-v.length) (d:=13)
    (by omega) (by omega))
  have hU := K_cap (min n u.length) t u
  have hV := K_cap (min n v.length) t v
  have bu : ((min n u.length:ℕ):ℝ)≤13 := by exact_mod_cast (show min n u.length≤13 by omega)
  have bv : ((min n v.length:ℕ):ℝ)≤13 := by exact_mod_cast (show min n v.length≤13 by omega)
  dsimp only [n] at *
  norm_num at E
  apply abs_le.mpr; constructor <;> linarith only [p.1,p.2,q.1,q.2,U.1,U.2,V.1,V.2,E.1,E.2,hU.1,hU.2,hV.1,hV.2,bu,bv]

theorem one_mark_edit (N : ℕ) {t : ℝ} (ht : 0≤t) (a b : ℝ) (init : List ℝ)
    (pre tail : List Mark) (c d : Mark) :
    |K N t (init++(pre++c::tail).flatMap (sites a b))-
     K N t (init++(pre++d::tail).flatMap (sites a b))| ≤ 50 := by
  simpa only [List.flatMap_append,List.flatMap_cons,List.append_assoc] using
    block_edit N ht (init++pre.flatMap (sites a b)) (sites a b c) (sites a b d)
      (tail.flatMap (sites a b)) (sites_bounds a b c).2 (sites_bounds a b d).2
end C186Q
