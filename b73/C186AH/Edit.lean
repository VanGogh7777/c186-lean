/- SPDX-License-Identifier: Apache-2.0 -/
module
public import C186AH.Box
public import C186Q.Edit

@[expose] public section

noncomputable section
namespace C186AH
open C186B C186L C186T C186F C186Q
variable {W : C186AG.Width}
private theorem K_zero (t : ℝ) (xs : List ℝ) : K 0 t xs=0 :=
  le_antisymm (by simpa using (K_cap 0 t xs).2) (K_cap 0 t xs).1

private theorem front (N : ℕ) {t : ℝ} (ht : 0≤t) (w xs : List ℝ) :
    |K N t (w++xs) - (K (min N w.length) t w + K (N-w.length) t xs)|≤1 := by
  by_cases e : N≤w.length
  · rw [Nat.sub_eq_zero_of_le e,min_eq_left e,K_zero, K_local N t w xs e]; simp
  · have e' : w.length ≤ N := by omega
    have H := count_defect w.length (N-w.length) ht (w++xs)
    rw [min_eq_right e']; simpa only [Nat.add_sub_of_le e',List.drop_left,K_local w.length t w xs le_rfl] using H

theorem block_edit {D : ℕ} (N : ℕ) {t : ℝ} (ht : 0≤t) (pre u v xs : List ℝ)
    (hu : u.length≤D) (hv : v.length≤D) :
    |K N t (pre++(u++xs))-K N t (pre++(v++xs))|≤2*(D:ℝ)+5 := by
  let n := N-pre.length
  have p := abs_le.mp (front N ht pre (u++xs))
  have q := abs_le.mp (front N ht pre (v++xs))
  have U := abs_le.mp (front n ht u xs)
  have V := abs_le.mp (front n ht v xs)
  have E := abs_le.mp (endpoint_change ht xs (m:=n-u.length) (n:=n-v.length) (d:=D)
    (by omega) (by omega))
  have hU := K_cap (min n u.length) t u
  have hV := K_cap (min n v.length) t v
  have bu : ((min n u.length:ℕ):ℝ)≤D := by exact_mod_cast (show min n u.length≤D by omega)
  have bv : ((min n v.length:ℕ):ℝ)≤D := by exact_mod_cast (show min n v.length≤D by omega)
  dsimp only [n] at *

  apply abs_le.mpr; constructor <;> linarith only [p.1,p.2,q.1,q.2,U.1,U.2,V.1,V.2,E.1,E.2,hU.1,hU.2,hV.1,hV.2,bu,bv]

theorem one_mark_edit (N : ℕ) {t : ℝ} (ht : 0≤t) (a b : ℝ) (init : List ℝ)
    (pre tail : List (Mark W.n)) (c d : (Mark W.n)) :
    |K N t (init++(pre++c::tail).flatMap (sites (W:=W) a b))-
     K N t (init++(pre++d::tail).flatMap (sites (W:=W) a b))| ≤ 2*((W.n:ℝ)+1)+5 := by
  simpa only [Nat.cast_add,Nat.cast_one,List.flatMap_append,List.flatMap_cons,List.append_assoc] using
    block_edit N ht (init++pre.flatMap (sites (W:=W) a b)) (sites (W:=W) a b c) (sites (W:=W) a b d)
      (tail.flatMap (sites (W:=W) a b)) (sites_bounds (W:=W) a b c).2 (sites_bounds (W:=W) a b d).2

end C186AH
