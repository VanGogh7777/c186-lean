/- SPDX-License-Identifier: Apache-2.0 -/
module
public import C186AH.Packing
public import C186AH.Box
public import C186L.ExpectedLower

@[expose] public section

noncomputable section
namespace C186AH
open Finset U8V C186F C186L C186B
variable {W : C186AG.Width}
theorem lower_at_size {Q : Cube W.n→ℝ} {r a b s t : ℝ}
    (hQ : law Q) (h0 : 0≤r) (h1 : r≤1)
    {K n m N : ℕ} (hn : 0<n) (hnbox : (W.n+1)+(W.n+1)*(K*(n+m+1))≤N)
    (ht : 0≤t) (hs : 2*Real.exp (-s)^2≤t^2) :
    K*(pLeft (weight Q r) (gain a b) n s*pRight (weight Q r) (gain a b) m s) ≤
      expCount (W:=W) Q r a b N t := by
  let P := weight Q r
  let u := gain (n:=W.n) a b
  let S := sites (W:=W) a b
  have hh := weight_law hQ h0 h1
  let v := (K:ℝ)*(pLeft P u n s*pRight P u m s)
  have ge (v : ℕ) : v≤(W.n+1)*v := Nat.le_mul_of_pos_left _ (by omega)
  have big := ge (K*(n+m+1))
  have en : K*(n+m+1)≤N := by omega
  have lawpair (k : Fin K) := pair_law P u hh (k.val*(n+m+1)) n m N s (by
    have e := Nat.mul_le_mul_right (n+m+1) (show k.val+1≤K from k.isLt)
    rw [Nat.add_mul,one_mul] at e; omega)
  have eq : iid P N (fun cs => ∑k : Fin K,if success u cs (k.val*(n+m+1)) n m s then (1:ℝ) else 0)=v := by
    rw [iid_sum]; simp only [lawpair,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,v]
  have lower (c : (Mark W.n)) (i : Fin (S c).length) : v≤ iid P N (fun cs => (svCount (boxD (hop (path (W:=W) a b c i cs)) N) t:ℝ)) := by
    rw [←eq]; apply iid_mono P hh.1 N _ _
    intro cs hcs
    let xs := (S c).drop i
    have slen (x : (Mark W.n)) : 1≤(S x).length ∧ (S x).length≤(W.n+1) := by have HH := sites_bounds (W:=W) a b x; dsimp [S]; omega
    have xo : xs.length≤(W.n+1) := by have HH := slen c; simp only [xs,List.length_drop]; omega
    have leN : N≤(xs++cs.flatMap S).length := by
      have H := enough_cells S (fun x => (slen x).1) cs; simp only [List.length_append]; omega
    have hh := count_groups (K:=K) (m:=m) xs S u slen (sites_sum (W:=W) a b) cs hn (by omega) (by omega) leN ht hs
    change (∑k : Fin K,if success u cs (k.val*(n+m+1)) n m s then (1:ℝ) else 0) ≤
      (svCount (boxD (hop (xs++cs.flatMap S)) N) t:ℝ)
    exact_mod_cast hh
  change v≤offsetAvg P a b _
  rw [←offset_const (W:=W) hQ h0 h1 a b v]
  exact offset_mono hh.1 a b _ _ lower


end C186AH
