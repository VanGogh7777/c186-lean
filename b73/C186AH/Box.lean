/- SPDX-License-Identifier: Apache-2.0 -/
module
public import C186AH.Window
public import C186B.Expected

@[expose] public section

noncomputable section
namespace C186AH
open Finset C186F C186B U8V
variable {W : C186AG.Width}
def path (a b : ℝ) (c : (Mark W.n)) (i : ℕ) (cs : List (Mark W.n)) :=
  (sites (W:=W) a b c).drop i ++ cs.flatMap (sites (W:=W) a b)

/-- Rebase on any deterministic position in the *same* N-mark sample law.
Only the first fresh iid mark is integrated in the recursion, never a mark
conditional on a derived stopping count. -/
theorem shifted_windows {Q : Cube W.n → ℝ} {r a b q K d : ℝ}
    (hP : law (weight Q r))
    (hbase : ∀n j : ℕ,j≤n → ∀c i,markMoment Q r a b q n j c i ≤ K*Real.exp (-d*j))
    (n s j : ℕ) (hs : s+j≤n) (c : (Mark W.n)) (i : ℕ) (hi : i<(sites (W:=W) a b c).length) :
    iid (weight Q r) n (fun cs => Real.exp (q*((((path (W:=W) a b c i cs).drop s).take j).sum))) ≤
      K*Real.exp (-d*j) := by
  let S := sites (W:=W) a b
  let P := weight Q r
  induction n generalizing c i s with
  | zero =>
    have hs0 : s=0 := by omega
    subst s
    simpa [markMoment,path] using hbase 0 j (by omega) c i
  | succ n ih =>
    by_cases hsmall : s≤((S c).drop i).length
    · have Hs (cs : List (Mark W.n)) : (path (W:=W) a b c i cs).drop s =
          (S c).drop (i+s) ++ cs.flatMap S := by
        change (((S c).drop i) ++ cs.flatMap S).drop s = _
        rw [List.drop_append_of_le_length hsmall,List.drop_drop]
      simp_rw [Hs]
      exact hbase (n+1) j (by omega) c (i+s)
    · let k := s-((S c).drop i).length
      have hlen : 0<((S c).drop i).length := by change i<(S c).length at hi; simp only [List.length_drop]; omega
      have hk : k+j≤n := by dsimp [k]; omega
      have hsplit (c' : (Mark W.n)) (cs : List (Mark W.n)) :
          (path (W:=W) a b c i (c'::cs)).drop s = (path (W:=W) a b c' 0 cs).drop k := by
        change ((((S c).drop i)++(S c'++cs.flatMap S)).drop s) = _
        rw [show s=((S c).drop i).length+k by dsimp [k]; omega,List.drop_length_add_append]
        simp [path,S]
      change (∑c',P c'*iid P n _)≤_
      simp_rw [hsplit]
      calc _ ≤ ∑c',P c'*(K*Real.exp (-d*j)) := by
             apply sum_le_sum; intro c' _
             apply mul_le_mul_of_nonneg_left _ (hP.1 c')
             apply ih k hk c' 0
             have := (sites_bounds (W:=W) a b c').1; omega
           _ = _ := by rw [←sum_mul,hP.2,one_mul]

def expCount (Q : Cube W.n → ℝ) (r a b : ℝ) (N : ℕ) (t : ℝ) : ℝ :=
  offsetAvg (W:=W) (weight Q r) a b (fun c i => iid (weight Q r) N (fun cs =>
    (observedBoxCount (hop (path (W:=W) a b c i cs)) N t:ℝ)))


end C186AH
