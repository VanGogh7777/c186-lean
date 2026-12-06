/- SPDX-License-Identifier: Apache-2.0 -/
module
public import C186L.Groups

@[expose] public section


noncomputable section
namespace C186L
open C186B C186F U8V Finset
variable {A : Type*} [Fintype A]

theorem iid_congr (P : A→ℝ) (hP : law P) (n : ℕ) (F G : List A→ℝ)
    (h : ∀xs,xs.length=n→F xs=G xs) : iid P n F=iid P n G :=
  le_antisymm (iid_mono _ hP.1 n _ _ (fun xs hx => (h xs hx).le))
    (iid_mono _ hP.1 n _ _ (fun xs hx => (h xs hx).ge))

theorem iid_append (P : A→ℝ) (k n : ℕ) (F : List A→ℝ) :
    iid P (k+n) F=iid P k (fun pre => iid P n (fun tail => F (pre++tail))) := by
  induction k generalizing F with
  | zero => simp [iid]
  | succ k ih => simp only [Nat.succ_add,iid,ih,List.cons_append]

def pLeft (P u : A→ℝ) (n : ℕ) (s : ℝ) := mass P n (fun xs => s≤total u xs)
def pRight (P u : A→ℝ) (m : ℕ) (s : ℝ) := mass P m (fun xs => total u xs≤ -s)

theorem pair_law (P u : A→ℝ) (hP : law P) (k n m N : ℕ) (s : ℝ) (hh : k+n+m≤N) :
    iid P N (fun cs => if success u cs k n m s then (1:ℝ) else 0)=pLeft P u n s*pRight P u m s := by
  let R := N-(k+n+m)
  rw [show N=k+(n+(m+R)) by dsimp [R]; omega,iid_append]
  apply (iid_congr P hP k _ (fun _ => pLeft P u n s*pRight P u m s) ?_).trans (iid_const P hP.2 k _)
  intro pre hp
  rw [iid_append]
  have eql := iid_congr P hP n (fun L => iid P (m+R) (fun tail => if success u (pre++(L++tail)) k n m s then 1 else 0)) (fun L => (pRight P u m s)*(if s≤total u L then 1 else 0)) (by
    intro L hL
    rw [iid_append]
    apply (iid_congr P hP m _ (fun M => (if s≤total u L then 1 else 0)*(if total u M≤ -s then 1 else 0)) ?_).trans
      (by rw [iid_smul]; unfold pRight mass; ring)
    intro M hM
    apply (iid_congr P hP R _ (fun _ => _) ?_).trans (iid_const P hP.2 R _)
    intro F _
    have el : chunk (pre++(L++(M++F))) k n=L := by
      rw [chunk,←hp,List.drop_left,←hL,List.take_left]
    have er : chunk (pre++(L++(M++F))) (k+n) m=M := by
      rw [chunk,←List.drop_drop,←hp,List.drop_left,←hL,List.drop_left,←hM,List.take_left]
    simp only [success,el,er]; split_ifs <;> aesop)
  rw [eql,iid_smul]; unfold pLeft mass; ring

theorem lower_at_size {Q : Cube 12→ℝ} {r a b s t : ℝ}
    (hQ : law Q) (h0 : 0≤r) (h1 : r≤1)
    {K n m N : ℕ} (hn : 0<n) (hnbox : 13+13*(K*(n+m+1))≤N)
    (ht : 0≤t) (hs : 2*Real.exp (-s)^2≤t^2) :
    K*(pLeft (cycleP Q r) (cycleU a b) n s*pRight (cycleP Q r) (cycleU a b) m s) ≤
      expCount Q r a b N t := by
  let P := cycleP Q r
  let u := cycleU a b
  let S := sites a b
  have hh := cycle_law hQ h0 h1
  let v := (K:ℝ)*(pLeft P u n s*pRight P u m s)
  have en : K*(n+m+1)≤N := by omega
  have lawpair (k : Fin K) := pair_law P u hh (k.val*(n+m+1)) n m N s (by
    have e := Nat.mul_le_mul_right (n+m+1) (show k.val+1≤K from k.isLt)
    rw [Nat.add_mul,one_mul] at e; omega)
  have eq : iid P N (fun cs => ∑k : Fin K,if success u cs (k.val*(n+m+1)) n m s then (1:ℝ) else 0)=v := by
    rw [iid_sum]; simp only [lawpair,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,v]
  have lower (c : Mark) (i : Fin (S c).length) : v≤ iid P N (fun cs => (svCount (boxD (hop (path a b c i cs)) N) t:ℝ)) := by
    rw [←eq]; apply iid_mono P hh.1 N _ _
    intro cs hcs
    let xs := (S c).drop i
    have slen (x : Mark) : 1≤(S x).length ∧ (S x).length≤13 := by have HH := sites_bounds a b x; dsimp [S]; omega
    have xo : xs.length≤13 := by have HH := slen c; simp only [xs,List.length_drop]; omega
    have leN : N≤(xs++cs.flatMap S).length := by
      have H := enough_cells S (fun x => (slen x).1) cs; simp only [List.length_append]; omega
    have hh := count_groups (K:=K) (m:=m) xs S u slen (sites_sum a b) cs hn (by omega) (by omega) leN ht hs
    change (∑k : Fin K,if success u cs (k.val*(n+m+1)) n m s then (1:ℝ) else 0) ≤
      (svCount (boxD (hop (xs++cs.flatMap S)) N) t:ℝ)
    exact_mod_cast hh
  change v≤offsetAvg P a b _
  rw [←offset_const hQ h0 h1 a b v]
  exact offset_mono hh.1 a b _ _ lower

end C186L
