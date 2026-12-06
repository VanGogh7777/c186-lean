/- SPDX-License-Identifier: Apache-2.0 -/
module
public import C186AH.Box
public import C186T.Stationary

@[expose] public section

noncomputable section
namespace C186AH
open Finset C186F C186B C186L C186T
variable {W : C186AG.Width}
def Ewin (P : (Mark W.n)→ℝ) (a b : ℝ) (n : ℕ) (G : List ℝ→ℝ) (c : (Mark W.n)) (i : ℕ) :=
  iid P n (fun cs => G (path (W:=W) a b c i cs))

def avg (P : (Mark W.n)→ℝ) (a b : ℝ) (n : ℕ) (G : List ℝ→ℝ) :=
  offsetAvg P a b (fun c i => Ewin P a b n G c i)

theorem w_extend {P : (Mark W.n)→ℝ} (hP : law P) (a b : ℝ) {n : ℕ} {G : List ℝ→ℝ}
    (loc : Local n G) (k : ℕ) (c : (Mark W.n)) (i : ℕ) :
    Ewin P a b (n+k) G c i=Ewin P a b n G c i := by
  unfold Ewin; rw [iid_append]
  apply iid_congr P hP n; intro pre hp
  apply (iid_congr P hP k _ (fun _ => _) ?_).trans (iid_const P hP.2 k _)
  intro tail _
  simp only [path,List.flatMap_append,←List.append_assoc]
  apply loc
  have H := enough_cells (sites (W:=W) a b) (fun c => (by have := (sites_bounds (W:=W) a b c).1; omega)) pre
  simp only [List.length_append]; omega

theorem local_drop {n s : ℕ} {G : List ℝ→ℝ} (h : Local n G) :
    Local (s+n) (fun xs => G (xs.drop s)) := by
  intro xs ys hs
  change G ((xs++ys).drop s)=G (xs.drop s)
  rw [List.drop_append_of_le_length (by omega : s≤xs.length)]
  apply h
  simp only [List.length_drop]; omega

private theorem telescope (f : ℕ→ℝ) (m : ℕ) :
    (∑i∈range m,f (i+1))=(∑i∈range m,f i)+f m-f 0 := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ,sum_range_succ,ih]; ring

/-- The length-biased offset sampling measure is invariant under one cell step
on any finite cylinder. The wrap term is integrated over one fresh iid mark. -/
theorem shift_one {P : (Mark W.n)→ℝ} (hP : law P) (a b : ℝ) {n : ℕ} {G : List ℝ→ℝ}
    (loc : Local n G) :
    avg P a b (n+1) (fun xs => G (xs.drop 1))=avg P a b n G := by
  let F := Ewin P a b (n+1) G
  let H := Ewin P a b n G
  let B := ∑c,P c * H c 0
  have extn (c : (Mark W.n)) (i : ℕ) : F c i=H c i := w_extend hP a b loc 1 c i
  have wrap (c : (Mark W.n)) : F c (sites (W:=W) a b c).length=B := by
    simp only [F,Ewin,path,List.drop_length,List.nil_append,iid,List.flatMap_cons,
      B,H,List.drop_zero]
  have move (c : (Mark W.n)) (i : Fin (sites (W:=W) a b c).length) :
      Ewin P a b (n+1) (fun xs => G (xs.drop 1)) c i=F c (i+1) := by
    unfold F Ewin
    congr 1; funext cs
    have enough : 1≤((sites (W:=W) a b c).drop (i:ℕ)).length := by
      simp only [List.length_drop]; have := i.isLt; omega
    simp only [path,List.drop_append_of_le_length enough,List.drop_drop]
  have inside (c : (Mark W.n)) :
      (∑i : Fin (sites (W:=W) a b c).length,Ewin P a b (n+1) (fun xs => G (xs.drop 1)) c i)=
      (∑i : Fin (sites (W:=W) a b c).length,H c i)+B-H c 0 := by
    simp_rw [move]
    rw [Fin.sum_univ_eq_sum_range (fun i => F c (i+1)),telescope,wrap]
    simp_rw [extn]; rw [Fin.sum_univ_eq_sum_range]
  unfold avg offsetAvg
  simp_rw [inside,mul_sub,mul_add,sum_sub_distrib,sum_add_distrib]
  change _ + (∑c,P c/(((W.n:ℝ)+1/2))*B) - (∑c,P c/(((W.n:ℝ)+1/2))*H c 0)=_
  have eq : (∑c,P c/(((W.n:ℝ)+1/2))*B) = (∑c,P c/(((W.n:ℝ)+1/2))*H c 0) := by
    calc _ = (∑c,P c)*B/(((W.n:ℝ)+1/2)) := by rw [sum_mul,sum_div]; apply sum_congr rfl; intro c _; ring
         _ = B/(((W.n:ℝ)+1/2)) := by rw [hP.2,one_mul]
         _ = _ := by unfold B; rw [sum_div]; apply sum_congr rfl; intro c _; ring
  rw [eq,add_sub_cancel_right]

/-- Stationarity for all deterministic finite displacements in precisely the
finite-list experiments used by expCount, with no infinite process assumed. -/
theorem shift_window {P : (Mark W.n)→ℝ} (hP : law P) (a b : ℝ) {n : ℕ} {G : List ℝ→ℝ}
    (loc : Local n G) (s : ℕ) :
    avg P a b (s+n) (fun xs => G (xs.drop s))=avg P a b n G := by
  induction s with
  | zero => simp
  | succ s ih =>
    have H := shift_one hP a b (local_drop (s:=s) loc)
    rw [Nat.succ_add]
    have xx : (fun xs : List ℝ => G (xs.drop (s+1))) = (fun xs => G ((xs.drop 1).drop s)) := by
      funext xs; rw [List.drop_drop,Nat.add_comm 1 s]
    rw [xx]; exact Eq.trans H ih

theorem avg_extend {P : (Mark W.n)→ℝ} (hP : law P) (a b : ℝ) {n : ℕ} {G : List ℝ→ℝ}
    (loc : Local n G) (k : ℕ) : avg P a b (n+k) G=avg P a b n G := by
  unfold avg
  simp_rw [w_extend hP a b loc k]

end C186AH
