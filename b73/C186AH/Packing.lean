/- SPDX-License-Identifier: Apache-2.0 -/
module
public import C186L.Groups

@[expose] public section

noncomputable section
namespace C186AH
open Finset U8V C186F C186L C186B
variable {A : Type*}
theorem count_groups {D : ℕ} (xs : List ℝ) (S : A→List ℝ) (u : A→ℝ)
    (len : ∀x,1≤(S x).length ∧ (S x).length≤D)
    (su : ∀x,(S x).sum=u x) (cs : List A) {K n m N : ℕ} (hn : 0<n)
    (enough : K*(n+m+1)≤cs.length) (box : xs.length+D*(K*(n+m+1))≤N)
    (full : N≤(xs++cs.flatMap S).length)
    {s t : ℝ} (ht : 0≤t) (hs : 2*Real.exp (-s)^2≤t^2) :
    (∑k : Fin K,if success u cs (k.val*(n+m+1)) n m s then 1 else 0) ≤
      svCount (boxD (hop (xs++cs.flatMap S)) N) t := by
  classical
  let w := n+m+1
  let P := pos xs S cs
  let good := fun k : Fin K => success u cs (k.val*w) n m s
  let I := {k : Fin K // good k}
  let a := fun k : I => k.1.val*w
  let L := fun k : I => P (a k)
  let J := fun k : I => P (a k+n)-1
  let R := fun k : I => P (a k+n+m)-1
  have ends (k : I) : a k+n+m+1≤K*w := by
    have h := Nat.mul_le_mul_right w (show k.1.val+1≤K from k.1.isLt)
    dsimp [a]; rw [Nat.add_mul,one_mul] at h; dsimp [w] at *; omega
  have slen (k d : ℕ) (e : k+d≤cs.length) : d≤((chunk cs k d).flatMap S).length := by
    have h := (length_flat_bounds S len (chunk cs k d)).1
    simp only [chunk,List.length_take,List.length_drop,one_mul,min_eq_left (show d≤cs.length-k by omega)] at h
    exact h
  have jump (k d : ℕ) (h : k+d≤cs.length) : P k+d≤P (k+d) := by
    dsimp [P]; rw [pos_add]; have hh := slen k d h; omega
  have mid (k : I) : L k<P (a k+n) := by
    have e := ends k; have q := jump (a k) n (by change K*w≤cs.length at enough; omega)
    dsimp [L]; omega
  have last (k : I) : P (a k+n)≤P (a k+n+m) := pos_mono xs S cs (by omega)
  have nn (k : I) : P (a k+n+m)≤N := by
    have e := ends k
    have H := (length_flat_bounds S len (cs.take (a k+n+m))).2
    have kk : (cs.take (a k+n+m)).length≤K*w := by simp only [List.length_take]; omega
    have uu := Nat.mul_le_mul_left D kk
    change xs.length + _ ≤ _
    dsimp [w] at e uu; omega
  have split (k k' : I) (h : k.1.val<k'.1.val) : P (a k+n+m)<L k' := by
    have e := ends k
    have q := jump (a k+n+m) 1 (by change K*w≤cs.length at enough; omega)
    have idx := Nat.mul_le_mul_right w (show k.1.val+1≤k'.1.val from h)
    rw [Nat.add_mul,one_mul] at idx
    have mono := pos_mono xs S cs (k:=a k+n+m+1) (n:=a k') (by dsimp [a,w] at *; omega)
    change P (a k+n+m+1)≤P (a k') at mono; change _ < P (a k'); omega
  have ss (l : List A) : (l.flatMap S).sum=total u l := by
    induction l with
    | nil => simp [total]
    | cons x l ih => simpa [total,List.sum_append,su] using congrArg (fun z => u x+z) ih
  have H := site_count (xs++cs.flatMap S) full L J R (s:=s) (t:=t)
    (fun k => by have := mid k; dsimp [J]; omega)
    (fun k => by have := last k; dsimp [J,R]; omega)
    (fun k => by have := mid k; have := last k; have := nn k; dsimp [R]; omega)
    (by intro k k' hd
        have ne : k.1.val≠k'.1.val := by intro e; exact hd (Subtype.ext (Fin.ext e))
        rcases lt_or_gt_of_ne ne with h|h
        · left; have := split k k' h; have := last k; have := mid k; dsimp [R]; omega
        · right; have := split k' k h; have := last k'; have := mid k'; dsimp [R]; omega)
    (by intro k
        have p := pos_add xs S cs (a k) n
        have q := mid k
        have sz : J k+1-L k=((chunk cs (a k) n).flatMap S).length := by change P (a k+n)=L k+_ at p; dsimp [J]; omega
        rw [sz,show L k=pos xs S cs (a k) by rfl,chunk_sites,ss]
        exact k.2.1)
    (by intro k
        have p := pos_add xs S cs (a k+n) m; have q := mid k; have t := last k
        have mid' : J k+1=pos xs S cs (a k+n) := by change _=P _; dsimp [J]; omega
        have sz : R k-J k=((chunk cs (a k+n) m).flatMap S).length := by change P (a k+n+m)=P (a k+n)+_ at p; dsimp [R,J]; omega
        rw [sz,mid',chunk_sites,ss]; exact k.2.2)
    ht hs
  simpa [I,good,w,Fintype.card_subtype] using H


end C186AH
