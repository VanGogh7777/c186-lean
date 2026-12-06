/- SPDX-License-Identifier: Apache-2.0 -/
module
public import C186L.Count
public import C186L.Tilt
public import C186B.Expected

@[expose] public section


/-! A box of deterministic cell length, with trials indexed by deterministic
renewal indices. We never condition an iid product on the observed cell length. -/
noncomputable section
namespace C186L
open Finset C186F C186B U8V
variable {A : Type*}
def chunk (cs : List A) (k n : ℕ) := (cs.drop k).take n
def pos (xs : List ℝ) (S : A→List ℝ) (cs : List A) (k : ℕ) :=
  xs.length+((cs.take k).flatMap S).length

theorem cut_chunk (cs : List A) (k n : ℕ) :
    cs.take k ++ chunk cs k n=cs.take (k+n) := by
  simpa [chunk,Nat.add_comm] using (List.take_add (l:=cs) (i:=k) (j:=n)).symm

theorem pos_add (xs : List ℝ) (S : A→List ℝ) (cs : List A) (k n : ℕ) :
    pos xs S cs (k+n)=pos xs S cs k+((chunk cs k n).flatMap S).length := by
  simp [pos,←cut_chunk, List.flatMap_append,Nat.add_assoc]

theorem pos_mono (xs : List ℝ) (S : A→List ℝ) (cs : List A) {k n : ℕ} (h : k≤n) :
    pos xs S cs k≤pos xs S cs n := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h; rw [pos_add]; omega

theorem chunk_sites (xs : List ℝ) (S : A→List ℝ) (cs : List A) (k n : ℕ) :
    (((xs++cs.flatMap S).drop (pos xs S cs k)).take ((chunk cs k n).flatMap S).length) =
      (chunk cs k n).flatMap S := by
  let pq := xs++(cs.take k).flatMap S
  let mid := (chunk cs k n).flatMap S
  have e : xs++cs.flatMap S = pq++(mid++((cs.drop k).drop n).flatMap S) := by
    dsimp [pq,mid,chunk]
    rw [←List.flatMap_append, List.take_append_drop,
      List.append_assoc xs,←List.flatMap_append,List.take_append_drop]
  rw [e,show pos xs S cs k=pq.length by simp [pos,pq],List.drop_left,List.take_left]

theorem length_flat_bounds (S : A→List ℝ) {c d : ℕ}
    (hb : ∀x,c≤(S x).length ∧ (S x).length≤d) (cs : List A) :
    c*cs.length≤(cs.flatMap S).length ∧ (cs.flatMap S).length≤d*cs.length := by
  induction cs with
  | nil => simp
  | cons x xs ih => simp only [List.flatMap_cons,List.length_cons,List.length_append,Nat.mul_succ]; have := hb x; omega

def success (u : A→ℝ) (cs : List A) (k n m : ℕ) (s : ℝ) :=
  s≤total u (chunk cs k n) ∧ total u (chunk cs (k+n) m)≤ -s
instance (u : A→ℝ) (cs : List A) (k n m : ℕ) (s : ℝ) : Decidable (success u cs k n m s) :=
  inferInstanceAs (Decidable (_ ∧ _))

theorem count_groups (xs : List ℝ) (S : A→List ℝ) (u : A→ℝ)
    (len : ∀x,1≤(S x).length ∧ (S x).length≤13)
    (su : ∀x,(S x).sum=u x) (cs : List A) {K n m N : ℕ} (hn : 0<n)
    (enough : K*(n+m+1)≤cs.length) (box : xs.length+13*(K*(n+m+1))≤N)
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
    have uu := Nat.mul_le_mul_left 13 kk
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

end C186L
