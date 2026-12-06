/- SPDX-License-Identifier: Apache-2.0 -/
module
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

@[expose] public section


/-! A finite iid block law, and a positive majorant summing over *all* prefix
lengths, not an expectation conditioned on the stopping length. -/
noncomputable section
namespace C186B
open Finset
variable {C : Type*} [Fintype C]

def iid (P : C → ℝ) : ℕ → (List C → ℝ) → ℝ
  | 0,F => F []
  | n+1,F => ∑ c,P c * iid P n (fun cs => F (c::cs))

theorem iid_mono (P : C → ℝ) (hP : ∀c,0 ≤ P c) (n : ℕ)
    (F G : List C → ℝ) (h : ∀cs,cs.length=n → F cs ≤ G cs) :
    iid P n F ≤ iid P n G := by
  induction n generalizing F G with
  | zero => exact h [] rfl
  | succ n ih =>
    apply sum_le_sum; intro c _
    apply mul_le_mul_of_nonneg_left _ (hP c)
    apply ih; intro cs hcs; exact h (c::cs) (by simp [hcs])

theorem iid_const (P : C → ℝ) (hn : ∑c,P c=1) (n : ℕ) (v : ℝ) :
    iid P n (fun _ => v)=v := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [iid,ih,←sum_mul,hn,one_mul]

theorem iid_add (P : C → ℝ) (n : ℕ) (F G : List C → ℝ) :
    iid P n (fun cs => F cs + G cs) = iid P n F + iid P n G := by
  induction n generalizing F G with
  | zero => rfl
  | succ n ih => simp only [iid,ih,mul_add,sum_add_distrib]

theorem iid_smul (P : C → ℝ) (n : ℕ) (v : ℝ) (F : List C → ℝ) :
    iid P n (fun cs => v*F cs)=v*iid P n F := by
  induction n generalizing F with
  | zero => rfl
  | succ n ih =>
    simp only [iid,ih,mul_sum]
    apply sum_congr rfl; intro c _; ring

/-- One plus every nonempty prefix product. This sum is taken pointwise,
before integrating the complete iid marks. -/
def cover (B : C → ℝ) : List C → ℝ
  | [] => 1
  | c::cs => 1+B c*cover B cs

omit [Fintype C] in
theorem cover_one (B : C → ℝ) (h : ∀c,0 ≤ B c) (cs : List C) : 1 ≤ cover B cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    exact le_add_of_nonneg_right (mul_nonneg (h c) (by linarith))

theorem iid_cover_bound (P B : C → ℝ) (hP : ∀c,0≤P c) (hn : ∑c,P c=1)
    (hB : ∀c,0≤B c) (ht : (∑c,P c*B c)<1) (n : ℕ) :
    iid P n (cover B) ≤ 1/(1-∑c,P c*B c) := by
  let t := ∑c,P c*B c
  have t0 : 0≤t := sum_nonneg (fun c _ => mul_nonneg (hP c) (hB c))
  have t1 : t<1 := ht
  change _ ≤ 1/(1-t)
  induction n with
  | zero => change 1 ≤ 1/(1-t); apply (le_div_iff₀ (by linarith)).mpr; linarith
  | succ n ih =>
    have recurrence : iid P (n+1) (cover B)=1+t*iid P n (cover B) := by
      change (∑c,P c*iid P n (fun cs => 1+B c*cover B cs))=_
      simp_rw [iid_add,iid_const P hn,iid_smul]
      simp only [mul_add,mul_one,sum_add_distrib,hn,←mul_assoc,←sum_mul,t]
    rw [recurrence]
    calc 1+t*iid P n (cover B) ≤ 1+t*(1/(1-t)) := by linarith only [mul_le_mul_of_nonneg_left ih t0]
         _ = 1/(1-t) := by field_simp [ne_of_gt (sub_pos.mpr t1)]; ring

/-- Discounted physical weight of a site list. If its length is j this is
the q-inverse hopping product times exp(d*j). The signs in xs are minus log h. -/
def pay (q d : ℝ) (xs : List ℝ) : ℝ :=
  Real.exp (q*xs.sum+d*xs.length)

theorem pay_nil (q d : ℝ) : pay q d []=1 := by simp [pay]
theorem pay_append (q d : ℝ) (xs ys : List ℝ) :
    pay q d (xs++ys)=pay q d xs*pay q d ys := by
  simp only [pay,List.sum_append,List.length_append,Nat.cast_add,←Real.exp_add]
  congr 1; ring

theorem pay_pos (q d : ℝ) (xs : List ℝ) : 0<pay q d xs := Real.exp_pos _

omit [Fintype C] in
/-- Drop the last-cycle selector. K bounds the right partial cycle; every
complete prefix is retained by the positive cover, irrespective of its count. -/
theorem take_cover (S : C → List ℝ) (q d K : ℝ) (hK : 1≤K)
    (hpart : ∀c i,pay q d ((S c).take i)≤K) (cs : List C) (j : ℕ) :
    pay q d ((cs.flatMap S).take j) ≤ K*cover (fun c => pay q d (S c)) cs := by
  let B := fun c => pay q d (S c)
  have hB (c : C) : 0≤ B c := (pay_pos ..).le
  induction cs generalizing j with
  | nil => simpa [cover,pay] using hK
  | cons c cs ih =>
    change pay q d (((S c)++ cs.flatMap S).take j) ≤ K*(1+B c*cover B cs)
    by_cases hj : j≤(S c).length
    · rw [List.take_append_of_le_length hj]
      apply (hpart c j).trans
      have h := cover_one B hB (c::cs)
      simpa only [cover,mul_one] using mul_le_mul_of_nonneg_left h (by linarith : 0≤K)
    · rw [List.take_append,List.take_of_length_le (by omega : (S c).length≤j),pay_append]
      have H := mul_le_mul_of_nonneg_left (ih (j-(S c).length)) (hB c)
      change B c*_ ≤ _ at H
      calc _ ≤ B c*(K*cover B cs) := H
           _ ≤ K*(1+B c*cover B cs) := by nlinarith only [show 0≤K by linarith]

omit [Fintype C] in
theorem initial_cover (S : C → List ℝ) (q d K : ℝ) (hK : 1≤K)
    (hpart : ∀c i,pay q d ((S c).take i)≤K) (l : List ℝ)
    (hl : ∀i,pay q d (l.take i)≤K) (cs : List C) (j : ℕ) :
    pay q d ((l++cs.flatMap S).take j) ≤ (K*K)*cover (fun c => pay q d (S c)) cs := by
  rw [List.take_append,pay_append]
  have h2 := take_cover S q d K hK hpart cs (j-l.length)
  have H := mul_le_mul (hl j) h2 (pay_pos ..).le (by linarith : 0≤K)
  simpa only [mul_assoc] using H

omit [Fintype C] in
theorem enough_cells (S : C → List ℝ) (h : ∀c,1≤(S c).length) (cs : List C) :
    cs.length≤(cs.flatMap S).length := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.length_cons,List.flatMap_cons,List.length_append]; have := h c; omega

/-- Uniform exponential decay for the literal deterministic j-cell window of an
initial suffix and n fresh iid cycles; n≥j only supplies enough cells. -/
theorem finite_prefix_bound (P : C → ℝ) (S : C → List ℝ) (q d K : ℝ)
    (hP : ∀c,0≤P c) (hn : ∑c,P c=1) (hS : ∀c,1≤(S c).length) (hK : 1≤K)
    (hpart : ∀c i,pay q d ((S c).take i)≤K)
    (ht : (∑c,P c*pay q d (S c))<1)
    (l : List ℝ) (hl : ∀i,pay q d (l.take i)≤K) {n j : ℕ} (hj : j≤n) :
    iid P n (fun cs => Real.exp (q*((l++cs.flatMap S).take j).sum)) ≤
    ((K*K)/(1-∑c,P c*pay q d (S c)))*Real.exp (-d*j) := by
  let B := fun c => pay q d (S c)
  let A := (K*K)*Real.exp (-d*j)
  have hA : 0 ≤ A := mul_nonneg (mul_self_nonneg K) (Real.exp_pos _).le
  have H := iid_mono P hP n (fun cs => Real.exp (q*((l++cs.flatMap S).take j).sum)) (fun cs => A*cover B cs) (fun cs hcs => by
    have len : j≤(l++cs.flatMap S).length := by
      have := enough_cells S hS cs; simp only [List.length_append]; omega
    have hh := initial_cover S q d K hK hpart l hl cs j
    have eq : Real.exp (q*((l++cs.flatMap S).take j).sum) =
        pay q d ((l++cs.flatMap S).take j)*Real.exp (-d*j) := by
      rw [pay,List.length_take_of_le len,←Real.exp_add]; congr 1; ring
    rw [eq]
    calc _ ≤ ((K*K)*cover B cs)*Real.exp (-d*j) := mul_le_mul_of_nonneg_right hh (Real.exp_pos _).le
         _ = A*cover B cs := by dsimp [A]; ring)
  rw [iid_smul] at H
  have hh := iid_cover_bound P B hP hn (fun _ => (pay_pos ..).le) ht n
  calc _ ≤ A*iid P n (cover B) := H
       _ ≤ A*(1/(1-∑c,P c*B c)) := mul_le_mul_of_nonneg_left hh hA
       _ = _ := by dsimp [A,B]; ring

end C186B
