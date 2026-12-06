/- SPDX-License-Identifier: Apache-2.0 -/
module
public import C186B.Box
public import U8V.V16SpacersToRayleigh

@[expose] public section


/-! Signed interface trial for a literal open bidiagonal box.
G is the potential of the inverse hopping. Site i increments G from i to i+1.
The left boundary is a physical row; the right residual disappears at the box edge. -/
noncomputable section
namespace C186L
open C186B U8V Finset
def potential (xs : List ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => potential xs n + xs[n]?.getD 0

def diag (G : ℕ → ℝ) (i : ℕ) := Real.exp (G i - G (i+1))

theorem physical_diag (xs : List ℝ) : diag (potential xs) = hop xs := by
  funext i; simp [diag,potential,hop]

def wave (G : ℕ → ℝ) (j i : ℕ) := (-1:ℝ)^i * Real.exp (G (i+1) - G (j+1))
def bump (G : ℕ → ℝ) (l j r i : ℕ) := if l≤ i ∧ i≤r then wave G j i else 0
def vec (N : ℕ) (G : ℕ → ℝ) (l j r : ℕ) : BoxE N :=
  WithLp.toLp 2 (fun i : Fin N => bump G l j r i)
def row (G : ℕ → ℝ) (l j r i : ℕ) :=
  diag G i * bump G l j r i + if 0< i then bump G l j r (i-1) else 0

theorem physical_row (N : ℕ) (G : ℕ → ℝ) (l j r : ℕ) (i : Fin N) :
    (boxD (diag G) N (vec N G l j r)) i = row G l j r i := by rfl

theorem sign_sq (i : ℕ) : ((-1:ℝ)^i)^2=1 := by
  rw [pow_right_comm]; norm_num

theorem mul_wave (G : ℕ → ℝ) (j i : ℕ) :
    diag G i*wave G j i = (-1:ℝ)^i*Real.exp (G i-G (j+1)) := by
  unfold diag wave; rw [mul_left_comm,←Real.exp_add]; congr 2; ring

theorem row_left (G : ℕ → ℝ) {l j r : ℕ} (h : l≤r) :
    row G l j r l = (-1:ℝ)^l*Real.exp (G l-G (j+1)) := by
  have z : (if 0<l then bump G l j r (l-1) else 0)=0 := by
    split_ifs with hl
    · simp [bump,show ¬l≤l-1 by omega]
    · rfl
  rw [row,z,add_zero,bump,ite_eq_left ⟨le_rfl,h⟩,mul_wave]

theorem row_right (G : ℕ → ℝ) {l j r : ℕ} (h : l≤r) :
    row G l j r (r+1)=wave G j r := by simp [row,bump,h]

theorem row_else (G : ℕ → ℝ) {l j r i : ℕ} (_hlr : l≤r) (hl : i≠l) (hr : i≠r+1) :
    row G l j r i = 0 := by
  by_cases ins : l≤ i ∧ i≤r
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i≠0)
    have ha : l≤k ∧ k≤r := by omega
    rw [row,ite_eq_left (by omega : 0<k.succ),show k.succ-1=k by omega]
    rw [bump,ite_eq_left ins,bump,ite_eq_left ha,mul_wave]
    simp only [wave,pow_succ]; ring
  · have notprev : 0< i → ¬(l≤ i-1 ∧ i-1≤r) := by omega
    rw [row,bump,ite_eq_right ins, mul_zero,zero_add]
    split_ifs with h
    · rw [bump,ite_eq_right (notprev h)]
    · rfl

theorem box_energy {N : ℕ} (v : BoxE N) : energy (fun i => v i)=‖v‖^2 := by
  have H := (EuclideanSpace.basisFun (Fin N) ℝ).sum_sq_norm_inner_right v
  simpa only [← OrthonormalBasis.repr_apply_apply,EuclideanSpace.basisFun_repr,
    Real.norm_eq_abs,sq_abs,energy] using H

theorem center_energy (G : ℕ → ℝ) {N l j r : ℕ} (hl : l≤j) (hr : j≤r) (hN : j<N) :
    1≤energy (fun i : Fin N => bump G l j r i) := by
  have h := single_le_sum (f:=fun i : Fin N => (bump G l j r i)^2)
    (fun i _ => sq_nonneg _) (mem_univ (⟨j,hN⟩:Fin N))
  simpa [bump,hl,hr,wave,sign_sq,energy] using h

theorem endpoint_energy (G : ℕ → ℝ) {N l j r : ℕ} (hlr : l≤r) :
    energy (fun i : Fin N => row G l j r i) ≤
      Real.exp (G l-G (j+1))^2+Real.exp (G (r+1)-G (j+1))^2 := by
  let A := Real.exp (G l-G (j+1))^2
  let B := Real.exp (G (r+1)-G (j+1))^2
  have row_sq (i : Fin N) : row G l j r i^2 =
      (if i.val=l then A else 0)+(if i.val=r+1 then B else 0) := by
    by_cases h : i.val=l
    · rw [h,row_left G hlr]; simp [A,mul_pow,sign_sq,show l≠r+1 by omega]
    by_cases h' : i.val=r+1
    · rw [h',row_right G hlr]; simp [B,wave,mul_pow,sign_sq,show r+1≠l by omega]
    simp [h,h',row_else G hlr h h']
  have spike (a : ℕ) (v : ℝ) (hv : 0≤v) : (∑i : Fin N,if i.val=a then v else 0)≤v := by
    by_cases h : a<N
    · simp [show ∀i : Fin N, (i.val=a) ↔ i=⟨a,h⟩ by intro i; exact ⟨fun e => Fin.ext e,fun e => congrArg Fin.val e⟩]
    · simp [show ∀i : Fin N,i.val≠a by intro i; omega,hv]
  simp only [energy,row_sq,sum_add_distrib]
  exact add_le_add (spike l A (sq_nonneg _)) (spike (r+1) B (sq_nonneg _))

/-- These are barriers in site inverse-log potential, not hypotheses about residuals,
eigenvalues or the existence of a quasimode. -/
theorem barrier_energy (G : ℕ → ℝ) {N l j r : ℕ} {s : ℝ}
    (hl : l≤j) (hr : j≤r) (hN : j<N)
    (left : s≤G (j+1)-G l) (right : s≤G (j+1)-G (r+1)) :
    energy (fun i : Fin N => row G l j r i) ≤
    (2*Real.exp (-s)^2)*energy (fun i : Fin N => bump G l j r i) := by
  have a := Real.exp_le_exp.mpr (by linarith only [left] : G l-G (j+1)≤ -s)
  have b := Real.exp_le_exp.mpr (by linarith only [right] : G (r+1)-G (j+1)≤ -s)
  have h := endpoint_energy (N:=N) (j:=j) G (hl.trans hr)
  have u := sq_le_sq' (by linarith [Real.exp_pos (G l-G (j+1)),Real.exp_pos (-s)]) a
  have v := sq_le_sq' (by linarith [Real.exp_pos (G (r+1)-G (j+1)),Real.exp_pos (-s)]) b
  have k := center_energy G hl hr hN
  nlinarith only [h,u,v,mul_le_mul_of_nonneg_left k (sq_nonneg (Real.exp (-s)))]
end C186L
