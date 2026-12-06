/- SPDX-License-Identifier: Apache-2.0 -/
module
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import C186B.Spectral
public import U8V.V12InverseKernel

@[expose] public section


noncomputable section
namespace C186B
open Finset U8V
abbrev BoxE (N : ℕ) := EuclideanSpace ℝ (Fin N)
def ent (h : ℕ → ℝ) (i j : ℕ) : ℝ :=
  if j ≤ i then inverseTail h j (i-j) else 0

theorem entry_row (h : ℕ → ℝ) (hh : ∀i,h i≠0) (i j : ℕ) :
    h i*ent h i j + (if 0 < i then ent h (i-1) j else 0) = if i=j then 1 else 0 := by
  cases i with
  | zero => cases j <;> simp [ent,inverseTail,hh]
  | succ i =>
    rcases lt_trichotomy j (i+1) with hj|hj|hj
    · have hj' : j ≤ i := by omega
      have hne : i+1≠j := by omega
      have hidx : i+1-j=(i-j)+1 := by omega
      have he : j+(i-j+1)=i+1 := by omega
      simp only [ent,ite_eq_left (by omega : j ≤ i+1),ite_eq_left (by omega : 0 < i+1),
        Nat.add_sub_cancel,ite_eq_left hj',ite_eq_right hne,hidx,inverseTail,he]
      field_simp [hh (i+1)]; ring
    · subst j; simp [ent,inverseTail,hh]
    · simp [ent,show ¬ j ≤ i+1 by omega,show ¬ j ≤ i by omega,show i+1≠j by omega]

def boxRaw (h : ℕ→ℝ) (N : ℕ) : (Fin N→ℝ)→ₗ[ℝ](Fin N→ℝ) where
  toFun x i := h i*x i + if 0 < i.val then x ⟨i.val-1, (Nat.sub_le i.val 1).trans_lt i.isLt⟩ else 0
  map_add' x y := by
    funext i
    change h i*(x i+y i)+(if 0 < i.val then x _+y _ else 0)=_
    simp only [Pi.add_apply]; split_ifs <;> ring
  map_smul' k x := by
    funext i; simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply]; split_ifs <;> ring

def boxD (h : ℕ→ℝ) (N : ℕ) : BoxE N→ₗ[ℝ]BoxE N :=
  letI : RingHomCompTriple (RingHom.id ℝ) (RingHom.id ℝ) (RingHom.id ℝ) :=
    RingHomCompTriple.ids
  (WithLp.linearEquiv (↑(2:ℕ) : ENNReal) ℝ _).symm.toLinearMap.comp
    ((boxRaw h N).comp (WithLp.linearEquiv (↑(2:ℕ) : ENNReal) ℝ _).toLinearMap)

/-- The original open-box singular count with a shared canonical finite-dimensional witness. -/
abbrev observedBoxCount (h : ℕ→ℝ) (N : ℕ) (t : ℝ) : ℕ :=
  letI : Module.Finite ℝ (BoxE N) := WithLp.instModuleFinite (↑(2:ℕ) : ENNReal) ℝ (Fin N → ℝ)
  svCount (boxD h N) t

def boxB (h : ℕ→ℝ) (N : ℕ) : BoxE N→ₗ[ℝ]BoxE N :=
  (EuclideanSpace.basisFun (Fin N) ℝ).toBasis.constr ℝ
    (fun j => WithLp.toLp 2 (fun i : Fin N => ent h i j))

theorem boxB_col (h : ℕ→ℝ) (N : ℕ) (i j : Fin N) :
    boxB h N (EuclideanSpace.basisFun (Fin N) ℝ j) i = ent h i j := by
  unfold boxB
  have h := (EuclideanSpace.basisFun (Fin N) ℝ).toBasis.constr_basis ℝ
    (fun j => WithLp.toLp 2 (fun i : Fin N => ent h i j)) j
  exact congrArg (fun x : BoxE N => x i) h

theorem physical_inverse (h : ℕ→ℝ) (hh : ∀i,h i≠0) (N : ℕ) (x : BoxE N) :
    boxB h N (boxD h N x)=x := by
  have R : (boxD h N).comp (boxB h N)=LinearMap.id := by
    apply (EuclideanSpace.basisFun (Fin N) ℝ).toBasis.ext
    intro j; ext i
    change h i*(boxB h N (EuclideanSpace.basisFun (Fin N) ℝ j) i) + (if 0 < i.val then boxB h N (EuclideanSpace.basisFun (Fin N) ℝ j) ⟨i.val-1,by omega⟩ else 0) = _
    simp_rw [boxB_col]
    rw [entry_row _ hh]
    simp [EuclideanSpace.basisFun_apply,PiLp.single_apply,Fin.ext_iff,eq_comm]
  exact LinearMap.congr_fun ((LinearMap.comp_eq_id_comm (f:=boxD h N) (g:=boxB h N)).mp R) x

/-- All singular values counted by svCount are positive for the literal open
box. Thus the older ≤ count is exactly the positive count, not a count including nullity. -/
theorem box_positive (h : ℕ→ℝ) (hh : ∀i,h i≠0) (N : ℕ) (i : SI (BoxE N)) :
    0 < (boxD h N).singularValues i := by
  have inj : Function.Injective (boxD h N) :=
    (show Function.LeftInverse (boxB h N) (boxD h N) from physical_inverse h hh N).injective
  exact ((boxD h N).injective_iff_forall_lt_finrank_singularValues_pos.mp inj) _ i.isLt

theorem physical_count_entries (h : ℕ→ℝ) (hh : ∀i,h i≠0) (N : ℕ)
    {t q : ℝ} (ht : 0<t) (hq : 0<q) (hq1 : q≤1) :
    (svCount (boxD h N) t:ℝ) ≤ t^q * ∑j : Fin N,∑i : Fin N,|ent h i j|^q := by
  simpa only [EuclideanSpace.basisFun_repr,boxB_col] using
    count_le_entries (EuclideanSpace.basisFun (Fin N) ℝ) _ _ (physical_inverse h hh N) ht hq hq1

/-- Literal site read, with harmless unity outside the material list (never
used when the box length is bounded by the sampled list length). -/
def hop (xs : List ℝ) (i : ℕ) : ℝ := Real.exp (-xs[i]?.getD 0)

theorem sum_take_drop (xs : List ℝ) (s j : ℕ) (h : s+j≤xs.length) :
    ((xs.drop s).take j).sum=∑k∈range j,xs[s+k]?.getD 0 := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hj : j<(xs.drop s).length := by simp only [List.length_drop]; omega
    have hj' : s+j<xs.length := by omega
    rw [List.take_succ_eq_append_getElem hj,List.sum_append,ih (by omega),sum_range_succ]
    simp [List.getElem_drop,List.getElem?_eq_getElem hj']

theorem powered_entry (xs : List ℝ) (i j : ℕ) (hi : i<xs.length) (hj : j ≤ i) (q : ℝ) :
    |ent (hop xs) i j|^q = Real.exp (q*((xs.drop j).take (i-j+1)).sum) := by
  rw [ent,ite_eq_left hj,abs_inverse_tail,sum_take_drop _ _ _ (by omega)]
  simp only [hop,abs_of_pos (Real.exp_pos _),←Real.exp_sum,Finset.sum_neg_distrib,
    one_div,←Real.exp_neg,neg_neg,←Real.exp_mul]
  congr 1; ring

end C186B
