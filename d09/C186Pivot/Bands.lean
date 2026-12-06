module
public import C186G.Schur
public import C186AO.GuardedModes
import Mathlib.Data.Nat.Log
import Mathlib.Algebra.BigOperators.Intervals

@[expose] public section

/-! Original dyadic classes of literal inverse intervals, normalized
by the physical singular-value threshold. -/
noncomputable section
namespace C186Pivot
open Classical Finset C186B U8V
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000

def scales (N : ℕ) : Finset ℕ := Finset.range (Nat.log 2 N+1)

def admissibleWeights (N : ℕ) (w : ℕ→ℝ) : Prop :=
  (∀ k∈scales N,0<w k) ∧ (∑ k∈scales N,w k)≤1/2

def lowerEnd (row : Bool) (e i : ℕ) : ℕ := if row then i else e
def upperEnd (row : Bool) (e i : ℕ) : ℕ := if row then e else i

def span (row : Bool) (e i : ℕ) : ℕ := upperEnd row e i-lowerEnd row e i+1

def sideMass (h : ℕ→ℝ) (t : ℝ) (row : Bool) (e i : ℕ) : ℝ :=
  t*|ent h (upperEnd row e i) (lowerEnd row e i)|

def bandSites (a n k : ℕ) (row : Bool) (e : ℕ) : Finset ℕ :=
  (Finset.Ico a (a+n)).filter fun i=>lowerEnd row e i≤upperEnd row e i ∧ Nat.log 2 (span row e i)=k

def bandMass (h : ℕ→ℝ) (t : ℝ) (a n k : ℕ) (row : Bool) (e : ℕ) : ℝ :=
  ∑ i∈bandSites a n k row e,sideMass h t row e i

def safe (h : ℕ→ℝ) (t : ℝ) (w : ℕ→ℝ) (N a n : ℕ) : Prop :=
  ∀ k∈scales N,∀ row e,e∈Finset.Ico a (a+n) → bandMass h t a n k row e≤w k

theorem safe_empty (h : ℕ→ℝ) (t : ℝ) (w : ℕ→ℝ) (N a : ℕ) : safe h t w N a 0 := by
  intro k hk row e he
  have x := Finset.mem_Ico.mp he
  omega

theorem band_width {n k : ℕ} (n0 : 0<n) (h : Nat.log 2 n=k) :
    2^k≤n ∧ n<2*2^k := by
  have l := Nat.pow_log_le_self 2 n0.ne'
  have u := Nat.lt_pow_succ_log_self (b:=2) (by decide) n
  rw [h] at l u
  rw [Nat.pow_succ,mul_comm] at u
  exact ⟨l,u⟩

theorem span_of_mem {a n k : ℕ} {row : Bool} {e i : ℕ} (hi : i∈bandSites a n k row e) :
    2^k≤span row e i ∧ span row e i<2*2^k := by
  apply band_width (by unfold span;omega)
  exact (Finset.mem_filter.mp hi).2.2

theorem sideMass_nonneg {t : ℝ} (ht : 0≤t) (h : ℕ→ℝ) (row : Bool) (e i : ℕ) :
    0≤sideMass h t row e i :=
  mul_nonneg ht (abs_nonneg _)

theorem bandMass_monotone {h : ℕ→ℝ} {t : ℝ} (ht : 0≤t) {a n b m k : ℕ}
    (left : b≤a) (right : a+n≤b+m) (row : Bool) (e : ℕ) :
    bandMass h t a n k row e≤bandMass h t b m k row e := by
  unfold bandMass
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro i hi
    obtain ⟨i1,i2⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr
      ⟨left.trans (Finset.mem_Ico.mp i1).1,(Finset.mem_Ico.mp i1).2.trans_le right⟩,i2⟩
  · intro i _ _
    exact sideMass_nonneg ht h row e i

theorem ent_shift (h : ℕ→ℝ) (a i j : ℕ) :
    ent (fun k=>h (a+k)) i j=ent h (a+i) (a+j) := by
  have q : a+j≤a+i ↔ j ≤ i := by omega
  unfold ent
  by_cases l : j ≤ i
  · simp only [l,q.mpr l,ite_true]
    rw [show a+i-(a+j)=i-j by omega, U8V.kernel_product,U8V.kernel_product]
    congr 1
    apply Finset.prod_congr rfl
    intro x _
    congr 1
    omega
  · simp [l,show ¬a+j≤a+i from fun h=>l (q.mp h)]

theorem ent_equal_on_interval {h g : ℕ→ℝ} {i j : ℕ} (le : j ≤ i)
    (agree : ∀ z∈Finset.Ico j (i+1),h z=g z) :
    ent h i j=ent g i j := by
  simp only [ent,le,ite_true,U8V.kernel_product]
  congr 1
  apply Finset.prod_congr rfl
  intro k hk
  apply agree
  have hh := Finset.mem_range.mp hk
  exact Finset.mem_Ico.mpr ⟨by omega,by omega⟩

theorem bandMass_eq_on {h g : ℕ→ℝ} {t : ℝ} {a n k : ℕ} {row : Bool} {e : ℕ}
    (he : e∈Finset.Ico a (a+n)) (agree : ∀ z∈Finset.Ico a (a+n),h z=g z) :
    bandMass h t a n k row e=bandMass g t a n k row e := by
  unfold bandMass
  apply Finset.sum_congr rfl
  intro i hi
  obtain ⟨hii,le,_⟩ := Finset.mem_filter.mp hi
  have hl : a≤lowerEnd row e i := by
    cases row <;> simp only [lowerEnd,Bool.false_eq_true,ite_false,ite_true]
    · exact (Finset.mem_Ico.mp he).1
    · exact (Finset.mem_Ico.mp hii).1
  have hu : upperEnd row e i<a+n := by
    cases row <;> simp only [upperEnd,Bool.false_eq_true,ite_false,ite_true]
    · exact (Finset.mem_Ico.mp hii).2
    · exact (Finset.mem_Ico.mp he).2
  unfold sideMass
  rw [ent_equal_on_interval le]
  intro z hz
  have b := Finset.mem_Ico.mp hz
  exact agree z (Finset.mem_Ico.mpr ⟨hl.trans b.1,by omega⟩)

theorem all_bands {h : ℕ→ℝ} {t : ℝ} {N a n : ℕ} (hn : n≤N)
    (row : Bool) {e : ℕ} (he : e∈Finset.Ico a (a+n)) :
    (∑ i∈Finset.Ico a (a+n),sideMass h t row e i)=∑ k∈scales N,bandMass h t a n k row e := by
  unfold bandMass bandSites
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases le : lowerEnd row e i≤upperEnd row e i
  · have hspan : span row e i≤n := by
      obtain ⟨h1,h2⟩ := Finset.mem_Ico.mp he
      obtain ⟨h3,h4⟩ := Finset.mem_Ico.mp hi
      cases row <;> simp only [span,lowerEnd,upperEnd,Bool.false_eq_true,ite_false,ite_true] at *
      all_goals omega
    have hk : Nat.log 2 (span row e i)∈scales N := by
      unfold scales
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (hspan.trans hn)))
    simp_rw [le,true_and]
    rw [Finset.sum_eq_single_of_mem (Nat.log 2 (span row e i)) hk]
    · simp
    · intro b _ nb
      exact ite_eq_right (Ne.symm nb)
  · have z : sideMass h t row e i=0 := by unfold sideMass ent; rw [ite_eq_right le,abs_zero,mul_zero]
    simp [le,z]

theorem safe_ends {h : ℕ→ℝ} {t : ℝ} {w : ℕ→ℝ} {N a n : ℕ} (hn : n≤N)
    (budget : admissibleWeights N w) (ok : safe h t w N a n) (row : Bool)
    {e : ℕ} (he : e∈Finset.Ico a (a+n)) :
    ∑ i∈Finset.Ico a (a+n),sideMass h t row e i≤1/2 := by
  rw [all_bands hn row he]
  exact (Finset.sum_le_sum fun k hk=>ok k hk row e he).trans budget.2

theorem sum_shift_fin (a n : ℕ) (f : ℕ→ℝ) :
    (∑i : Fin n,f (a+i.val))=∑i∈Finset.Ico a (a+n),f i := by
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ=>f (a+k)),Finset.sum_Ico_eq_sum_range,Nat.add_sub_cancel_left]

theorem safe_row_column {h : ℕ→ℝ} {t : ℝ} {w : ℕ→ℝ} {N a n : ℕ} (hn : n≤N)
    (budget : admissibleWeights N w) (ok : safe h t w N a n) :
    (∀ i : Fin n,∑ j : Fin n,t*|ent (fun k=>h (a+k)) i j|≤1/2) ∧
    (∀ j : Fin n,∑ i : Fin n,t*|ent (fun k=>h (a+k)) i j|≤1/2) := by
  constructor
  · intro i
    have e : a+i.val∈Finset.Ico a (a+n) := Finset.mem_Ico.mpr ⟨by omega,by have h:=i.isLt;omega⟩
    have fine := safe_ends hn budget ok true e
    rw [←sum_shift_fin] at fine
    simp_rw [ent_shift]
    exact fine
  · intro j
    have e : a+j.val∈Finset.Ico a (a+n) := Finset.mem_Ico.mpr ⟨by omega,by have h:=j.isLt;omega⟩
    have fine := safe_ends hn budget ok false e
    rw [←sum_shift_fin] at fine
    simp_rw [ent_shift]
    exact fine

end C186Pivot
