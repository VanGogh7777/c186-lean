module
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

@[expose] public section

/-! The actual quartic block statistic of original C186 §08B.  Exact
coefficient expansion over an arbitrary finite set of integer sites.
Only distinct two- and four-site characters remain after centering. -/
noncomputable section
namespace C186AK
open Finset
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
variable {D : Type*} [DecidableEq D]

def spin (b : Bool) : ℝ := if b then -1 else 1
def walsh (s : Finset D) (x : D→Bool) : ℝ := ∏ i∈s, spin (x i)
def blockSum (s : Finset D) (x : D→Bool) : ℝ := ∑ i∈s,spin (x i)
def layer (s : Finset D) (k : ℕ) (x : D→Bool) : ℝ := ∑ t∈s.powersetCard k,walsh t x

theorem spin_sq (b : Bool) : spin b^2=1 := by cases b <;> norm_num [spin]
theorem spin_abs (b : Bool) : |spin b|=1 := by cases b <;> norm_num [spin]

theorem layer_zero (s : Finset D) (x : D→Bool) : layer s 0 x=1 := by
  simp [layer,walsh,powersetCard_zero]

theorem layer_one (s : Finset D) (x : D→Bool) : layer s 1 x=blockSum s x := by
  unfold layer blockSum
  rw [powersetCard_one,Finset.sum_map]
  simp [walsh]

theorem layer_succ_insert (s : Finset D) (x : D→Bool) (a : D) (ha : a∉s) (k : ℕ) :
    layer (insert a s) (k+1) x=layer s (k+1) x+spin (x a)*layer s k x := by
  let g := fun t : Finset D => insert a t
  have inj : Set.InjOn g (s.powersetCard k : Set (Finset D)) := by
    intro t ht u hu h
    have nt : a∉t := fun m => ha ((mem_powersetCard.mp ht).1 m)
    have nu : a∉u := fun m => ha ((mem_powersetCard.mp hu).1 m)
    have e := congrArg (fun t : Finset D => t.erase a) h
    simpa [g,erase_insert nt,erase_insert nu] using e
  have dis : Disjoint (s.powersetCard (k+1)) ((s.powersetCard k).image g) := by
    apply Finset.disjoint_left.mpr;intro t ht hh
    obtain ⟨p,_,rfl⟩:=Finset.mem_image.mp hh
    exact ha ((Finset.mem_powersetCard.mp ht).1 (Finset.mem_insert_self _ _))
  have eq : (insert a s).powersetCard (k+1)=(s.powersetCard (k+1))∪((s.powersetCard k).image g) := by
    ext t;rw [Finset.mem_union,Finset.mem_powersetCard]
    constructor
    · rintro ⟨sub,c⟩
      by_cases h : a∈t
      · right;refine Finset.mem_image.mpr ⟨t.erase a,Finset.mem_powersetCard.mpr ⟨?_,?_⟩,insert_erase h⟩
        · intro i hi
          rcases Finset.mem_insert.mp (sub (Finset.mem_of_mem_erase hi)) with rfl|h'
          · exact ((Finset.mem_erase.mp hi).1 rfl).elim
          · exact h'
        · rw [card_erase_of_mem h,c];simp
      · left;refine Finset.mem_powersetCard.mpr ⟨?_,c⟩
        intro i hi
        rcases Finset.mem_insert.mp (sub hi) with rfl|h'
        · exact (h hi).elim
        · exact h'
    · rintro (h|h)
      · exact ⟨(Finset.mem_powersetCard.mp h).1.trans (Finset.subset_insert _ _),(Finset.mem_powersetCard.mp h).2⟩
      · obtain ⟨u,hu,rfl⟩:=Finset.mem_image.mp h
        have hu' := Finset.mem_powersetCard.mp hu
        have nu : a∉u := fun m=>ha (hu'.1 m)
        exact ⟨Finset.insert_subset_insert _ hu'.1,by change (insert a u).card=k+1;rw [Finset.card_insert_of_notMem nu,hu'.2]⟩
  have val (t : Finset D) (ht : t∈s.powersetCard k) : walsh (g t) x=spin (x a)*walsh t x := by
    unfold g walsh
    rw [Finset.prod_insert (fun hm => ha ((Finset.mem_powersetCard.mp ht).1 hm))]
  rw [layer,eq,Finset.sum_union dis,Finset.sum_image inj,layer,layer,Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl val

theorem block_low_powers (s : Finset D) (x : D→Bool) :
    blockSum s x ^ 2=(s.card:ℝ)+2*layer s 2 x ∧
    blockSum s x ^ 3=(3*(s.card:ℝ)-2)*blockSum s x+6*layer s 3 x := by
  induction s using Finset.induction_on with
  | empty =>
    have h (n : ℕ) (hn : 0<n) : (∅ : Finset D).powersetCard n=∅ :=
      Finset.powersetCard_eq_empty.mpr (by simpa using hn)
    simp [blockSum,layer,h 2 (by decide),h 3 (by decide),h 4 (by decide)]
  | @insert a s ha ih =>
    have p := spin_sq (x a)
    have p3 : spin (x a)^3=spin (x a) := by rw [pow_succ,p,one_mul]
    have z : blockSum (insert a s) x=spin (x a)+blockSum s x := Finset.sum_insert ha
    rw [z,Finset.card_insert_of_notMem ha,Nat.cast_succ,
      layer_succ_insert s x a ha 1,layer_succ_insert s x a ha 2,layer_one]
    constructor
    · linear_combination ih.1+p
    · linear_combination ih.2+3*spin (x a)*ih.1+3*blockSum s x*p+p3

theorem exact_quartic (s : Finset D) (x : D→Bool) :
    blockSum s x ^ 4 = 3*(s.card:ℝ)^2-2*(s.card:ℝ)+
      (12*(s.card:ℝ)-16)*layer s 2 x+24*layer s 4 x := by
  induction s using Finset.induction_on with
  | empty =>
    have h (n : ℕ) (hn : 0<n) : (∅ : Finset D).powersetCard n=∅ :=
      Finset.powersetCard_eq_empty.mpr (by simpa using hn)
    simp [blockSum,layer,h 2 (by decide),h 3 (by decide),h 4 (by decide)]
  | @insert a s ha ih =>
    have h := block_low_powers s x
    have p := spin_sq (x a)
    have p3 : spin (x a)^3=spin (x a) := by rw [pow_succ,p,one_mul]
    have p4 : spin (x a)^4=1 := by rw [show (4:ℕ)=2*2 by decide,pow_mul,p];simp
    have z : blockSum (insert a s) x=spin (x a)+blockSum s x := Finset.sum_insert ha
    rw [z,Finset.card_insert_of_notMem ha,Nat.cast_succ,
      layer_succ_insert s x a ha 1,layer_succ_insert s x a ha 3,layer_one]
    linear_combination ih+4*spin (x a)*h.2+6*h.1+6*blockSum s x^2*p+4*blockSum s x*p3+p4

def pairCoeff (n : ℕ) : ℝ := if 2 ≤ n then (12*(n:ℝ)-16)/(n:ℝ)^4 else 0
def quadCoeff (n : ℕ) : ℝ := 24/(n:ℝ)^4
def quartic (s : Finset D) (x : D→Bool) : ℝ := pairCoeff s.card*layer s 2 x+quadCoeff s.card*layer s 4 x

def adjusted (s : Finset D) (ρ : ℝ) (x : D→Bool) : ℝ :=
  ρ^2*pairCoeff s.card*layer s 2 x+quadCoeff s.card*layer s 4 x

theorem pairCoeff_nonneg (n : ℕ) : 0≤pairCoeff n := by
  unfold pairCoeff;split
  · rename_i h
    have nn : (2:ℝ)≤n := by exact_mod_cast h
    exact div_nonneg (by linarith) (by positivity)
  · exact le_rfl

theorem quartic_centered (s : Finset D) (x : D→Bool) (hs : 0<s.card) :
    quartic s x=(blockSum s x/(s.card:ℝ))^4-(3*(s.card:ℝ)^2-2*(s.card:ℝ))/(s.card:ℝ)^4 := by
  have hn : (s.card:ℝ)≠0 := by exact_mod_cast hs.ne'
  have h : (pairCoeff s.card*layer s 2 x)*(s.card:ℝ)^4 =
      (12*(s.card:ℝ)-16)*layer s 2 x := by
    unfold pairCoeff;split
    · field_simp
    · have z : s.powersetCard 2=∅ := Finset.powersetCard_eq_empty.mpr (by omega)
      simp [layer,z]
  unfold quartic quadCoeff
  rw [div_pow]
  have q : (24 / (s.card:ℝ)^4 * layer s 4 x)*(s.card:ℝ)^4=24*layer s 4 x := by field_simp
  apply (mul_right_cancel₀ (pow_ne_zero 4 hn))
  rw [add_mul,h,q]
  have rr : (blockSum s x^4/(s.card:ℝ)^4-(3*(s.card:ℝ)^2-2*(s.card:ℝ))/(s.card:ℝ)^4)*(s.card:ℝ)^4 =
      blockSum s x^4-(3*(s.card:ℝ)^2-2*(s.card:ℝ)) := by field_simp
  rw [rr,exact_quartic]
  ring

end C186AK
