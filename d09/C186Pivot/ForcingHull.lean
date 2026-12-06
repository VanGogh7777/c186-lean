module
public import C186Pivot.Bands

@[expose] public section

/-! One failed prefix has a nested common-endpoint inverse band.
Its longest term gives an exact forcing hull in the true 3-bin label. -/
noncomputable section
namespace C186Pivot
open Classical Finset C186B U8V
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2450000

structure Witness where
  lo : ℕ
  last : ℕ
  scale : ℕ
  pivot : ℕ
  row : Bool
  endpoint : ℕ
  deriving DecidableEq

def Witness.width (c : Witness) : ℕ := c.last-c.lo+1
def Witness.hull (c : Witness) : Finset ℕ := Finset.Ico c.lo (c.last+1)
def Witness.label (c : Witness) : ℕ×ℕ := (c.lo/(2^c.scale),c.scale)

structure WitnessValid (h : ℕ→ℝ) (t : ℝ) (w : ℕ→ℝ) (N : ℕ) (c : Witness) : Prop where
  ordered : c.lo ≤ c.last
  size : 2^c.scale ≤ c.width ∧ c.width < 2*2^c.scale
  scale_mem : c.scale∈scales N
  seen : c.endpoint∈c.hull
  violation : w c.scale < bandMass h t c.lo c.width c.scale c.row c.endpoint

def labelFires (h : ℕ→ℝ) (t : ℝ) (w : ℕ→ℝ) (tag : ℕ×ℕ) : Prop :=
  let a := tag.1*2^tag.2
  let n := 3*2^tag.2
  ∃ row e,e∈Finset.Ico a (a+n) ∧ w tag.2 < bandMass h t a n tag.2 row e

theorem hull_extent {c : Witness} (cb : c.lo ≤ c.last) :
    c.lo+c.width=c.last+1 := by unfold Witness.width;omega

private theorem bin_edges (k x : ℕ) :
    x/2^k*2^k ≤ x ∧ x < x/2^k*2^k+2^k := by
  have p : 0 < (2:ℕ)^k := by positivity
  refine ⟨Nat.div_mul_le_self _ _,?_⟩
  have h := Nat.lt_mul_div_succ x p
  rwa [Nat.mul_add,mul_one,mul_comm (2^k) (x/2^k)] at h

theorem label_forced {h g : ℕ→ℝ} {t : ℝ} (t0 : 0 ≤ t) {w : ℕ→ℝ} {N : ℕ} {c : Witness}
    (v : WitnessValid h t w N c) (same : ∀ j∈c.hull,h j=g j) :
    labelFires g t w c.label := by
  unfold labelFires Witness.label
  dsimp only
  have ext := hull_extent v.ordered
  have le := (bin_edges c.scale c.lo).1
  have up := (bin_edges c.scale c.lo).2
  have width := v.size.2
  have hi : c.lo+c.width ≤ c.lo/(2^c.scale)*2^c.scale+3*2^c.scale := by omega
  have old : c.endpoint∈Finset.Ico c.lo (c.lo+c.width) := by
    rw [ext]
    exact v.seen
  have new : c.endpoint∈Finset.Ico (c.lo/(2^c.scale)*2^c.scale)
      (c.lo/(2^c.scale)*2^c.scale+3*2^c.scale) := by
    have en := Finset.mem_Ico.mp old
    exact Finset.mem_Ico.mpr ⟨le.trans en.1,en.2.trans_le hi⟩
  refine ⟨c.row,c.endpoint,new,?_⟩
  have eq := bandMass_eq_on (t:=t) (k:=c.scale) (row:=c.row) old
    (fun j jmem=>same j (by unfold Witness.hull; rwa [ext] at jmem))
  exact (v.violation.trans_eq eq).trans_le (bandMass_monotone t0 le hi _ _)

theorem separated_distinct_labels {h : ℕ→ℝ} {t : ℝ} {w : ℕ→ℝ} {N : ℕ} {c d : Witness}
    (v : WitnessValid h t w N c) (apart : c.last < d.lo) : c.label≠d.label := by
  intro eq
  have k : c.scale=d.scale := congrArg Prod.snd eq
  have a : c.lo/2^c.scale=d.lo/2^c.scale := by
    have h := congrArg Prod.fst eq
    change c.lo/2^c.scale=d.lo/2^d.scale at h
    simpa only [←k] using h
  have ec := (bin_edges c.scale c.lo).1
  have ed := (bin_edges c.scale d.lo).2
  have b := hull_extent v.ordered
  have s := v.size.1
  rw [←a] at ed
  omega

theorem ordered_hulls_disjoint {c d : Witness} (apart : c.last < d.lo) :
    Disjoint c.hull d.hull := by
  apply Finset.disjoint_left.mpr
  intro x xc xd
  have l := Finset.mem_Ico.mp xc
  have u := Finset.mem_Ico.mp xd
  omega

/-- The support really forces a complete original three-bin test even
if the observation is extended past its end. No outside entries are
needed to certify a failed row/column band. -/
theorem failed_prefix_witness {h : ℕ→ℝ} {t : ℝ} (t0 : 0 ≤ t) {w : ℕ→ℝ}
    {N a n : ℕ} (budget : admissibleWeights N w)
    (bad : ¬safe h t w N a n) :
    ∃ c,WitnessValid h t w N c ∧ a ≤ c.lo ∧ c.last < a+n ∧ c.pivot=a+n-1 := by
  classical
  unfold safe at bad
  push Not at bad
  obtain ⟨k,hk,row,e,he,eq⟩ := bad
  let S := bandSites a n k row e
  have Sn : S.Nonempty := by
    by_contra! hempty
    have z : S=∅ := hempty
    change w k<∑ i∈S,sideMass h t row e i at eq
    rw [z,Finset.sum_empty] at eq
    exact (not_lt_of_ge (budget.1 k hk).le) eq
  cases row with
  | false =>
      let j := S.max' Sn
      have jm : j∈S := Finset.max'_mem S Sn
      have je := Finset.mem_filter.mp jm
      have el : e ≤ j := je.2.1
      have exactWidth : 2^k ≤ j-e+1 ∧ j-e+1 < 2*2^k := span_of_mem jm
      let c : Witness := ⟨e,j,k,a+n-1,false,e⟩
      have hwidth : e+(j-e+1)=j+1 := by omega
      have sub : S⊆bandSites e (j-e+1) k false e := by
        intro i hm
        obtain ⟨_,hi⟩ := Finset.mem_filter.mp hm
        have ej : e ≤ i := hi.1
        have ij : i ≤ j := Finset.le_max' S i hm
        exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨ej,by omega⟩,hi⟩
      have sum : bandMass h t a n k false e ≤ bandMass h t e (j-e+1) k false e := by
        exact Finset.sum_le_sum_of_subset_of_nonneg sub (fun i _ _=>sideMass_nonneg t0 _ _ _ _)
      have ve : WitnessValid h t w N c :=
        ⟨el,exactWidth,hk,(show e∈Finset.Ico e (j+1) from Finset.mem_Ico.mpr ⟨le_rfl,by omega⟩),eq.trans_le sum⟩
      exact ⟨c,ve,(Finset.mem_Ico.mp he).1,(Finset.mem_Ico.mp je.1).2,rfl⟩
  | true =>
      let j := S.min' Sn
      have jm : j∈S := Finset.min'_mem S Sn
      have je := Finset.mem_filter.mp jm
      have el : j ≤ e := je.2.1
      have exactWidth : 2^k ≤ e-j+1 ∧ e-j+1 < 2*2^k := span_of_mem jm
      let c : Witness := ⟨j,e,k,a+n-1,true,e⟩
      have hwidth : j+(e-j+1)=e+1 := by omega
      have sub : S⊆bandSites j (e-j+1) k true e := by
        intro i hm
        obtain ⟨_,hi⟩ := Finset.mem_filter.mp hm
        have ej : i ≤ e := hi.1
        have ij : j ≤ i := Finset.min'_le S i hm
        exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨ij,by omega⟩,hi⟩
      have sum : bandMass h t a n k true e ≤ bandMass h t j (e-j+1) k true e := by
        exact Finset.sum_le_sum_of_subset_of_nonneg sub (fun i _ _=>sideMass_nonneg t0 _ _ _ _)
      have ve : WitnessValid h t w N c :=
        ⟨el,exactWidth,hk,(show e∈Finset.Ico j (e+1) from Finset.mem_Ico.mpr ⟨el,by omega⟩),eq.trans_le sum⟩
      exact ⟨c,ve,(Finset.mem_Ico.mp je.1).1,(Finset.mem_Ico.mp he).2,rfl⟩

end C186Pivot
