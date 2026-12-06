module
public import C186Pivot.GreedyScan

@[expose] public section

/-! Literal finite physical count, exact one input coordinate per
witness, with multiplicity at the threshold. -/
noncomputable section
namespace C186Pivot
open Classical Finset Module C186B C186L C186AO U8V
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

private def extend {N : ℕ} (x : BoxE N) (i : ℕ) : ℝ :=
  if hi : i < N then x ⟨i,hi⟩ else 0

private theorem extend_eq {N : ℕ} (x : BoxE N) {i : ℕ} (hi : i < N) :
    extend x i=x ⟨i,hi⟩ := dite_eq_left hi

private theorem input_energy {N : ℕ} (x : BoxE N) :
    energyRange 0 N (extend x)=‖x‖^2 := by
  rw [←box_energy x]
  unfold energyRange energy
  simp only [Nat.zero_add]
  rw [←Fin.sum_univ_eq_sum_range (fun i : ℕ=>(extend x i)^2)]
  exact Finset.sum_congr rfl fun i _=>by rw [extend_eq x i.isLt]

private theorem output_eq (h : ℕ→ℝ) {N : ℕ} (x : BoxE N) (i : Fin N) :
    out h (extend x) i.val=(boxD h N x) i := by
  change h i.val*extend x i.val+(if 0 < i.val then extend x (i.val-1) else 0)=
    h i.val*x i+(if 0 < i.val then x ⟨i.val-1,by have b:=i.isLt;omega⟩ else 0)
  rw [extend_eq x i.isLt]
  by_cases hi : 0 < i.val
  · rw [ite_eq_left hi,ite_eq_left hi]
    rw [extend_eq x (by have b:=i.isLt;omega)]
  · rw [ite_eq_right hi,ite_eq_right hi]

private theorem retained_energy_le (h : ℕ→ℝ) {N : ℕ} (x : BoxE N) (L : List Witness) :
    energyRange 0 N (keepOutput L (out h (extend x)))≤‖boxD h N x‖^2 := by
  rw [←box_energy]
  unfold energyRange energy
  simp only [Nat.zero_add]
  rw [←Fin.sum_univ_eq_sum_range (fun i : ℕ=>(keepOutput L (out h (extend x)) i)^2)]
  apply Finset.sum_le_sum
  intro i _
  unfold keepOutput
  split_ifs
  · rw [zero_pow (by decide : (2:ℕ)≠0)]
    exact sq_nonneg ((boxD h N x) i)
  · rw [output_eq h x]

private theorem count_from_scan (h : ℕ→ℝ) {t : ℝ} (tp : 0 < t) (w : ℕ→ℝ) {N : ℕ}
    (S : Scan h t w N 0 N) :
    svCount (boxD h N) t≤S.witness.length := by
  let coord (j : Fin S.witness.length) : Fin N :=
    ⟨S.witness[j].pivot,by
      have hd : S.witness[j]∈S.witness := List.getElem_mem j.isLt
      have B := S.bounds _ hd
      simpa only [Nat.zero_add] using B.2.2.2⟩
  let drop : BoxE N→ₗ[ℝ](Fin S.witness.length→ℝ) :=
    LinearMap.pi fun j=>PiLp.projₗ 2 (fun _ : Fin N=>ℝ) (coord j)
  have K := actual_K_upper (boxD h N) t drop (by
    intro x nx zero
    have zx : ∀ c∈S.witness,extend x c.pivot=0 := by
      intro c hc
      obtain ⟨j,jlt,he⟩ := List.mem_iff_getElem.mp hc
      let J : Fin S.witness.length := ⟨j,jlt⟩
      have eq : S.witness[J]=c := he
      subst c
      have E := congrFun zero J
      change x (coord J)=0 at E
      exact (extend_eq x (coord J).isLt).trans E
    have E := S.energy (extend x) (fun h=>by omega) zx
    rw [input_energy] at E
    have R := E.trans (retained_energy_le h x S.witness)
    have P := mul_pos (sq_pos_of_pos tp) (sq_pos_of_pos (norm_pos_iff.mpr nx))
    nlinarith only [R,P])
  simpa only [finrank_pi,Fintype.card_fin] using K

/-- Multiplicity is bounded by the number of distinct original forcing
labels, with a truly disjoint physical support for every label. The
forcing implication survives arbitrary changes outside its hull. -/
theorem deterministic_count_disjoint_witnesses (h : ℕ→ℝ) (hh : ∀ i,h i≠0)
    {t : ℝ} (tp : 0 < t) (w : ℕ→ℝ) (N : ℕ) (budget : admissibleWeights N w) :
    ∃ L : List Witness,
      svCount (boxD h N) t≤L.length ∧
      L.Pairwise (fun c d=>Disjoint c.hull d.hull ∧ c.label≠d.label ∧ c.pivot≠d.pivot) ∧
      ∀ c∈L,WitnessValid h t w N c ∧ c.last < N ∧ c.pivot < N ∧
      ∀ g : ℕ→ℝ,(∀ j∈c.hull,h j=g j) → labelFires g t w c.label := by
  obtain ⟨S⟩ := greedy_scan_exists h hh tp w N budget N 0 le_rfl
  refine ⟨S.witness,count_from_scan h tp w S,?_,?_⟩
  · have aux (L : List Witness) (hr : L.Pairwise (fun c d=>c.last < d.lo ∧ c.pivot < d.pivot))
        (hv : ∀c∈L,WitnessValid h t w N c) :
        L.Pairwise (fun c d=>Disjoint c.hull d.hull ∧ c.label≠d.label ∧ c.pivot≠d.pivot) := by
      induction L with
      | nil => exact .nil
      | cons c l ih =>
          obtain ⟨row,hs⟩ := List.pairwise_cons.mp hr
          apply List.pairwise_cons.mpr
          refine ⟨?_,ih hs (fun d hd=>hv d (List.mem_cons_of_mem c hd))⟩
          intro d hd
          have z := row d hd
          exact ⟨ordered_hulls_disjoint z.1,separated_distinct_labels (hv c (by simp)) z.1,z.2.ne⟩
    exact aux S.witness S.chron S.valid
  · intro c hc
    have v := S.valid c hc
    have b := S.bounds c hc
    refine ⟨v,by omega,by omega,?_⟩
    exact fun _ same=>label_forced tp.le v same

end C186Pivot
