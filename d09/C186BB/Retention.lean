module
public import C186BB.Chronology

@[expose] public section


/-! Retain the exact B336 ready starts, not a fresh set of sites with
the same count. Conditional first-moment counting allows arbitrary
dependence between the later contact events of different prefixes. -/
namespace C186BB
open Set MeasureTheory ProbabilityTheory C186AR C186AS C186AT C186AU C186AW C186AX C186BA
open scoped Classical ENNReal BigOperators C186AR C186AS
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 600000

def pickedIndices (C : Config R) (a : ℤ) (n : ℕ) (v : SparseWorld C) : Finset (Fin n) :=
  (bottomRuns C a n v.1).filter
    fun i=>prefixObserved C (renderSparse C v) (bottomChosen C a i.val v.1)=true

def pickedReady (C : Config R) (a : ℤ) (n : ℕ) (v : SparseWorld C) : Finset ℤ :=
  (pickedIndices C a n v).image fun i=>bottomChosen C a i.val v.1

theorem picked_ready_card (C : Config R) (a : ℤ) (n : ℕ) (v : SparseWorld C) :
    (pickedReady C a n v).card=physicalReadyCount C a n v.1 (renderSparse C v) := by
  unfold pickedReady physicalReadyCount
  apply Finset.card_image_of_injOn
  intro i hi j hj e
  have M := selected_start_injective C a n v.1
  have t := M (a₁:=⟨i,(Finset.mem_filter.mp hi).1⟩) (a₂:=⟨j,(Finset.mem_filter.mp hj).1⟩) e
  exact congrArg Subtype.val t

theorem picked_ready_meas (C : Config R) (a : ℤ) (n : ℕ) (y : ℤ) :
    MeasurableSet {v : SparseWorld C | y∈pickedReady C a n v} := by
  let g (i : Fin n) (v : SparseWorld C) := bottomRun C a i.val v.1
  let s (i : Fin n) (v : SparseWorld C) := bottomChosen C a i.val v.1
  let h (i : Fin n) (v : SparseWorld C) := prefixObserved C (renderSparse C v) (s i v)
  have mg (i : Fin n) : Measurable (g i) := (bottom_run_measurable C a i.val).comp measurable_fst
  have ms (i : Fin n) : Measurable (s i) := (bottom_chosen_meas C a i.val).comp measurable_fst
  have mh (i : Fin n) : Measurable (h i) :=
    switch_measurable (ms i) (fun y v=>prefixObserved C (renderSparse C v) y)
      (fun y=>(prefix_observed_meas C y).comp (renderSparse_measurable C))
  have E : {v : SparseWorld C | y∈pickedReady C a n v} =
      ⋃ i : Fin n,(g i ⁻¹' {true}) ∩ (h i ⁻¹' {true}) ∩ (s i ⁻¹' {y}) := by
    ext v
    simp only [pickedReady,pickedIndices,bottomRuns,Set.mem_ofPred_eq,Set.mem_iUnion,Set.mem_inter_iff,
      Set.mem_preimage,Set.mem_singleton_iff,Finset.mem_image,Finset.mem_filter,Finset.mem_univ,
      true_and,g,h,s]
  rw [E]
  exact MeasurableSet.iUnion fun i=>((mg i (measurableSet_singleton _)).inter
    (mh i (measurableSet_singleton _))).inter (ms i (measurableSet_singleton _))

theorem picked_ready_fit (C : Config R) (a : ℤ) (n N : ℕ) (fit : n*(3*C.width)≤N)
    (v : SparseWorld C) {y : ℤ} (m : y∈pickedReady C a n v) :
    CompletePrefix C v.1 y ∧ a≤y ∧ y+(C.width:ℤ)≤a+(N:ℤ) ∧
      ∀ i : Fin C.width,renderSparse C v (y+i.val)=some false := by
  obtain ⟨i,ii,rfl⟩ := Finset.mem_image.mp m
  obtain ⟨run,ok⟩ := Finset.mem_filter.mp ii
  let j : bottomRuns C a n v.1 := ⟨i,run⟩
  have fits := selected_window_fit C a n N fit v.1 j
  rw [prefixObserved,decide_eq_true_eq] at ok
  exact ⟨fits.1,fits.2.1,fits.2.2,ok⟩

def keptPicks {I : Type*} (C : Config R) (H : ℕ) (a : ℤ) (w : I→ℤ) (N : I→ℕ)
    (depth : ℕ→ℕ) (J K : ℕ) : Set (SelectedWorld C) :=
  { v | v.1∈physicallyReadyWorld C H a w N ∧
    ∀ j,∃ A : Finset ℤ,readyFloor C (N j)/2≤(A.card:ℝ) ∧
      ∀ x∈A,x∈pickedReady C (w j) (N j/(3*C.width)) v.1 ∧
        v.2∉afterTarget depth J K C.width x }

theorem kept_picks_meas {I : Type*} [Fintype I] (C : Config R) (H : ℕ) (a : ℤ)
    (w : I→ℤ) (N : I→ℕ) (depth : ℕ→ℕ) (J K : ℕ) :
    MeasurableSet (keptPicks C H a w N depth J K) := by
  let U (j : I) (x : ℤ) : Set (SelectedWorld C) :=
    (Prod.fst ⁻¹' {v | x∈pickedReady C (w j) (N j/(3*C.width)) v}) ∩
      (Prod.snd ⁻¹' (afterTarget depth J K C.width x)ᶜ)
  have mU (j : I) (x : ℤ) : MeasurableSet (U j x) :=
    (measurable_fst (picked_ready_meas C _ _ _)).inter
      (measurable_snd (after_target_meas _ _ _ _ _).compl)
  let W : Set (SelectedWorld C) := Prod.fst ⁻¹' physicallyReadyWorld C H a w N
  have E : keptPicks C H a w N depth J K = W ∩
    ⋂ j,⋃ A : Finset ℤ,⋃ (_ : readyFloor C (N j)/2≤(A.card:ℝ)),⋂ x : ℤ,⋂ (_ : x∈A),U j x := by
    ext v
    simp only [keptPicks,W,U,Set.mem_ofPred_eq,Set.mem_preimage,Set.mem_inter_iff,Set.mem_iUnion,
      Set.mem_iInter,Set.mem_compl_iff]
    constructor
    · rintro ⟨hv,h⟩
      exact ⟨hv,fun j=> by obtain ⟨A,lo,hs⟩ := h j;exact ⟨A,lo,hs⟩⟩
    · rintro ⟨hv,h⟩
      exact ⟨hv,fun j=> by obtain ⟨A,lo,hs⟩ := h j;exact ⟨A,lo,hs⟩⟩
  rw [E]
  exact (measurable_fst (physically_ready_world_meas C H a w N)).inter
    (MeasurableSet.iInter fun j=>MeasurableSet.iUnion fun A=>MeasurableSet.iUnion fun _=>
      MeasurableSet.iInter fun x=>MeasurableSet.iInter fun _=>mU j x)

private theorem half_survive {V : Type*} [MeasurableSpace V]
    (A : Finset ℤ) (late : ℤ→Set V) (z : V)
    (ok : z∉lostHalf A late) :
    (A.card:ℝ)/2≤((A.filter fun x=>z∉late x).card:ℝ) := by
  let keep := A.filter (fun x=>z∉late x)
  let bad := A.filter (fun x=>z∈late x)
  have c : (∑ i∈A,(late i).indicator (fun _=>2 : V→ℝ≥0∞) z) =
      (2:ℝ≥0∞)*(bad.card:ℝ≥0∞) := by
    rw [mul_comm,←nsmul_eq_mul,←Finset.sum_const,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    simp [Set.indicator]
  change ¬(A.card:ℝ≥0∞)≤_ at ok
  rw [c] at ok
  have h : 2*bad.card<A.card := by exact_mod_cast lt_of_not_ge ok
  have e : bad.card+keep.card=A.card := Finset.card_filter_add_card_filter_not (s:=A) (fun x=>z∈late x)
  have x : A.card≤2*keep.card := by omega
  have x' : (A.card:ℝ)≤2*(keep.card:ℝ) := by exact_mod_cast x
  change (A.card:ℝ)/2≤(keep.card:ℝ)
  linarith

/-- Relative retention of the actual selected set, conditional on
each realized target world. Summing expectations within a window
and a finite union across windows does not assume independent hits. -/
theorem native_kept_picks_probability {I : Type*} [Fintype I] (C : Config R) (H : ℕ) (a : ℤ)
    (w : I→ℤ) (N : I→ℕ) (depth : ℕ→ℕ) (J K : ℕ)
    (T : Measure (SparseWorld C)) (V : Measure LaterTape) [IsProbabilityMeasure V]
    (runs : ∀ j,0<N j/(3*C.width)) (e : ℝ≥0∞)
    (bound : ∀ x,V (afterTarget depth J K C.width x)≤e) :
    (1-∑ _j : I,2*e)*T (physicallyReadyWorld C H a w N) ≤
      (T.prod V) (keptPicks C H a w N depth J K) := by
  let A := physicallyReadyWorld C H a w N
  let B := keptPicks C H a w N depth J K
  let c : ℝ≥0∞ := 1-∑ _j : I,2*e
  let late := afterTarget depth J K C.width
  have mA : MeasurableSet A := physically_ready_world_meas C H a w N
  have mB : MeasurableSet B := kept_picks_meas C H a w N depth J K
  have lm (x : ℤ) : MeasurableSet (late x) := after_target_meas _ _ _ _ _
  have step (v : SparseWorld C) (va : v∈A) : c≤V (Prod.mk v ⁻¹' B) := by
    let P (j : I) := pickedReady C (w j) (N j/(3*C.width)) v
    have floor (j : I) : readyFloor C (N j)≤((P j).card:ℝ) := by
      rw [picked_ready_card]
      exact va.2.2 j
    have pos (j : I) : 0<(P j).card := by
      have n0 : (0:ℝ)<(N j/(3*C.width):ℕ) := by exact_mod_cast runs j
      have wp : (0:ℝ)<C.width := by exact_mod_cast C.positiveWidth
      have f : 0<readyFloor C (N j) := by
        unfold readyFloor
        exact div_pos (mul_pos prefix_fraction_pos n0) (by positivity)
      exact_mod_cast f.trans_le (floor j)
    let loss (j : I) := lostHalf (P j) late
    have mbad : MeasurableSet (⋃ j,loss j) := MeasurableSet.iUnion fun j=>
      lostHalf_measurable (P j) late lm
    have up : V (⋃ j,loss j)≤∑ _j : I,2*e := by
      apply (measure_iUnion_fintype_le V loss).trans
      exact Finset.sum_le_sum fun j _=>lostHalf_probability (P j) (pos j) V late lm e bound
    have low : c≤V (⋃ j,loss j)ᶜ := by
      rw [measure_compl mbad (measure_ne_top _ _),measure_univ]
      exact tsub_le_tsub_left up _
    apply low.trans (measure_mono ?_)
    intro z hz
    change v∈A ∧ _
    refine ⟨va,?_⟩
    intro j
    have gl : z∉lostHalf (P j) late := fun h=>hz (Set.mem_iUnion.mpr ⟨j,h⟩)
    let K := (P j).filter fun x=>z∉late x
    refine ⟨K,(div_le_div_of_nonneg_right (floor j) (by norm_num)).trans
      (half_survive (P j) late z gl),?_⟩
    exact fun x hx=>Finset.mem_filter.mp hx
  change c*T A≤(T.prod V) B
  rw [Measure.prod_apply mB,←lintegral_indicator_const mA]
  apply lintegral_mono
  intro v
  by_cases va : v∈A
  · rw [Set.indicator_of_mem va]
    exact step v va
  · rw [Set.indicator_of_notMem va]
    exact bot_le

def settledPrefixes {I : Type*} (C : Config R) (w : I→ℤ) (N : I→ℕ) : Set BinaryLine :=
  {z | ∀ j,∃ A : Finset ℤ,readyFloor C (N j)/2≤(A.card:ℝ) ∧
    (∀ x∈A,w j≤x ∧ x+(C.width:ℤ)≤w j+(N j:ℤ)) ∧
    (∀ x∈A,∀ y∈A,x<y→x+(C.width:ℤ)≤y) ∧
    (∀ x∈A,∀ i : Fin C.width,z (x+(i.val:ℤ))=false)}

theorem settled_prefixes_meas {I : Type*} [Fintype I] (C : Config R) (w : I→ℤ) (N : I→ℕ) :
    MeasurableSet (settledPrefixes C w N) := by
  let valid (j : I) (A : Finset ℤ) :=
    readyFloor C (N j)/2≤(A.card:ℝ) ∧
    (∀ x∈A,w j≤x ∧ x+(C.width:ℤ)≤w j+(N j:ℤ)) ∧
    (∀ x∈A,∀ y∈A,x<y→x+(C.width:ℤ)≤y)
  let U (A : Finset ℤ) : Set BinaryLine :=
    ⋂ x : ℤ,⋂ (_ : x∈A),⋂ i : Fin C.width,
      (fun z : BinaryLine=>z (x+(i.val:ℤ))) ⁻¹' {false}
  have M (A : Finset ℤ) : MeasurableSet (U A) :=
    MeasurableSet.iInter fun x=>MeasurableSet.iInter fun _=>MeasurableSet.iInter fun i=>
      (measurable_pi_apply (x+(i.val:ℤ))) (measurableSet_singleton _)
  have eq : settledPrefixes C w N=⋂ j,⋃ A : Finset ℤ,⋃ (_ : valid j A),U A := by
    ext z
    simp only [settledPrefixes,U,valid,Set.mem_ofPred_eq,Set.mem_iInter,Set.mem_iUnion,
      Set.mem_preimage,Set.mem_singleton_iff]
    constructor
    · intro h j
      obtain ⟨A,q,fit,sep,zero⟩ := h j
      exact ⟨A,⟨q,fit,sep⟩,zero⟩
    · intro h j
      obtain ⟨A,⟨q,fit,sep⟩,zero⟩ := h j
      exact ⟨A,q,fit,sep,zero⟩
  rw [eq]
  exact MeasurableSet.iInter fun j=>MeasurableSet.iUnion fun A=>MeasurableSet.iUnion fun _=>M A

private theorem kept_in_final {I : Type*} (C : Config R) (H : ℕ) (a : ℤ)
    (w : I→ℤ) (N : I→ℕ) (depth : ℕ→ℕ) (J K : ℕ) (K0 : 0<K) (Kd : K≤depth J) :
    keptPicks C H a w N depth J K ⊆ settledFromTarget C depth J K ⁻¹' settledPrefixes C w N := by
  intro v hv j
  obtain ⟨A,h,Aready⟩ := hv.2 j
  let n := N j/(3*C.width)
  have fit : n*(3*C.width)≤N j := Nat.div_mul_le_self _ _
  have native (x : ℤ) (hx : x∈A) := picked_ready_fit C (w j) n (N j) fit v.1 (Aready x hx).1
  refine ⟨A,h,fun x hx=>⟨(native x hx).2.1,(native x hx).2.2.1⟩,?_,?_⟩
  · intro x hx y hy xy
    by_contra! ov
    have no := (native x hx).1.2 y ⟨xy,ov⟩
    exact Bool.false_ne_true (no ▸ (native y hy).1.1)
  · intro x hx
    exact actual_native_paint_survives C depth J K C.width x K0 Kd v (Aready x hx).2
      (native x hx).2.2.2

/-- Transfer the relative retention of the original selected starts
to the exact grouped stationary settled material. -/
theorem native_selected_stationary_lower {I : Type*} [Fintype I] (C : Config R) {q H : ℕ}
    (hq : 0<q) (hS : C.width=2^q) (bit : BinaryRead q) (a : ℤ) (w : I→ℤ) (N : I→ℕ)
    (depth : ℕ→ℕ) (J K : ℕ) (K0 : 0<K) (Kd : K≤depth J)
    (D : ℕ→MarkLayer) (L : ℕ→ℕ→MarkLayer)
    (runs : ∀ j,0<N j/(3*C.width)) (e : ℝ≥0∞)
    (bound : ∀ x,((stackLaw D).prod (sparseGridLaw L)) (afterTarget depth J K C.width x)≤e) :
    let F := actualFields q hq C.width hS
    let T := sparseWorldLaw C (flaggedWordLaw F bit) (unflaggedCodeLaw F bit)
    (1-∑ _j : I,2*e)*T (physicallyReadyWorld C H a w N) ≤
      stationaryStack (mixedSchedule depth D (updateSparse L J K (originalEightMarked C q hq hS bit)))
        (settledPrefixes C w N) := by
  dsimp only
  let F := actualFields q hq C.width hS
  let T := sparseWorldLaw C (flaggedWordLaw F bit) (unflaggedCodeLaw F bit)
  let V := (stackLaw D).prod (sparseGridLaw L)
  have h := native_kept_picks_probability C H a w N depth J K T V runs e bound
  apply h.trans
  have law := selected_world_stationary_push C hq hS bit depth J K D L
  rw [←law,Measure.map_apply (settled_from_target_meas C depth J K) (settled_prefixes_meas C w N)]
  exact measure_mono (kept_in_final C H a w N depth J K K0 Kd)

end
end C186BB
