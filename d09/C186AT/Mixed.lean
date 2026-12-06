module
public import C186AT.Stack
public import C186AT.Sparse
public import C186AT.Grain

@[expose] public section


/-! Genuine chronological mixed overwrite, grouping each original j's
dense layer followed by its actual finite list of sparse depths. Grouping
preserves the physical order, and does not condition on activation. -/
namespace C186AT
open Set Finset Filter MeasureTheory ProbabilityTheory C186AR C186AS
open scoped Classical ENNReal C186AR C186AS
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 5200000

local instance mixedPrimeTwo : Fact (Nat.Prime 2) := ⟨by decide⟩

def mergeMarkAt (a b : Option Bool) : Option Bool := b.or a
def mergeMark (w : MarkedLine×MarkedLine) : MarkedLine :=
  fun x=>mergeMarkAt (w.1 x) (w.2 x)

theorem mergeMark_measurable : Measurable mergeMark := by
  apply Measurable.of_eval
  intro x
  let f := fun w : MarkedLine×MarkedLine=>(w.1 x,w.2 x)
  have m : Measurable f := ((measurable_pi_apply x).comp measurable_fst).prodMk
    ((measurable_pi_apply x).comp measurable_snd)
  exact (measurable_of_finite (fun w : Option Bool×Option Bool=>mergeMarkAt w.1 w.2)).comp m

theorem grouping_exact_render (y : BinaryLine) (a b : MarkedLine) :
    overlay (y,mergeMark (a,b))=overlay (overlay (y,a),b) := by
  funext x
  change ((b x).or (a x)).getD (y x)=(b x).getD ((a x).getD (y x))
  cases b x <;> rfl

theorem mergeMark_stationary (A B : MarkLayer) :
    stationary ((A.law.prod B.law).map mergeMark) := by
  let _ := A.prob
  let _ := B.prob
  intro a
  have pa : MeasurePreserving (shift a) A.law A.law := ⟨shift_measurable a,A.shiftInvariant a⟩
  have pb : MeasurePreserving (shift a) B.law B.law := ⟨shift_measurable a,B.shiftInvariant a⟩
  have E : shift a ∘ mergeMark=mergeMark ∘ Prod.map (shift a) (shift a) := rfl
  rw [Measure.map_map (shift_measurable a) mergeMark_measurable,E,
    ←Measure.map_map mergeMark_measurable (pa.prod pb).measurable,(pa.prod pb).map_eq]

theorem merged_contact (A B : MarkLayer) (a : ℤ) (M : ℕ) :
    ((A.law.prod B.law).map mergeMark) (windowHit a M) ≤ A.risk M+B.risk M := by
  let _ := A.prob
  let _ := B.prob
  let U:=windowHit a M
  have mU := windowHit_measurable a M
  have H : mergeMark ⁻¹' U⊆(Prod.fst ⁻¹' U)∪(Prod.snd ⁻¹' U) := by
    intro w h
    obtain ⟨i,hi⟩:=h
    cases b : w.2 (a+(i.val:ℤ)) with
    | none =>
      left
      refine ⟨i,?_⟩
      simpa [mergeMark,mergeMarkAt,b] using hi
    | some v => exact Or.inr ⟨i,by simp [b]⟩
  rw [Measure.map_apply mergeMark_measurable mU]
  refine (measure_mono H).trans ((measure_union_le _ _).trans ?_)
  rw [←Measure.map_apply measurable_fst mU,←Measure.map_apply measurable_snd mU,
    Measure.map_fst_prod,Measure.map_snd_prod,measure_univ,measure_univ,one_smul,one_smul]
  exact add_le_add (A.touch a M) (B.touch a M)

def mergedLayer (A B : MarkLayer) : MarkLayer where
  law:=(A.law.prod B.law).map mergeMark
  prob:=by
    let _ := A.prob
    let _ := B.prob
    exact (Measure.isProbabilityMeasure_map_iff mergeMark_measurable.aemeasurable).2 inferInstance
  shiftInvariant:=mergeMark_stationary A B
  risk:=fun M=>A.risk M+B.risk M
  touch:=merged_contact A B

theorem masked_merge_integrate_old (μ : Measure MarkedLine) [IsProbabilityMeasure μ]
    (hf : MarkWalsh8 μ) (s : Finset ℤ) (hs : s.card ≤ 8) (z : MarkedLine) :
    (∫ w,maskedWalsh s (mergeMark (w,z)) ∂μ)=maskedWalsh s z := by
  let U := s.filter (fun i=>z i=none)
  let A := s.filter (fun i=>z i≠none)
  by_cases H : U.Nonempty
  · obtain ⟨i,hi⟩:=H
    have im := Finset.mem_filter.mp hi
    have z0 : maskedWalsh s z=0 := Finset.prod_eq_zero im.1 (by simp [im.2,markSign])
    rw [z0]
    have E (w : MarkedLine) : maskedWalsh s (mergeMark (w,z))=maskedWalsh U w*maskedWalsh A z := by
      unfold maskedWalsh
      rw [←Finset.prod_filter_mul_prod_filter_not (s:=s) (p:=fun i=>z i=none)]
      congr 1
      · apply Finset.prod_congr rfl
        intro k hk
        simp [mergeMark,mergeMarkAt,(Finset.mem_filter.mp hk).2]
      · apply Finset.prod_congr rfl
        intro k hk
        have h := (Finset.mem_filter.mp hk).2
        cases v : z k with
        | none => exact (h v).elim
        | some b => simp [mergeMark,mergeMarkAt,v,markSign]
    simp_rw [E]
    rw [integral_mul_const,hf U ⟨i,hi⟩ ((Finset.card_filter_le _ _).trans hs),zero_mul]
  · have N : ∀ i∈s,z i≠none := by
      intro i hi e
      exact H ⟨i,Finset.mem_filter.mpr ⟨hi,e⟩⟩
    have E (w : MarkedLine) : maskedWalsh s (mergeMark (w,z))=maskedWalsh s z := by
      apply Finset.prod_congr rfl
      intro i hi
      cases e : z i with
      | none => exact (N i hi e).elim
      | some b => simp [mergeMark,mergeMarkAt,markSign,e]
    simp_rw [E,integral_const,probReal_univ,one_smul]

theorem merged_layer_walsh (A B : MarkLayer) (a : MarkWalsh8 A.law) (b : MarkWalsh8 B.law) :
    MarkWalsh8 (mergedLayer A B).law := by
  let _ := A.prob
  let _ := B.prob
  intro s hn h8
  change (∫ w,maskedWalsh s w ∂((A.law.prod B.law).map mergeMark))=0
  rw [integral_map mergeMark_measurable.aemeasurable (maskedWalsh_measurable s).aestronglyMeasurable]
  have H : Integrable (fun w=>maskedWalsh s (mergeMark w)) (A.law.prod B.law) := by
    apply Integrable.of_bound (C:=1) ((maskedWalsh_measurable s).comp mergeMark_measurable).aestronglyMeasurable
    exact ae_of_all _ (fun w=>by
      change ‖maskedWalsh s (mergeMark w)‖ ≤ 1
      rw [Real.norm_eq_abs,maskedWalsh,Finset.abs_prod]
      simpa using Finset.prod_le_prod₀ (s:=s)
        (f:=fun x=>|markSign (mergeMark w x)|) (g:=fun _=>1)
        (fun _ _=>abs_nonneg _) (fun x _=>markSign_abs (mergeMark w x)))
  rw [integral_prod_symm _ H]
  simp_rw [masked_merge_integrate_old A.law a s h8]
  exact b s hn h8

def scaleBlock (d : MarkLayer) (s : ℕ → MarkLayer) : ℕ → MarkLayer
  | 0 => d
  | n+1 => mergedLayer (scaleBlock d s n) (s (n+1))

theorem scaleBlock_eight (d : MarkLayer) (s : ℕ → MarkLayer)
    (h : MarkWalsh8 d.law) (q : ∀ R,MarkWalsh8 (s R).law) (R : ℕ) :
    MarkWalsh8 (scaleBlock d s R).law := by
  induction R with
  | zero => exact h
  | succ R ih => exact merged_layer_walsh _ _ ih (q (R+1))

def positiveDepths (n : ℕ) : Finset ℕ := (Finset.range n).map ⟨Nat.succ,Nat.succ_injective⟩

theorem scaleBlock_risk (d : MarkLayer) (s : ℕ → MarkLayer) (n M : ℕ) :
    (scaleBlock d s n).risk M=d.risk M+∑ R∈positiveDepths n,(s R).risk M := by
  unfold positiveDepths
  simp only [Finset.sum_map]
  induction n with
  | zero => simp [scaleBlock]
  | succ n ih =>
    rw [Finset.sum_range_succ]
    change (scaleBlock d s n).risk M+(s (n+1)).risk M=_
    rw [ih,add_assoc]
    rfl

def mixedSchedule (depth : ℕ → ℕ) (D : ℕ → MarkLayer) (S : ℕ → ℕ → MarkLayer) : ℕ → MarkLayer :=
  fun j=>scaleBlock (D j) (S j) (depth j)

theorem mixed_literal_summable (depth : ℕ → ℕ) (D : ℕ → MarkLayer) (S : ℕ → ℕ → MarkLayer)
    (hD : (∑' j,(D j).risk 1)≠∞)
    (hS : (∑' j,∑ R∈positiveDepths (depth j),(S j R).risk 1)≠∞) :
    (∑' j,(mixedSchedule depth D S j).risk 1)≠∞ := by
  simp_rw [mixedSchedule,scaleBlock_risk,ENNReal.tsum_add]
  exact ENNReal.add_ne_top.mpr ⟨hD,hS⟩

theorem dense_native_risks_summable {bstar ξ : ℝ} (h : bstar∈Icc (0:ℝ) 1) (hξ : 0 ≤ ξ)
    (Q : (j : ℕ) → Measure (Grain (denseWidth j))) [∀ j,IsProbabilityMeasure (Q j)] :
    (∑' j,(denseSchedule h hξ Q j).risk 1)≠∞ := by
  have hb:=h.1
  rw [tsum_eq_zero_add' ENNReal.summable]
  refine ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,?_⟩
  have U : (∑' k,(denseSchedule h hξ Q (k+1)).risk 1) ≤ ENNReal.ofReal (((1+1)*bstar)/(1:ℕ)) := by
    refine (ENNReal.tsum_le_tsum (fun k=>ENNReal.ofReal_le_ofReal ?_)).trans
      (weighted_square_tail ((1+1)*bstar) (by positivity) 1 (by decide))
    rw [add_comm k 1]
    have e := dense_scaled_risk bstar ξ 1 h.1 hξ (j:=1+k) (M:=1)
      (by push_cast; linarith [Nat.cast_nonneg (α:=ℝ) k])
    simpa [Nat.cast_add,denseTheta] using e
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top U

theorem finite_prefix_ennreal_not_top (F : ℕ→ℝ≥0∞) (finite : ∀ j,F j≠∞) (J : ℕ)
    (h : (∑' k,F (J+k))≠∞) : (∑' j,F j)≠∞ := by
  induction J generalizing F with
  | zero => simpa using h
  | succ J ih =>
    rw [tsum_eq_zero_add' ENNReal.summable]
    refine ENNReal.add_ne_top.mpr ⟨finite 0,?_⟩
    apply ih (fun j=>F (j+1)) (fun j=>finite (j+1))
    simpa only [Nat.succ_eq_add_one,add_right_comm J 1] using h

theorem sparse_native_risks_summable (C : (j R : ℕ) → Config R) (q : ℕ → ℕ)
    (hq : ∀ j,0 < q j) (hS : ∀ j R,(C j R).width=2^q j) (bit : (j : ℕ) → BinaryRead (q j))
    (depth : ℕ → ℕ) (b0 : ℝ) (hb : 0 ≤ b0) (J : ℕ) (hJ : 2 ≤ J)
    (width : ∀ j R,J ≤ j → R∈positiveDepths (depth j) → (C j R).width=sparseWidth j)
    (cap : ∀ j R,J ≤ j → R∈positiveDepths (depth j) → ((C j R).delta:ℝ) ≤ 
      sparseBudget b0 j R*(1+(sparseWidth j:ℝ))^(-(C j R).eta)) :
    (∑' j,∑ R∈positiveDepths (depth j),(originalSparseFamily C q hq hS bit j R).risk 1)≠∞ := by
  let L := originalSparseFamily C q hq hS bit
  let D j := if J ≤ j then positiveDepths (depth j) else ∅
  let δ j R : ℝ := (C j R).delta
  have d (j R : ℕ) (m : R∈D j) : 0 ≤ δ j R ∧ δ j R ≤ sparseBudget b0 j R := by
    by_cases h : J ≤ j
    · have m' : R∈positiveDepths (depth j) := by simpa [D,h] using m
      exact ⟨(C j R).delta.property.1,sparseBudget_of_literal_cap hb (C j R).eta0 (cap j R h m')⟩
    · simp [D,h] at m
  have fin (j : ℕ) : (∑ R∈positiveDepths (depth j),(L j R).risk 1)≠∞ := by
    apply ENNReal.sum_ne_top.mpr
    intro i m
    exact ENNReal.ofReal_ne_top
  have hm : ((1:ℕ):ℝ) ≤ 1*(J:ℝ) := by
    rw [one_mul]
    exact_mod_cast (by omega : 1 ≤ J)
  have Z := sparse_moving_guard_budget D δ b0 1 hb (by norm_num) (J:=J) (M:=1) hJ hm d
  let F := fun j=>∑ R∈positiveDepths (depth j),(L j R).risk 1
  change (∑' j,F j)≠∞
  apply finite_prefix_ennreal_not_top F fin J
  apply ne_top_of_le_ne_top ENNReal.ofReal_ne_top (b:=ENNReal.ofReal (4*(1+1)*b0/(J:ℝ)))
  refine (ENNReal.tsum_le_tsum fun k=>?_).trans Z
  have hk : J≤J+k := by omega
  rw [show D (J+k)=positiveDepths (depth (J+k)) from by simp [D,hk]]
  unfold F
  apply Finset.sum_le_sum
  intro R m
  change ENNReal.ofReal (δ (J+k) R*(1+((1:ℕ):ℝ)/(C (J+k) R).width)) ≤ _
  rw [width _ _ hk m]

theorem literal_mixed_stationary_eight (C : (j R : ℕ) → Config R) (q : ℕ → ℕ)
    (hq : ∀ j,0 < q j) (hS : ∀ j R,(C j R).width=2^q j) (bit : (j : ℕ) → BinaryRead (q j))
    (hbit : ∀ j,bit j≠0) (hp : ∀ j R, flagP (C j R).s=((C j R).delta:ℝ)/((C j R).width:ℝ)^3)
    (depth : ℕ → ℕ) (b0 : ℝ) (hb : 0 ≤ b0) (J : ℕ) (hJ : 2 ≤ J)
    (width : ∀ j R,J ≤ j → R∈positiveDepths (depth j) → (C j R).width=sparseWidth j)
    (cap : ∀ j R,J ≤ j → R∈positiveDepths (depth j) → ((C j R).delta:ℝ) ≤ 
      sparseBudget b0 j R*(1+(sparseWidth j:ℝ))^(-(C j R).eta))
    {bstar ξ : ℝ} (bst : bstar∈Icc (0:ℝ) 1) (hξ : 0 ≤ ξ)
    (Q : (j : ℕ) → Measure (Grain (denseWidth j))) [∀ j,IsProbabilityMeasure (Q j)]
    (genuineDense : ∀ j,FiniteWalsh8 (Q j)) :
    C186AJ.FairK (stationaryStack (mixedSchedule depth (denseSchedule bst hξ Q)
      (originalSparseFamily C q hq hS bit))) 8 := by
  apply native_stabilized_stack_eight
  · intro j
    exact scaleBlock_eight _ _
      (native_dense_eight_marked _ _ _ (genuineDense j))
      (fun R=>actual_sparse_eight_marked (C j R) (q j) (hq j) (hS j R)
        (bit j) (hbit j) (hp j R)) (depth j)
  · exact mixed_literal_summable _ _ _ (dense_native_risks_summable bst hξ Q)
      (sparse_native_risks_summable C q hq hS bit depth b0 hb J hJ width cap)

def originalDenseTiling {T B q : ℕ} (h : T=B*2^q) : Fin T≃Fin B×Fin (2^q) :=
  (finCongr h).trans finProdFinEquiv.symm

/-- The genuine finite §06A dense data. Only its original four-wise
Bernoulli flag law is used for preservation, not any clipping hypothesis. -/
structure DenseInput (T : ℕ) where
  degree : ℕ
  degree_pos : 0 < degree
  blocks : ℕ
  cells : Fin T≃Fin blocks×Fin (2^degree)
  flagLaw : Measure (Fin blocks → Bool)
  prob : IsProbabilityMeasure flagLaw
  four : FourFlagLaw flagLaw (coeffFlagRate degree)

def denseInputWord {T : ℕ} (d : DenseInput T) : Measure (Grain T) :=
  have := d.prob
  nativeGrainLaw (actualFields d.degree d.degree_pos (2^d.degree) rfl)
    (nativeBinaryRead d.degree d.degree_pos) d.degree_pos d.cells d.flagLaw

instance denseInputWord_prob {T : ℕ} (d : DenseInput T) : IsProbabilityMeasure (denseInputWord d) := by
  let _ := d.prob
  unfold denseInputWord
  infer_instance

theorem denseInputWord_eight {T : ℕ} (d : DenseInput T) : FiniteWalsh8 (denseInputWord d) := by
  let _ := d.prob
  exact native_eight_dense_grain _ _ (nativeBinaryRead_nonzero d.degree d.degree_pos)
    d.degree_pos d.cells d.flagLaw d.four

def originalDepth (j : ℕ) : ℕ := max 1 ⌊Real.log ((j:ℝ)+1)⌋₊

theorem original_independent_mixed_material_eight (C : (j R : ℕ) → Config R) (q : ℕ → ℕ)
    (hq : ∀ j,0 < q j) (hS : ∀ j R,(C j R).width=2^q j)
    (hp : ∀ j R, flagP (C j R).s=((C j R).delta:ℝ)/((C j R).width:ℝ)^3)
    (b0 : ℝ) (hb : 0 ≤ b0) (J : ℕ) (hJ : 2 ≤ J)
    (width : ∀ j R,J ≤ j → R∈positiveDepths (originalDepth j) → (C j R).width=sparseWidth j)
    (cap : ∀ j R,J ≤ j → R∈positiveDepths (originalDepth j) → ((C j R).delta:ℝ) ≤ 
      sparseBudget b0 j R*(1+(sparseWidth j:ℝ))^(-(C j R).eta))
    {bstar ξ : ℝ} (bst : bstar∈Icc (0:ℝ) 1) (hξ : 0 ≤ ξ)
    (Q : (j : ℕ) → DenseInput (denseWidth j)) :
    let bit := fun j=>nativeBinaryRead (q j) (hq j)
    C186AJ.FairK (stationaryStack (mixedSchedule originalDepth
      (denseSchedule bst hξ (fun j=>denseInputWord (Q j)))
      (originalSparseFamily C q hq hS bit))) 8 := by
  intro bit
  exact literal_mixed_stationary_eight C q hq hS bit
    (fun j=>nativeBinaryRead_nonzero (q j) (hq j)) hp originalDepth b0 hb J hJ width cap bst hξ
    (fun j=>denseInputWord (Q j)) (fun j=>denseInputWord_eight (Q j))

end
end C186AT
