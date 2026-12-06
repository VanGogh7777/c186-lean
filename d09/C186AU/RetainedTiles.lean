module
public import C186AU.FittingGrain

@[expose] public section


/-! Preserve a relative lower probability after later independent native
overwrites. This never subtracts a typical-scale error from a rare event. -/
namespace C186AU
open Finset MeasureTheory ProbabilityTheory C186AR C186AT C186AS
open scoped Classical ENNReal C186AR C186AS
noncomputable section
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000

local instance retainPrimeTwo : Fact (Nat.Prime 2) := ⟨by decide⟩

variable {V : Type*} [MeasurableSpace V]

def protectedTiles {N : ℕ} (a : ℤ) (S n : ℕ) (late : ℤ→Set V) : Set (MarkedLine×V) :=
  {w | ∃ v : Finset ℤ,n≤v.card ∧ (∀ y∈v,a≤y ∧ y+(S:ℤ)≤a+(N:ℤ)) ∧
    (∀ y∈v,∀ z∈v,y<z → y+(S:ℤ)≤z) ∧
    (∀ y∈v,∀ i : Fin S,w.1 (y+i.val)=some false) ∧ (∀ y∈v,w.2∉late y)}

theorem protectedTiles_measurable {N : ℕ} (a : ℤ) (S n : ℕ) (late : ℤ→Set V)
    (lm : ∀ a,MeasurableSet (late a)) : MeasurableSet (protectedTiles (N:=N) a S n late) := by
  let good (v : Finset ℤ) := n≤v.card ∧
    (∀ y∈v,a≤y ∧ y+(S:ℤ)≤a+(N:ℤ)) ∧
    (∀ y∈v,∀ z∈v,y<z → y+(S:ℤ)≤z)
  let Z (v : Finset ℤ) : Set MarkedLine :=
    ⋂ y : ℤ,⋂ (_ : y∈v),⋂ i : Fin S,(fun x : MarkedLine=>x (y+i.val)) ⁻¹' {some false}
  let F (v : Finset ℤ) : Set V := ⋂ y : ℤ,⋂ (_ : y∈v),(late y)ᶜ
  have E : protectedTiles (N:=N) a S n late= ⋃ v : Finset ℤ,⋃ (_ : good v),Z v ×ˢ F v := by
    ext x
    simp only [protectedTiles,Z,F,Set.mem_ofPred_eq,Set.mem_iUnion,Set.mem_iInter,Set.mem_preimage,
      Set.mem_singleton_iff,Set.mem_prod,Set.mem_compl_iff]
    constructor
    · rintro ⟨v,h,j,k,l,m⟩;exact ⟨v,⟨h,j,k⟩,l,m⟩
    · rintro ⟨v,h,l,m⟩;exact ⟨v,h.1,h.2.1,h.2.2,l,m⟩
  have mZ (v : Finset ℤ) : MeasurableSet (Z v) := by
    unfold Z
    refine MeasurableSet.iInter fun y=>MeasurableSet.iInter fun _=>MeasurableSet.iInter fun i=>?_
    exact (measurable_pi_apply (y+(i.val:ℤ))) (measurableSet_singleton (some false))
  have mF (v : Finset ℤ) : MeasurableSet (F v) := by
    unfold F
    exact MeasurableSet.iInter fun y=>MeasurableSet.iInter fun _=>(lm y).compl
  rw [E]
  exact MeasurableSet.iUnion fun v=>MeasurableSet.iUnion fun _=>(mZ v).prod (mF v)

def lostHalf (s : Finset ℤ) (late : ℤ→Set V) : Set V :=
  {v | (s.card:ℝ≥0∞) ≤ ∑ i∈s,(late i).indicator (fun _=>2 : V→ℝ≥0∞) v}

theorem lostHalf_measurable (s : Finset ℤ) (late : ℤ→Set V) (lm : ∀ a,MeasurableSet (late a)) :
    MeasurableSet (lostHalf s late) := by
  exact measurableSet_le measurable_const
    (Finset.measurable_sum _ fun j _=>measurable_const.indicator (lm j))

theorem lostHalf_probability (s : Finset ℤ) (s0 : 0<s.card) (ν : Measure V) [IsProbabilityMeasure ν]
    (late : ℤ→Set V) (lm : ∀ a,MeasurableSet (late a)) (e : ℝ≥0∞) (H : ∀ a,ν (late a)≤e) :
    ν (lostHalf s late)≤2*e := by
  let Y (v : V) := ∑ i∈s,(late i).indicator (fun _=>2 : V→ℝ≥0∞) v
  have sm : ∀ j : ℤ,Measurable ((late j).indicator (fun _=>2 : V→ℝ≥0∞)) :=
    fun j=>measurable_const.indicator (lm j)
  have YM : Measurable Y := Finset.measurable_sum _ (fun j _=>sm j)
  have A : (∫⁻ w,Y w ∂ν) ≤ (s.card:ℝ≥0∞)*(2*e) := by
    unfold Y
    rw [lintegral_finsetSum _ (fun i _=>sm i)]
    calc
      _ ≤ ∑ _i∈s,2*e := by
        apply sum_le_sum
        intro j _
        rw [lintegral_indicator_const (lm j)]
        gcongr
        exact H j
      _ = _ := by simp [nsmul_eq_mul]
  have z : (s.card:ℝ≥0∞)≠0 := by exact_mod_cast s0.ne'
  have t : (s.card:ℝ≥0∞)≠∞ := ENNReal.natCast_ne_top _
  apply (meas_ge_le_lintegral_div (μ:=ν) YM.aemeasurable z t).trans
  exact (ENNReal.div_le_iff_le_mul (Or.inl z) (Or.inl t)).2 (by simpa only [mul_comm] using A)

theorem retain_from_window {N S n : ℕ} (a : ℤ) (n0 : 0<n) (μ : Measure MarkedLine)
    (ν : Measure V) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (late : ℤ→Set V)
    (lm : ∀ a,MeasurableSet (late a)) (e : ℝ) (e0 : 0≤e) (eh : e≤1/2)
    (H : ∀ a,ν (late a)≤ENNReal.ofReal e) :
    μ.real (zeroTiles (N:=N) a S n)*(1-2*e) ≤
      (μ.prod ν).real (protectedTiles (N:=N) a S (n/2) late) := by
  let F := protectedTiles (N:=N) a S (n/2) late
  let A := zeroTiles (N:=N) a S n
  have aM : MeasurableSet A := zeroTiles_measurable _ _ _
  have fM : MeasurableSet F := protectedTiles_measurable _ _ _ _ lm
  have step (x : MarkedLine) (hx : x∈A) : ENNReal.ofReal (1-2*e) ≤ ν ((fun v=>(x,v)) ⁻¹' F) := by
    obtain ⟨s,hs,hl,hgap,pure⟩ := hx
    have s0 : 0<s.card := n0.trans_le hs
    have keep : (lostHalf s late)ᶜ⊆(fun v=>(x,v)) ⁻¹' F := by
      intro v hv
      let w := s.filter (fun y=>v∉late y)
      let bad := s.filter (fun y=>v∈late y)
      have count : (∑ i∈s,(late i).indicator (fun _=>2 : V→ℝ≥0∞) v) =
          (2:ℝ≥0∞)*(bad.card:ℝ≥0∞) := by
        rw [mul_comm,←nsmul_eq_mul,←sum_const,Finset.sum_filter]
        apply sum_congr rfl
        intro i _
        simp [Set.indicator]
      have lt : 2*bad.card<s.card := by
        change ¬ (s.card:ℝ≥0∞) ≤ _ at hv
        rw [count] at hv
        exact_mod_cast lt_of_not_ge hv
      have equal : bad.card+w.card=s.card := Finset.card_filter_add_card_filter_not (s:=s) (fun y=>v∈late y)
      have wlen : n/2≤w.card := by omega
      refine ⟨w,wlen,?_,?_,?_,?_⟩
      · intro y hy;exact hl y (mem_filter.mp hy).1
      · intro y hy z hz;exact hgap y (mem_filter.mp hy).1 z (mem_filter.mp hz).1
      · intro y hy;exact pure y (mem_filter.mp hy).1
      · intro y hy;exact (mem_filter.mp hy).2
    have upper := lostHalf_probability s s0 ν late lm _ H
    have realUpper : ν.real (lostHalf s late)≤2*e := by
      simpa [measureReal_def,ENNReal.toReal_mul,ENNReal.toReal_ofReal e0] using
        (ENNReal.toReal_mono (ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top) upper)
    have complement : 1-2*e≤ν.real (lostHalf s late)ᶜ := by
      rw [measureReal_compl (lostHalf_measurable s late lm),probReal_univ]
      linarith
    exact (ENNReal.ofReal_le_ofReal complement).trans (by
      rw [measureReal_def,ENNReal.ofReal_toReal (by simp)]
      exact measure_mono keep)
  have enn : μ A * ENNReal.ofReal (1-2*e) ≤ (μ.prod ν) F := by
    rw [Measure.prod_apply fM,mul_comm,←lintegral_indicator_const aM]
    apply lintegral_mono
    intro x
    by_cases hx : x∈A
    · simpa [Set.indicator,hx] using step x hx
    · simp [Set.indicator,hx]
  simpa [measureReal_def,ENNReal.toReal_mul,ENNReal.toReal_ofReal (show 0≤1-2*e by linarith)] using
    ENNReal.toReal_mono (measure_ne_top (μ.prod ν) F) enn


def nativeTileLate (depths : ℕ→Finset ℕ) (J S : ℕ) (a : ℤ) : Set (StackWorld×SparseSequence) :=
  (Prod.fst ⁻¹' laterContact (J+1) a S) ∪
    (Prod.snd ⁻¹' (⋃ k : ℕ,⋃ R∈depths (J+k),gridTouch a S (J+k) R))

theorem nativeTileLate_measurable (depths : ℕ→Finset ℕ) (J S : ℕ) (a : ℤ) :
    MeasurableSet (nativeTileLate depths J S a) := by
  unfold nativeTileLate
  refine (measurable_fst (laterContact_measurable _ _ _)).union (measurable_snd ?_)
  exact MeasurableSet.iUnion fun _=>MeasurableSet.iUnion fun _=>
    MeasurableSet.iUnion fun _=>(measurable_pi_apply _) (windowHit_measurable _ _)

theorem nativeTileLate_exact_noncontact (depths : ℕ→Finset ℕ) (J S : ℕ) (a : ℤ)
    (w : StackWorld×SparseSequence) (h : w∉nativeTileLate depths J S a) (i : Fin S) :
    (∀ j>J,w.1.2 j (a+i.val)=none) ∧
      ∀ j≥J,∀ R∈depths j,w.2 (j,R) (a+i.val)=none := by
  constructor
  · intro j hj
    by_contra e
    apply h
    left
    refine Set.mem_iUnion.mpr ⟨j-(J+1),?_⟩
    rw [Nat.add_sub_of_le (show J+1≤j by omega)]
    exact ⟨i,e⟩
  · intro j hj R hr
    by_contra e
    apply h
    right
    refine Set.mem_iUnion.mpr ⟨j-J,?_⟩
    rw [Nat.add_sub_of_le hj]
    exact Set.mem_iUnion₂.mpr ⟨R,hr,⟨i,e⟩⟩

theorem native_mixed_late_tile_budget
    (C : (j R : ℕ)→Config R) (q : ℕ→ℕ) (hq : ∀ j,0<q j)
    (hS : ∀ j R,(C j R).width=2^q j) (bit : (j : ℕ)→BinaryRead (q j))
    (depths : ℕ→Finset ℕ) {b0 bstar ξ c : ℝ} (b0p : 0≤b0) (bs : bstar∈Set.Icc (0:ℝ) 1)
    (hξ : 0≤ξ) (cp : 0≤c)
    (Q : (j : ℕ)→Measure (Grain (denseWidth j))) [∀ j,IsProbabilityMeasure (Q j)]
    {J S : ℕ} (J2 : 2≤J) (Sfit : (S:ℝ)≤c*(J:ℝ))
    (width : ∀ j R,R∈depths j → (C j R).width=sparseWidth j)
    (cap : ∀ j R,R∈depths j → (↑(C j R).delta:ℝ)≤
      sparseBudget b0 j R*(1+(sparseWidth j:ℝ))^(-(C j R).eta)) (a : ℤ) :
    ((stackLaw (denseSchedule bs hξ Q)).prod (sparseGridLaw (originalSparseFamily C q hq hS bit)))
      (nativeTileLate depths J S a) ≤ ENNReal.ofReal ((1+c)*(bstar+4*b0)/(J:ℝ)) := by
  have bs0 := bs.1
  let D := stackLaw (denseSchedule bs hξ Q)
  let A := sparseGridLaw (originalSparseFamily C q hq hS bit)
  let U := laterContact (J+1) a S
  let V := ⋃ k : ℕ,⋃ R∈depths (J+k),gridTouch a S (J+k) R
  have mU : MeasurableSet U := laterContact_measurable _ _ _
  have mV : MeasurableSet V := MeasurableSet.iUnion fun _=>MeasurableSet.iUnion fun _=>
    MeasurableSet.iUnion fun _=>(measurable_pi_apply _) (windowHit_measurable _ _)
  have Jpos : (0:ℝ)<J := by exact_mod_cast (show 0<J by omega)
  have Sn : (S:ℝ)≤c*((J+1:ℕ):ℝ) := by
    push_cast
    nlinarith
  have hD := dense_actual_later_contact bs hξ cp Q (J:=J+1) (M:=S) (by omega) Sn a
  have hA := original_sparse_guarded_scale_tail C q hq hS bit depths b0 c b0p cp J2 Sfit a width cap
  change D.prod A ((Prod.fst ⁻¹' U) ∪ (Prod.snd ⁻¹' V)) ≤ _
  refine (measure_union_le _ _).trans ?_
  rw [←Measure.map_apply measurable_fst mU,←Measure.map_apply measurable_snd mV,
    Measure.map_fst_prod,Measure.map_snd_prod,measure_univ,measure_univ,one_smul,one_smul]
  apply (add_le_add hD hA).trans
  have d : (1+c)*bstar/((J+1:ℕ):ℝ) ≤ (1+c)*bstar/(J:ℝ) := by
    apply div_le_div_of_nonneg_left (by positivity) Jpos
    push_cast
    linarith
  refine (add_le_add (ENNReal.ofReal_le_ofReal d) le_rfl).trans ?_
  rw [←ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  ring_nf
  exact le_rfl


theorem original_dense_retained_tile_lower
    (C : (j R : ℕ)→Config R) (q : ℕ→ℕ) (hq : ∀ j,0<q j)
    (hS : ∀ j R,(C j R).width=2^q j)
    (depths : ℕ→Finset ℕ) {b0 bstar ξ c : ℝ} (b0p : 0≤b0) (bs : bstar∈Set.Icc (0:ℝ) 1)
    (hξ : 0≤ξ) (cp : 0≤c)
    (Q : (j : ℕ)→Measure (Grain (denseWidth j))) [∀ j,IsProbabilityMeasure (Q j)]
    {J S B : ℕ} (J2 : 2≤J) (Sfit : (S:ℝ)≤c*(J:ℝ))
    (width : ∀ j R,R∈depths j → (C j R).width=sparseWidth j)
    (cap : ∀ j R,R∈depths j → (↑(C j R).delta:ℝ)≤
      sparseBudget b0 j R*(1+(sparseWidth j:ℝ))^(-(C j R).eta))
    (Sval : S=2^q J) (Tval : B*S=denseWidth J)
    (large : (256:ℝ)*(S:ℝ)^4≤B) (tail : (1+c)*(bstar+4*b0)/(J:ℝ)≤1/2) :
    let aField := actualFields (q J) (hq J) S Sval
    let bit := fun j=>nativeBinaryRead (q j) (hq j)
    let θ := denseTheta bs hξ J
    let ν := (stackLaw (denseSchedule bs hξ Q)).prod (sparseGridLaw (originalSparseFamily C q hq hS bit))
    ∃ (μ : Measure (Fin B→Bool)) (_ : IsProbabilityMeasure μ),
      FourFlagLaw μ (coeffFlagRate (q J)) ∧
      (∀ e : Equiv.Perm (Fin B),μ.map (fun x i=>x (e i))=μ) ∧
      FiniteWalsh8 (nativeGrainLaw aField (bit J) (hq J) actualTile μ) ∧
      ∀ (N : ℕ) (a : ℤ),0<N → 2*N≤denseWidth J →
      (((denseWidth J)+N:ℕ):ℝ)*(θ:ℝ)≤1/2 → 4≤N/S-1 →
      ((((denseWidth J:ℕ):ℝ)*(θ:ℝ)/4)*(Real.exp (-128)/128/(((denseWidth J:ℕ):ℝ)^2*(S:ℝ)^6))*
        (1-4/((N/S-1:ℕ):ℝ)))*(1-2*((1+c)*(bstar+4*b0)/(J:ℝ))) ≤
        ((denseLaw (B*S) θ (nativeGrainLaw aField (bit J) (hq J) actualTile μ)).prod ν).real
          (protectedTiles (N:=N) a S (((N/S-1)/4)/2) (nativeTileLate depths J S)) := by
  intro aField bit θ ν
  obtain ⟨μ,pμ,four,ex,eight,lower⟩ := native_dense_fitting_zero_tiles
    aField (bit J) (nativeBinaryRead_nonzero (q J) (hq J)) (hq J) Sval large
  let _ := pμ
  refine ⟨μ,pμ,four,ex,eight,?_⟩
  intro N a hn hfit hstart m4
  rw [←Tval] at hfit hstart ⊢
  let D := denseLaw (B*S) θ (nativeGrainLaw aField (bit J) (hq J) actualTile μ)
  have bs0 := bs.1
  have e0 : 0≤(1+c)*(bstar+4*b0)/(J:ℝ) := by positivity
  have size : 0<(N/S-1)/4 := by omega
  have H := retain_from_window (N:=N) (S:=S) a size D ν (nativeTileLate depths J S)
    (nativeTileLate_measurable depths J S) _ e0 tail
    (native_mixed_late_tile_budget C q hq hS bit depths b0p bs hξ cp Q J2 Sfit width cap)
  exact (mul_le_mul_of_nonneg_right (lower N a θ hn hfit hstart m4) (by linarith)).trans H

end
end C186AU
