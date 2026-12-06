module
public import C186AV.Physical
public import C186AP.Compact

@[expose] public section


/-! Pristine tiles subdivide into actual guarded boxes; the only independent
randomness invoked after selecting boxes is the original replacement noise. -/
namespace C186AV
open MeasureTheory Set Finset C186AR C186AS C186AT C186AU C186AO C186AL C186AP C186F
open scoped Classical ENNReal C186AR C186AS
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4400000

theorem guarded_boxes_from_tiles {N S B r m : ℕ} (a : ℤ) (v : Finset ℤ)
    (Bpos : 0<B) (fit : ∀ y∈v,a≤y ∧ y+(S:ℤ)≤a+(N:ℤ))
    (sep : ∀ y∈v,∀ z∈v,y<z→y+(S:ℤ)≤z)
    (enough : r*m≤v.card*(S/B)) (x : BinaryLine)
    (zero : ∀ y∈v,∀ i : Fin S,x (y+i.val)=false) :
    ∃ Q : GuardedBoxes (Fin r×Fin m) N B,∀ j k,localWord Q (view a N x) j k=false := by
  let I := Fin r×Fin m
  let W := ↥v×Fin (S/B)
  have num : Fintype.card I≤Fintype.card W := by simpa [I,W,Fintype.card_prod] using enough
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le num
  let y (j : I) : ℤ := (e j).1.val
  let b (j : I) : ℕ := (y j-a).toNat
  let start (j : I) : ℕ := b j+(e j).2.val*B
  have loc (j : I) : (b j:ℤ)=y j-a := by
    exact Int.toNat_of_nonneg (sub_nonneg.mpr (fit (y j) (e j).1.property).1)
  have inside (j : I) : (e j).2.val*B+B≤S := by
    have h := (Nat.le_div_iff_mul_le Bpos).mp (Nat.succ_le_of_lt (e j).2.isLt)
    simpa [Nat.add_mul] using h
  have f (j : I) : start j+B≤N := by
    have g := (fit (y j) (e j).1.property).2
    have jl := loc j
    have ij := inside j
    unfold start
    omega
  have apart (j k : I) (ne : j≠k) : start j+B≤start k ∨ start k+B≤start j := by
    have jl := loc j
    have kl := loc k
    have ij := inside j
    have ik := inside k
    rcases lt_trichotomy (y j) (y k) with lt|eq|gt
    · have h := sep (y j) (e j).1.property (y k) (e k).1.property lt
      left
      unfold start
      omega
    · have he : (e j).1=(e k).1 := Subtype.ext eq
      have te : (e j).2≠(e k).2 := fun h=>ne (e.injective (Prod.ext he h))
      rcases lt_or_gt_of_ne (show (e j).2.val≠(e k).2.val from fun h=>te (Fin.ext h)) with lt|gt
      · have h := Nat.mul_le_mul_right B (Nat.succ_le_of_lt lt)
        rw [Nat.succ_mul] at h
        left
        unfold start
        omega
      · have h := Nat.mul_le_mul_right B (Nat.succ_le_of_lt gt)
        rw [Nat.succ_mul] at h
        right
        unfold start
        omega
    · have h := sep (y k) (e k).1.property (y j) (e j).1.property gt
      right
      unfold start
      omega
  let Q : GuardedBoxes I N B := ⟨start,f,apart⟩
  refine ⟨Q,fun j k=>?_⟩
  have ki := k.isLt
  have ij := inside j
  let i : Fin S := ⟨(e j).2.val*B+k.val,by omega⟩
  change x (a+((start j+k.val:ℕ):ℤ))=false
  have e' : a+((start j+k.val:ℕ):ℤ)= y j+i.val := by
    simp only [start,Nat.cast_add]
    have z := loc j
    dsimp only [i]
    omega
  rw [e']
  exact zero (y j) (e j).1.property i

def observedTail {N : ℕ} (γ u v t : ℝ) (r : ℕ) (y : Fin N→Bool) : ℝ :=
  C186AL.event (C186AK.kernel γ y) {x | r≤countLow u v (Real.exp (-t)) x}

theorem observedTail_unit {N : ℕ} {γ : ℝ} (γ0 : 0≤γ) (γ1 : γ≤1)
    (u v t : ℝ) (r : ℕ) (y : Fin N→Bool) :
    observedTail γ u v t r y∈Icc (0:ℝ) 1 := by
  let p := C186AK.kernel γ y
  let E : Set (Fin N→Bool) := {x | r≤countLow u v (Real.exp (-t)) x}
  have h := physical_channel_law γ0 γ1 y
  refine ⟨event_nonneg h _,?_⟩
  change C186AL.event p E≤1
  linarith only [complement_event h E,event_nonneg h Eᶜ]

theorem observed_tail_after_native_tile {N S n J B r m : ℕ} (a : ℤ) (depth : ℕ→ℕ)
    (Bpos : 0<B) (enough : r*m≤n*(S/B))
    {γ u v t s : ℝ} (γ0 : 0≤γ) (γ1 : γ≤1)
    (energy : 2*Real.exp (-s)^2≤Real.exp (-t)^2)
    (w : SplitDenseWorld)
    (h : w∈protectedTiles (N:=N) a S n (nativeTileLate (fun j=>positiveDepths (depth j)) J S)) :
    (1-Real.exp (-(trialProb γ u v s B)*(m:ℝ)))^r≤
      observedTail γ u v t r (view a N (nativeTargetLine depth J w)) := by
  obtain ⟨tiles,card,fit,gap,zeros,ret⟩ := h
  obtain ⟨Q,hQ⟩ := guarded_boxes_from_tiles a tiles Bpos fit gap
    (enough.trans (Nat.mul_le_mul_right _ card)) (nativeTargetLine depth J w)
    (fun y hy=>actual_protected_tile_final_zero depth J S y w (zeros y hy) (ret y hy))
  have p := trial_probability_unit (a:=u) (b:=v) (s:=s) γ0 γ1 B
  have q := pure_rank_lower (a:=u) (b:=v) γ0 γ1 (Real.exp_pos (-t)).le energy Q _ hQ
  simp only [Fintype.card_fin] at q
  exact (exponential_batch_lower p.1 p.2 m r).trans q

def actualObservedWindow {N : ℕ} (μ : Measure (Fin N→Bool)) (γ : ℝ) :
    Measure (Fin N→Bool) :=
  Measure.sum fun x : Fin N→Bool=>
    (ENNReal.ofReal (∫ y,C186AK.kernel γ y x ∂μ)) • Measure.dirac x

theorem actual_observed_event {N : ℕ} (μ : Measure (Fin N→Bool)) [IsProbabilityMeasure μ]
    {γ : ℝ} (γ0 : 0≤γ) (γ1 : γ≤1) (E : Set (Fin N→Bool)) :
    (actualObservedWindow μ γ).real E =
      ∫ y,C186AL.event (C186AK.kernel γ y) E ∂μ := by
  let p (y x : Fin N→Bool) := C186AK.kernel γ y x
  let m := fun x=>∫ y,p y x ∂μ
  have mE : MeasurableSet E := (Set.toFinite E).measurableSet
  have g (x : Fin N→Bool) : 0≤m x :=
    integral_nonneg fun y=>(physical_channel_law γ0 γ1 y).1 x
  have fn (x : Fin N→Bool) : Integrable (fun y=>p y x) μ :=
    Integrable.of_finite
  have ident (x : Fin N→Bool) :
      ENNReal.ofReal (m x) * (Measure.dirac x) E =
        ENNReal.ofReal (if x∈E then m x else 0) := by
    rw [Measure.dirac_apply' _ mE]
    by_cases h : x∈E <;> simp [h]
  change ((Measure.sum fun x : Fin N→Bool=>ENNReal.ofReal (m x) • Measure.dirac x) E).toReal=_
  rw [Measure.sum_apply _ mE]
  simp only [Measure.smul_apply,smul_eq_mul,ident,tsum_fintype]
  rw [←ENNReal.ofReal_sum_of_nonneg (fun x _=>by split_ifs <;> simp [g]),
    ENNReal.toReal_ofReal (Finset.sum_nonneg fun x _=>by split_ifs <;> simp [g])]
  unfold C186AL.event C186AL.ex
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro x _
    by_cases h : x∈E <;> simp [h,m,p]
  · intro x _
    by_cases h : x∈E <;> simp [h,p,fn]

theorem actual_observed_window_prob {N : ℕ} (μ : Measure (Fin N→Bool)) [IsProbabilityMeasure μ]
    {γ : ℝ} (γ0 : 0≤γ) (γ1 : γ≤1) : IsProbabilityMeasure (actualObservedWindow μ γ) := by
  have h := actual_observed_event μ γ0 γ1 Set.univ
  have eq (y : Fin N→Bool) : C186AL.event (C186AK.kernel γ y) Set.univ=1 := by
    simp [C186AL.event,C186AL.ex,(physical_channel_law γ0 γ1 y).2]
  simp_rw [eq] at h
  have h1 : (actualObservedWindow μ γ).real Set.univ=1 := by simpa using h
  constructor
  exact (ENNReal.toReal_eq_one_iff _).mp h1

end
end C186AV
