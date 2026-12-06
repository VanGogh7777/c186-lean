module
public import C186AR.Line
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

@[expose] public section


/-! A genuine stationary two-sided dense grain layer, with the original
rightmost-start rule and independently preassigned correlated grain words. -/
namespace C186AR
open Finset Set MeasureTheory ProbabilityTheory C186AQ
open scoped Classical ENNReal C186AR
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2400000

def iid (ι : Type*) {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] :
    Measure (ι→X) := Measure.infinitePi (fun _=>μ)

instance iid_prob (ι : Type*) {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] : IsProbabilityMeasure (iid ι μ) := by unfold iid; infer_instance

theorem iid_read {I J X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    {f : J→I} (q : Function.Injective f) :
    (iid I μ).map (fun x i=>x (f i))=iid J μ :=
  Measure.map_infinitePi_infinitePi_of_inj q

theorem shift_measurable {X : Type*} [MeasurableSpace X] (a : ℤ) :
    Measurable (shift (Y:=X) a) :=
  Measurable.of_eval (fun _=>measurable_pi_apply _)

def stationary {X : Type*} [MeasurableSpace X] (μ : Measure (ℤ→X)) : Prop :=
  ∀ a,(μ.map (shift a))=μ

theorem iid_stationary {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] :
    stationary (iid ℤ μ) := by
  intro a
  exact iid_read μ (show Function.Injective (fun x : ℤ=>x+a) from fun x y h=>by change x+a=y+a at h; omega)

def finiteWeight {X : Type*} [Fintype X] [MeasurableSpace X] (p : X→ℝ)
    (h : C186F.law p) : Measure X :=
  (PMF.ofFintype (fun x=>ENNReal.ofReal (p x)) (by
    rw [←ENNReal.ofReal_sum_of_nonneg (fun x _=>h.1 x),h.2,ENNReal.ofReal_one])).toMeasure

instance finiteWeight_prob {X : Type*} [Fintype X] [MeasurableSpace X] (p : X→ℝ)
    (h : C186F.law p) : IsProbabilityMeasure (finiteWeight p h) := by unfold finiteWeight; infer_instance

theorem finiteWeight_singleton {X : Type*} [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    (p : X→ℝ) (h : C186F.law p) (x : X) : (finiteWeight p h).real {x}=p x := by
  rw [measureReal_def,finiteWeight,PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      PMF.ofFintype_apply,ENNReal.toReal_ofReal (h.1 _)]

abbrev UnitRate := Set.Icc (0:ℝ) 1

def startCoin (θ : UnitRate) : Measure Bool := bernoulliMeasure true false θ

instance startCoin_prob (θ : UnitRate) : IsProbabilityMeasure (startCoin θ) := by unfold startCoin; infer_instance

theorem startCoin_true (θ : UnitRate) : (startCoin θ).real {true}=(θ:ℝ) := by
  exact bernoulliMeasure_real_apply_of_mem_of_notMem _ (measurableSet_singleton _) (by simp) (by simp)

abbrev Grain (T : ℕ) := Fin T→Bool
abbrev GrainSite (T : ℕ) := Bool×Grain T

def grainPackage {T : ℕ} (θ : UnitRate) (Q : Measure (Grain T)) : Measure (GrainSite T) :=
  (startCoin θ).prod Q

instance grainPackage_prob {T : ℕ} (θ : UnitRate) (Q : Measure (Grain T)) [IsProbabilityMeasure Q] :
    IsProbabilityMeasure (grainPackage θ Q) := by unfold grainPackage; infer_instance

def valueAt {T : ℕ} (w : Grain T) (i : ℕ) : Bool :=
  if h : i<T then w ⟨i,h⟩ else false

def markDense (T : ℕ) (w : ℤ→GrainSite T) (x : ℤ) : Option Bool :=
  paintZ T (fun k=>(w k).1) (fun _=>true) (fun k i=>valueAt (w k).2 i) x

theorem markDense_measurable (T : ℕ) : Measurable (markDense T) := by
  apply Measurable.of_eval
  intro x
  apply paintZ_measurable x (fun _=>measurable_fst.comp (measurable_pi_apply _)) (fun _=>measurable_const)
  intro k i
  by_cases h : i<T
  · have eq : (fun w : ℤ→GrainSite T=>valueAt (w k).2 i) =
        (fun w : ℤ→GrainSite T=>(w k).2 (⟨i,h⟩ : Fin T)) := by
      funext w
      exact dite_eq_left h
    rw [eq]
    exact (measurable_pi_apply (⟨i,h⟩ : Fin T)).comp (measurable_snd.comp (measurable_pi_apply k))
  · simpa only [valueAt,dite_eq_right h] using (measurable_const : Measurable (fun _ : ℤ→GrainSite T=>false))

theorem markDense_equivariant (T : ℕ) (a : ℤ) (w : ℤ→GrainSite T) :
    shift a (markDense T w)=markDense T (shift a w) := by
  funext x
  exact paintZ_shift T (fun k=>(w k).1) (fun _=>true) (fun k i=>valueAt (w k).2 i) x a

def denseLaw (T : ℕ) (θ : UnitRate) (Q : Measure (Grain T)) [IsProbabilityMeasure Q] :
    Measure (ℤ→Option Bool) := (iid ℤ (grainPackage θ Q)).map (markDense T)

instance denseLaw_prob (T : ℕ) (θ : UnitRate) (Q : Measure (Grain T)) [IsProbabilityMeasure Q] :
    IsProbabilityMeasure (denseLaw T θ Q) :=
  (Measure.isProbabilityMeasure_map_iff (markDense_measurable T).aemeasurable).2 inferInstance

theorem denseLaw_stationary (T : ℕ) (θ : UnitRate) (Q : Measure (Grain T)) [IsProbabilityMeasure Q] :
    stationary (denseLaw T θ Q) := by
  intro a
  unfold denseLaw
  rw [Measure.map_map (shift_measurable a) (markDense_measurable T)]
  have E : shift a ∘ markDense T=markDense T ∘ shift a :=
    funext (markDense_equivariant T a)
  rw [E,←Measure.map_map (markDense_measurable T) (shift_measurable a),iid_stationary _ a]

def view {Y : Type*} (a : ℤ) (M : ℕ) (x : ℤ→Y) : Fin M→Y := fun i=>x (a+i.val)

theorem view_measurable {Y : Type*} [MeasurableSpace Y] (a : ℤ) (M : ℕ) :
    Measurable (view (Y:=Y) a M) := Measurable.of_eval (fun _=>measurable_pi_apply _)

def subwindow {M N : ℕ} (d : ℕ) (h : d+M≤N) {Y : Type*} (p : Fin N→Y) : Fin M→Y :=
  fun i=>p ⟨d+i.val,by have := i.isLt;omega⟩

theorem line_window_consistency {Y : Type*} [MeasurableSpace Y]
    (μ : Measure (ℤ→Y)) (a : ℤ) {M N : ℕ} (d : ℕ) (h : d+M≤N) :
    (μ.map (view a N)).map (subwindow d h)=μ.map (view (a+(d:ℤ)) M) := by
  have m : Measurable (subwindow d h (Y:=Y)) :=
    Measurable.of_eval (fun _=>measurable_pi_apply _)
  rw [Measure.map_map m (view_measurable _ _)]
  congr 1
  funext p i
  simp only [Function.comp_apply,subwindow,view,Nat.cast_add]
  rw [add_assoc]

def denseFinView (T M : ℕ) (w : Fin (T+M)→GrainSite T) : Fin M→Option Bool :=
  fun i=>paintPrefix T (fun k=>(w k).1) (fun _=>true) (fun k j=>valueAt (w k).2 j) (T+i.val)

theorem dense_window_restriction (T M : ℕ) (a : ℤ) (θ : UnitRate) (Q : Measure (Grain T))
    [IsProbabilityMeasure Q] :
    (denseLaw T θ Q).map (view (a+T) M) =
      (Measure.pi (fun _ : Fin (T+M)=>grainPackage θ Q)).map (denseFinView T M) := by
  unfold denseLaw
  rw [Measure.map_map (view_measurable _ _) (markDense_measurable T)]
  have E : view (a+T) M ∘ markDense T=denseFinView T M ∘ view a (T+M) := by
    funext w i
    change markDense T w (a+(T:ℤ)+(i.val:ℤ)) = _
    rw [show a+(T:ℤ)+(i.val:ℤ)=a+(↑(T+i.val):ℤ) by push_cast;ring]
    exact paintZ_finite_restriction (by have := i.isLt;omega) (by omega) a
      (fun k=>(w k).1) (fun _=>true) (fun k j=>valueAt (w k).2 j)
  rw [E,←Measure.map_map (measurable_of_finite _) (view_measurable _ _)]
  change ((iid ℤ (grainPackage θ Q)).map (fun (w : ℤ→GrainSite T) (i : Fin (T+M))=>w (a+i.val))).map _=_
  rw [iid_read _ (line_index a),iid,Measure.infinitePi_eq_pi]

def windowHit (a : ℤ) (M : ℕ) : Set (ℤ→Option Bool) :=
  {x | ∃ i : Fin M,x (a+i.val)≠none}

theorem windowHit_measurable (a : ℤ) (M : ℕ) : MeasurableSet (windowHit a M) := by
  unfold windowHit
  have e : {x : ℤ→Option Bool | ∃ i : Fin M,x (a+i.val)≠none} =
      ⋃ i : Fin M, (fun x : ℤ→Option Bool=>x (a+i.val)) ⁻¹' ({none}ᶜ : Set (Option Bool)) := by
    ext x
    simp
  rw [e]
  exact MeasurableSet.iUnion (fun _=>(measurable_pi_apply _) (measurableSet_singleton _).compl)

def denseStrip (T M : ℕ) (a : ℤ) : Finset ℤ := Finset.Ico (a+1-(T:ℤ)) (a+M)

theorem denseStrip_card (T M : ℕ) (a : ℤ) : (denseStrip T M a).card≤T+M := by
  rw [denseStrip,Int.card_Ico]
  omega

theorem dense_original_contact (T M : ℕ) (a : ℤ) (θ : UnitRate) (Q : Measure (Grain T))
    [IsProbabilityMeasure Q] : (denseLaw T θ Q).real (windowHit a M)≤(T+M:ℝ)*(θ:ℝ) := by
  let μ:=iid ℤ (grainPackage θ Q)
  let E (t : ℤ) := {w : ℤ→GrainSite T | (w t).1=true}
  have prob (t : ℤ) : μ.real (E t)=θ := by
    have meas : MeasurableSet ((fun p : GrainSite T=>p.1) ⁻¹' {true}) :=
      measurable_fst (measurableSet_singleton (true:Bool))
    have e : (μ.map (fun w=>w t)) ((fun p : GrainSite T=>p.1) ⁻¹' {true}) = μ (E t) :=
      Measure.map_apply (measurable_pi_apply t) meas
    rw [measureReal_def,←e,
        show μ.map (fun w=>w t) = grainPackage θ Q from Measure.infinitePi_map_eval _ t,
        show (fun p : GrainSite T=>p.1) ⁻¹' {true}=({true}:Set Bool) ×ˢ (Set.univ : Set (Grain T)) from by ext p; simp,
        ←measureReal_def,grainPackage,measureReal_prod_prod,probReal_univ,mul_one,startCoin_true]
  have inc : markDense T ⁻¹' windowHit a M⊆⋃ t∈denseStrip T M a,E t := by
    intro w h
    obtain ⟨i,hi⟩:=h
    cases q : markDense T w (a+(i.val:ℤ)) with
    | none => exact (hi q).elim
    | some b =>
      obtain ⟨k,ks,z,_,_,_⟩:=paintZ_some.mp q
      have p:=mem_sleeve.mp ks
      apply Set.mem_iUnion₂.mpr
      refine ⟨k,Finset.mem_Ico.mpr ?_,z⟩
      have ii:=i.isLt
      omega
  unfold denseLaw
  rw [measureReal_def,Measure.map_apply (markDense_measurable T) (windowHit_measurable a M)]
  change μ.real (markDense T ⁻¹' windowHit a M)≤_
  refine (measureReal_mono inc (measure_ne_top _ _)).trans ((measureReal_biUnion_finset_le _ _).trans ?_)
  simp only [prob,Finset.sum_const,nsmul_eq_mul]
  have b : ((denseStrip T M a).card:ℝ)≤((T+M:ℕ):ℝ) := by exact_mod_cast denseStrip_card T M a
  push_cast at b
  exact mul_le_mul_of_nonneg_right b θ.property.1

end
end C186AR
