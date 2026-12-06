module
public import C186AR.Dense
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

@[expose] public section


/-! Countable chronological overwrite of actual stationary marked
fields. A box lives on the same probability space at every cutoff. -/
namespace C186AR
open Set Finset MeasureTheory Filter
open scoped Classical ENNReal C186AR Topology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2300000

structure MarkLayer where
  law : Measure (ℤ→Option Bool)
  prob : IsProbabilityMeasure law
  shiftInvariant : stationary law
  risk : ℕ→ℝ≥0∞
  touch : ∀ a M,law (windowHit a M)≤risk M

def denseMarked (T : ℕ) (θ : UnitRate) (Q : Measure (Grain T)) [IsProbabilityMeasure Q] : MarkLayer where
  law := denseLaw T θ Q
  prob := inferInstance
  shiftInvariant := denseLaw_stationary T θ Q
  risk := fun M=>ENNReal.ofReal ((T+M:ℝ)*(θ:ℝ))
  touch := fun a M=>by
    have h:=dense_original_contact T M a θ Q
    rw [←ENNReal.ofReal_toReal (measure_ne_top _ _)]
    exact ENNReal.ofReal_le_ofReal h

abbrev StackWorld := (ℤ→Bool)×(ℕ→ℤ→Option Bool)

def fairCoin : Measure Bool := startCoin ⟨1/2,by norm_num,by norm_num⟩
instance fairCoin_prob : IsProbabilityMeasure fairCoin := by unfold fairCoin; infer_instance

instance layerProb (L : ℕ→MarkLayer) (j : ℕ) : IsProbabilityMeasure (L j).law := (L j).prob

def stackLaw (L : ℕ→MarkLayer) : Measure StackWorld :=
  (iid ℤ fairCoin).prod (Measure.infinitePi fun j=>(L j).law)

instance stackLaw_prob (L : ℕ→MarkLayer) : IsProbabilityMeasure (stackLaw L) := by unfold stackLaw; infer_instance

def shiftWorld (a : ℤ) (w : StackWorld) : StackWorld := (shift a w.1,fun j=>shift a (w.2 j))

theorem shiftWorld_measurable (a : ℤ) : Measurable (shiftWorld a) :=
  ((shift_measurable a).comp measurable_fst).prodMk
    (Measurable.of_eval (fun j=>(shift_measurable a).comp ((measurable_pi_apply j).comp measurable_snd)))

theorem shiftWorld_preserving (L : ℕ→MarkLayer) (a : ℤ) :
    MeasurePreserving (shiftWorld a) (stackLaw L) (stackLaw L) := by
  have a1 : MeasurePreserving (shift a) (iid ℤ fairCoin) (iid ℤ fairCoin) :=
    ⟨shift_measurable a,iid_stationary fairCoin a⟩
  have b1 : MeasurePreserving (fun w : ℕ→ℤ→Option Bool=>fun j=>shift a (w j))
      (Measure.infinitePi fun j=>(L j).law) (Measure.infinitePi fun j=>(L j).law) := by
    refine ⟨Measurable.of_eval (fun j=>(shift_measurable a).comp (measurable_pi_apply j)),?_⟩
    rw [Measure.infinitePi_map_pi _ (fun _=>shift_measurable a)]
    simp_rw [fun j=>(L j).shiftInvariant a]
  exact a1.prod b1

def stagePaint : ℕ→StackWorld→ℤ→Bool
  | 0,w,x => w.1 x
  | n+1,w,x => (w.2 n x).getD (stagePaint n w x)

def settled (w : StackWorld) (x : ℤ) : Bool :=
  decide (∃ n : ℕ,∀ m : ℕ,n≤m→stagePaint m w x=true)

theorem prefix_shift (n : ℕ) (a : ℤ) (w : StackWorld) (x : ℤ) :
    stagePaint n (shiftWorld a w) x=stagePaint n w (x+a) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [stagePaint,stagePaint,ih]; rfl

theorem settled_shift (a : ℤ) (w : StackWorld) :
    settled (shiftWorld a w)=shift a (settled w) := by
  funext x
  unfold settled shift
  simp_rw [prefix_shift]

theorem prefix_measurable (n : ℕ) (x : ℤ) : Measurable (fun w=>stagePaint n w x) := by
  induction n with
  | zero => exact (measurable_pi_apply x).comp measurable_fst
  | succ n ih =>
    have mm : Measurable (fun w : StackWorld=>w.2 n x) :=
      (measurable_pi_apply x).comp ((measurable_pi_apply n).comp measurable_snd)
    exact (measurable_of_finite (fun pair : Option Bool×Bool=>pair.1.getD pair.2)).comp (mm.prodMk ih)

theorem settled_measurable : Measurable settled := by
  apply Measurable.of_eval
  intro x
  have A : MeasurableSet {w | settled w x=true} := by
    have e : {w | settled w x=true} =
        ⋃ n : ℕ, ⋂ m : ℕ, ⋂ (_ : n≤m),{w | stagePaint m w x=true} := by
      ext w
      simp [settled]
    rw [e]
    exact MeasurableSet.iUnion fun n=>MeasurableSet.iInter fun m=>MeasurableSet.iInter fun _=>
      (prefix_measurable m x) (measurableSet_singleton true)
  apply measurable_to_countable'
  intro b
  cases b with
  | true => exact A
  | false =>
    have e : (fun w=>settled w x) ⁻¹' {false}={w | settled w x=true}ᶜ := by
      ext w
      cases h : settled w x <;> simp [h]
    rw [e]
    exact A.compl

def stationaryStack (L : ℕ→MarkLayer) : Measure (ℤ→Bool) := (stackLaw L).map settled

theorem stationaryStack_stationary (L : ℕ→MarkLayer) : stationary (stationaryStack L) := by
  intro a
  unfold stationaryStack
  rw [Measure.map_map (shift_measurable a) settled_measurable]
  have e : shift a ∘ settled=settled ∘ shiftWorld a :=
    funext (fun w=>(settled_shift a w).symm)
  rw [e,←Measure.map_map settled_measurable (shiftWorld_measurable a), (shiftWorld_preserving L a).map_eq]

def layerHit (j : ℕ) (a : ℤ) (M : ℕ) : Set StackWorld :=
  (fun w=>w.2 j) ⁻¹' windowHit a M

theorem layerHit_measurable (j : ℕ) (a : ℤ) (M : ℕ) : MeasurableSet (layerHit j a M) :=
  (windowHit_measurable a M).preimage ((measurable_pi_apply j).comp measurable_snd)

theorem layerHit_exact (L : ℕ→MarkLayer) (j : ℕ) (a : ℤ) (M : ℕ) :
    stackLaw L (layerHit j a M)=(L j).law (windowHit a M) := by
  have e : (stackLaw L).map (fun w=>w.2 j)=(L j).law := by
    change (stackLaw L).map ((fun w : ℕ→ℤ→Option Bool=>w j) ∘ Prod.snd)=_
    rw [←Measure.map_map (measurable_pi_apply j) measurable_snd]
    unfold stackLaw
    rw [Measure.map_snd_prod,measure_univ,one_smul,Measure.infinitePi_map_eval]
  calc
    _ = (stackLaw L).map (fun w=>w.2 j) (windowHit a M) :=
      (Measure.map_apply ((measurable_pi_apply j).comp measurable_snd) (windowHit_measurable a M)).symm
    _ = _ := by rw [e]

theorem prefix_stable_after (w : StackWorld) (x : ℤ) (n : ℕ)
    (h : ∀ j, n≤j→w.2 j x=none) :
    ∀ m, n≤m→stagePaint m w x=stagePaint n w x := by
  intro m mn
  induction m,mn using Nat.le_induction with
  | base => rfl
  | succ m mn ih => rw [stagePaint,h m mn,Option.getD_none,ih]

theorem settled_eq_prefix (w : StackWorld) (x : ℤ) (n : ℕ)
    (h : ∀ j,n≤j→w.2 j x=none) :
    settled w x=stagePaint n w x := by
  have e:=prefix_stable_after w x n h
  unfold settled
  cases pf : stagePaint n w x with
  | false =>
    have z : ¬∃ j : ℕ,∀ m : ℕ,j≤m→stagePaint m w x=true := by
      rintro ⟨j,g⟩
      have a:=g (max n j) (le_max_right ..)
      rw [e _ (le_max_left ..),pf] at a
      contradiction
    rw [decide_eq_false z]
  | true =>
    rw [decide_eq_true ⟨n,fun m mn=>(e m mn).trans pf⟩]

theorem stack_sites_eventually_fixed (L : ℕ→MarkLayer) (h : (∑' j,(L j).risk 1)≠∞) :
    ∀ᵐ w ∂stackLaw L,∀ x : ℤ, ∃ n : ℕ,∀ m : ℕ,n≤m→stagePaint m w x=settled w x := by
  rw [ae_all_iff]
  intro x
  have B : (∑' j,stackLaw L (layerHit j x 1))≠∞ := by
    apply ne_top_of_le_ne_top h
    exact ENNReal.tsum_le_tsum (fun j=>by rw [layerHit_exact];exact (L j).touch x 1)
  have e:=ae_eventually_notMem B
  filter_upwards [e] with w hw
  obtain ⟨n,hn⟩:=eventually_atTop.mp hw
  have transparent : ∀ j,n≤j→w.2 j x=none := by
    intro j jn
    by_contra! a
    exact hn j jn ⟨0,by simpa using a⟩
  exact ⟨n,fun m mn=>(prefix_stable_after w x n transparent m mn).trans
    (settled_eq_prefix w x n transparent).symm⟩

def laterContact (n : ℕ) (a : ℤ) (M : ℕ) : Set StackWorld :=
  ⋃ k : ℕ,layerHit (n+k) a M

theorem laterContact_measurable (n : ℕ) (a : ℤ) (M : ℕ) :
    MeasurableSet (laterContact n a M) := MeasurableSet.iUnion fun k=>layerHit_measurable (n+k) a M

theorem stack_later_contact_budget (L : ℕ→MarkLayer) (n : ℕ) (a : ℤ) (M : ℕ) :
    stackLaw L (laterContact n a M)≤∑' k,(L (n+k)).risk M := by
  refine (measure_iUnion_le _).trans ?_
  exact ENNReal.tsum_le_tsum (fun k=>by rw [layerHit_exact]; exact (L (n+k)).touch a M)

def boxDifferent (n : ℕ) (a : ℤ) (M : ℕ) : Set StackWorld :=
  {w | view a M (settled w)≠view a M (stagePaint n w)}

theorem boxDifferent_subset (n : ℕ) (a : ℤ) (M : ℕ) :
    boxDifferent n a M⊆laterContact n a M := by
  intro w hw
  by_contra! H
  apply hw
  funext i
  apply settled_eq_prefix w _ n
  intro j jn
  by_contra! t
  have eq : n+(j-n)=j := Nat.add_sub_of_le jn
  apply H (Set.mem_iUnion.mpr ⟨j-n,?_⟩)
  rw [eq]
  exact ⟨i,t⟩

theorem stack_exact_window_coupling (L : ℕ→MarkLayer) (n : ℕ) (a : ℤ) (M : ℕ) :
    stackLaw L (boxDifferent n a M)≤∑' k,(L (n+k)).risk M := by
  exact (measure_mono (boxDifferent_subset n a M)).trans (stack_later_contact_budget L n a M)

theorem stationarity_finite_window_events (L : ℕ→MarkLayer) (n : ℕ) (a : ℤ) (M : ℕ)
    (E : Set (Fin M→Bool)) (hE : MeasurableSet E) :
    let μ := (stationaryStack L).map (view a M)
    let ν := (stackLaw L).map (fun w=>view a M (stagePaint n w))
    let err := stackLaw L (laterContact n a M)
    μ E≤ν E+err ∧ ν E≤μ E+err := by
  let f := view a M ∘ settled
  let g := fun w=>view a M (stagePaint n w)
  have mf : Measurable f := (view_measurable _ _).comp settled_measurable
  have mg : Measurable g := (view_measurable _ _).comp (Measurable.of_eval (prefix_measurable n))
  change ((stationaryStack L).map (view a M)) E≤_ ∧ (stackLaw L).map g E≤_
  unfold stationaryStack
  rw [Measure.map_map (view_measurable _ _) settled_measurable,Measure.map_apply mf hE,Measure.map_apply mg hE]
  have sub1 : f ⁻¹' E⊆(g ⁻¹' E) ∪ laterContact n a M := by
    intro w hw
    by_cases H : f w=g w
    · exact Or.inl (by change g w∈E; rw [←H]; exact hw)
    · exact Or.inr (boxDifferent_subset n a M H)
  have sub2 : g ⁻¹' E⊆(f ⁻¹' E) ∪ laterContact n a M := by
    intro w hw
    by_cases H : f w=g w
    · exact Or.inl (by change f w∈E; rw [H]; exact hw)
    · exact Or.inr (boxDifferent_subset n a M H)
  exact ⟨(measure_mono sub1).trans (measure_union_le _ _),
    (measure_mono sub2).trans (measure_union_le _ _)⟩

end
end C186AR
