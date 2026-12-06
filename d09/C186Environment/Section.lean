module
public import C186Environment.Budget
public import C186AT.Dense

@[expose] public section

/-! The two conditioning levels use different information. On long
contact the replacement's payload tape is independent of the preserved
mask; off long contact the original frozen-branch payload tapes are
independent between physical leaves and their projections are pairwise
fair. Sparse phase masks are not inferred to be independent. -/
noncomputable section
namespace C186Environment
open Set Finset MeasureTheory ProbabilityTheory C186AR C186AS C186AT
open scoped Classical ENNReal C186AR C186AS
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000
local instance : Fact (Nat.Prime 2) := ⟨by decide⟩

def payloadTape {S : ℕ} (z : BinaryLine×(ℤ→Grain S×Grain S)) : ℤ→Grain S :=
  fun k=>choosePayload (z.1 k) (z.2 k)

theorem payload_tape_measurable {S : ℕ} : Measurable (payloadTape (S:=S)) := by
  apply Measurable.of_eval
  intro k
  have a : Measurable (fun p : BinaryLine×(ℤ→Grain S×Grain S)=>p.1 k) :=
    (measurable_pi_apply k).comp measurable_fst
  have b : Measurable (fun p : BinaryLine×(ℤ→Grain S×Grain S)=>p.2 k) :=
    (measurable_pi_apply k).comp measurable_snd
  exact (measurable_of_finite (fun v : Bool×(Grain S×Grain S)=>choosePayload v.1 v.2)).comp
    (a.prodMk b)

theorem native_fresh_payload_tape_law {q S : ℕ} (a : Fin S≃BinaryField q) (bit : BinaryRead q) :
    ((iid ℤ (startCoin (zeroBranch q))).prod
      (iid ℤ ((flaggedWordLaw a bit).prod (unflaggedCodeLaw a bit)))).map payloadTape =
        iid ℤ (codeKernel a bit (uniformAnyHigh q)) := by
  let f := fun p : Bool×(Grain S×Grain S)=>choosePayload p.1 p.2
  let F := fun w : ℤ→Bool×(Grain S×Grain S)=>fun k=>f (w k)
  have mF : Measurable F := Measurable.of_eval fun k=>
    (measurable_of_finite f).comp (measurable_pi_apply k)
  change _ = _
  rw [show payloadTape=F ∘ zipper from rfl,←Measure.map_map mF zipper_measurable,
    zipper_iid]
  unfold F iid
  rw [Measure.infinitePi_map_pi _ (fun _=>measurable_of_finite f)]
  simp_rw [show ((startCoin (zeroBranch q)).prod
    ((flaggedWordLaw a bit).prod (unflaggedCodeLaw a bit))).map f =
    codeKernel a bit (uniformAnyHigh q) from native_fresh_payload_law a bit]

def frozenMaskPaint {S : ℕ} (starts active : BinaryLine) (w : ℤ→Grain S) : MarkedLine :=
  paintZ S starts active (fun k i=>valueAt (w k) i)

theorem frozen_mask_paint_measurable {S : ℕ} (starts active : BinaryLine) :
    Measurable (frozenMaskPaint (S:=S) starts active) := by
  apply Measurable.of_eval
  intro x
  exact paintZ_measurable x (fun _=>measurable_const) (fun _=>measurable_const)
    (fun k i=>(measurable_of_finite (fun g : Grain S=>valueAt g i)).comp (measurable_pi_apply k))

theorem frozen_mask_walsh {S : ℕ} (Q : Measure (Grain S)) [IsProbabilityMeasure Q]
    (fair : FiniteWalsh8 Q) (starts active : BinaryLine) :
    MarkWalsh8 ((iid ℤ Q).map (frozenMaskPaint starts active)) := by
  intro s non h8
  rw [integral_map (frozen_mask_paint_measurable starts active).aemeasurable
    (maskedWalsh_measurable s).aestronglyMeasurable]
  by_cases H : ∃ x∈s,∃ k,latest S starts x=some k ∧ active k=false
  · obtain ⟨x,hx,k,hk,hf⟩:=H
    have e (w : ℤ→Grain S) : maskedWalsh s (frozenMaskPaint starts active w)=0 :=
      Finset.prod_eq_zero hx (by simp [frozenMaskPaint,paintZ,hk,hf,markSign])
    simp_rw [e,integral_zero]
  · have e (w : ℤ→Grain S) :
        maskedWalsh s (frozenMaskPaint starts active w)=maskedWalsh s (denseRead starts w) := by
      unfold maskedWalsh
      refine Finset.prod_congr rfl fun x hx=>?_ 
      unfold frozenMaskPaint denseRead paintZ
      cases v : latest S starts x with
      | none => rfl
      | some k =>
        have b : active k=true := by
          cases ne : active k
          · exact (H ⟨x,hx,k,v,ne⟩).elim
          · rfl
        simp [b]
    simp_rw [e]
    exact denseRead_conditional Q fair starts s non h8

theorem native_long_frozen_mask_eight {q S : ℕ} (a : Fin S≃BinaryField q)
    (bit : BinaryRead q) (hb : bit≠0) (starts active : BinaryLine) :
    MarkWalsh8 (((iid ℤ (startCoin (zeroBranch q))).prod
      (iid ℤ ((flaggedWordLaw a bit).prod (unflaggedCodeLaw a bit)))).map
      (frozenMaskPaint starts active ∘ payloadTape)) := by
  rw [←Measure.map_map (frozen_mask_paint_measurable starts active) payload_tape_measurable,
    native_fresh_payload_tape_law]
  apply frozen_mask_walsh
  exact fun s non h8=>literal_code_eight_walsh a bit hb s non h8

/-- On the short section no high coefficient has to be exposed or
frozen. Conditional on a literal branch, distinct native field sites
have pairwise fair spins, directly in both retained source laws. -/
theorem native_short_frozen_pair_mean {q S : ℕ} (a : Fin S≃BinaryField q)
    (bit : BinaryRead q) (hb : bit≠0) (f : Bool) {i j : Fin S} (ne : i≠j) :
    ∫ w,sign (w i)*sign (w j) ∂(if f then flaggedWordLaw a bit else unflaggedCodeLaw a bit)=0 := by
  have H := native_frozen_leaf_walsh a bit hb f ({i,j}:Finset (Fin S))
    (by simp) (by simp [ne])
  simpa [ws,Finset.prod_pair ne] using H

end C186Environment
