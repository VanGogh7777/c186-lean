module
public import C186AT.Leaf

@[expose] public section


/-! Dense layers use true independent starts and preassigned full correlated
grains. Independence is between the chosen grains, not within them. -/
namespace C186AT
open Set Finset MeasureTheory ProbabilityTheory C186AR C186AS
open scoped Classical ENNReal C186AR C186AS
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 5100000

def FiniteWalsh8 {T : ℕ} (Q : Measure (Grain T)) : Prop :=
  ∀ s : Finset (Fin T),s.Nonempty → s.card ≤ 8 → moment Q s=0

def zipper {I X Y : Type*} (w : (I → X)×(I → Y)) : I → X×Y := fun i=>(w.1 i,w.2 i)

theorem zipper_measurable {I X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] :
    Measurable (zipper (I:=I) (X:=X) (Y:=Y)) :=
  Measurable.of_eval fun i=>((measurable_pi_apply i).comp measurable_fst).prodMk
    ((measurable_pi_apply i).comp measurable_snd)

theorem zipper_iid {I X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    ((iid I μ).prod (iid I ν)).map zipper=iid I (μ.prod ν) := by
  unfold iid
  symm
  apply (Measure.isProjectiveLimit_infinitePi (fun _ : I=>μ.prod ν)).unique
  intro s
  let zipS := (MeasurableEquiv.arrowProdEquivProdArrow X Y (↥s)).symm
  have F : s.restrict ∘ zipper =
      zipS ∘ Prod.map (s.restrict : (I → X) → (↥s → X)) (s.restrict : (I → Y) → (↥s → Y)) := rfl
  rw [Measure.map_map (Finset.measurable_restrict _) zipper_measurable,F,
    ←Measure.map_map zipS.measurable ((Finset.measurable_restrict _).prodMap (Finset.measurable_restrict _)),
    ←Measure.map_prod_map _ _ (Finset.measurable_restrict _) (Finset.measurable_restrict _),
    Measure.infinitePi_map_restrict,Measure.infinitePi_map_restrict]
  exact (measurePreserving_arrowProdEquivProdArrow X Y (↥s)
    (fun _=>μ) (fun _=>ν)).symm.map_eq

def denseRead {T : ℕ} (z : BinaryLine) (w : ℤ → Grain T) : MarkedLine :=
  paintZ T z (fun _=>true) (fun k i=>valueAt (w k) i)

theorem denseRead_conditional {T : ℕ} (Q : Measure (Grain T)) [IsProbabilityMeasure Q]
    (HQ : FiniteWalsh8 Q) (z : BinaryLine) (s : Finset ℤ) (non : s.Nonempty) (hs : s.card ≤ 8) :
    (∫ w,maskedWalsh s (denseRead z w) ∂iid ℤ Q)=0 := by
  by_cases no : ∃ x∈s,latest T z x=none
  · obtain ⟨x,hx,ex⟩:=no
    have H (w : ℤ → Grain T) : maskedWalsh s (denseRead z w)=0 :=
      Finset.prod_eq_zero hx (by simp [denseRead,paintZ,ex,markSign])
    simp_rw [H,integral_zero]
  · let own (x : ℤ) := (latest T z x).getD x
    have H (x : ℤ) (hx : x∈s) : latest T z x=some (own x) := by
      cases r : latest T z x with
      | none => exact (no ⟨x,hx,r⟩).elim
      | some _ => simp [own,r]
    have C (x : ℤ) (hx : x∈s) : own x ≤ x ∧ x < own x+T :=
      mem_sleeve.mp (latest_spec (H x hx)).1
    obtain ⟨x,hx⟩:=non
    have hT : 0 < T := by have h:=C x hx;omega
    let i (x : ℤ) : Fin T :=
      if h : offset x (own x) < T then ⟨offset x (own x),h⟩ else ⟨0,hT⟩
    have V (x : ℤ) (hx : x∈s) : (i x).val=offset x (own x) := by
      have d := C x hx
      have e : offset x (own x) < T := by unfold offset;omega
      simp [i,e]
    let I := s.image own
    let A (k : ℤ) := s.filter (fun x=>own x=k)
    let P (k : ℤ) := (A k).image i
    have inj (k : ℤ) : Set.InjOn i (A k:Set ℤ) := by
      intro x' ax y ay eq
      obtain ⟨h₁,k₁⟩:=Finset.mem_filter.mp ax
      obtain ⟨h₂,k₂⟩:=Finset.mem_filter.mp ay
      have E := congrArg Fin.val eq
      rw [V x' h₁,V y h₂,k₁,k₂] at E
      have C₁ := C x' h₁
      have C₂ := C y h₂
      unfold offset at E
      omega
    have hcount (k : ℤ) : (P k).card ≤ 8 :=
      (Finset.card_image_of_injOn (inj k)).le.trans ((Finset.card_filter_le _ _).trans hs)
    have ne (k : ℤ) (hk : k∈I) : (P k).Nonempty := by
      obtain ⟨z',h',eq⟩:=Finset.mem_image.mp hk
      exact ⟨i z',Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨h',eq⟩)⟩
    have E (w : ℤ → Grain T) : maskedWalsh s (denseRead z w)=∏ k∈I,ws (P k) (w k) := by
      unfold maskedWalsh
      rw [←Finset.prod_fiberwise_of_maps_to (t:=I) (g:=own) (fun x hx=>Finset.mem_image_of_mem _ hx)]
      apply Finset.prod_congr rfl
      intro k _
      unfold ws P
      rw [Finset.prod_image (inj k)]
      apply Finset.prod_congr rfl
      intro y hy
      obtain ⟨hy,ey⟩:=Finset.mem_filter.mp hy
      have u : latest T z y=some k := ey ▸ H y hy
      have v : (i y).val=offset y k := ey ▸ V y hy
      unfold denseRead paintZ
      rw [u]
      change sign (valueAt (w k) (offset y k))=sign (w k (i y))
      unfold valueAt
      rw [dite_eq_left (v ▸ (i y).isLt)]
      congr 2
      exact Fin.ext v.symm
    simp_rw [E]
    rw [iid_finite_coordinate_moments _ _ _ (fun _=>ws_measurable _)]
    have nk : own x∈I := Finset.mem_image_of_mem _ hx
    exact Finset.prod_eq_zero nk (HQ _ (ne _ nk) (hcount _))

theorem native_dense_eight_marked (T : ℕ) (θ : UnitRate) (Q : Measure (Grain T))
    [IsProbabilityMeasure Q] (hq : FiniteWalsh8 Q) :
    MarkWalsh8 (denseMarked T θ Q).law := by
  intro s non h8
  let μ := (iid ℤ (startCoin θ)).prod (iid ℤ Q)
  change (∫ w,maskedWalsh s w ∂denseLaw T θ Q)=0
  unfold denseLaw grainPackage
  rw [←zipper_iid (startCoin θ) Q,Measure.map_map (markDense_measurable T) zipper_measurable,
    integral_map ((markDense_measurable T).comp zipper_measurable).aemeasurable
      (maskedWalsh_measurable s).aestronglyMeasurable]
  let f : BinaryLine×(ℤ → Grain T) → ℝ := fun z=>maskedWalsh s (denseRead z.1 z.2)
  change (∫ w,f w ∂μ)=0
  have fi : Integrable f μ := by
    apply Integrable.of_bound (C:=1) (((maskedWalsh_measurable s).comp (markDense_measurable T)).comp
      zipper_measurable).aestronglyMeasurable
    exact ae_of_all _ (fun z=>by
      change ‖maskedWalsh s (denseRead z.1 z.2)‖ ≤ 1
      rw [Real.norm_eq_abs,maskedWalsh,Finset.abs_prod]
      simpa using Finset.prod_le_prod₀ (s:=s)
        (f:=fun x=>|markSign (denseRead z.1 z.2 x)|) (g:=fun _=>1)
        (fun _ _=>abs_nonneg _) (fun x _=>markSign_abs (denseRead z.1 z.2 x)))
  unfold μ at *
  rw [integral_prod _ fi]
  have H (z : BinaryLine) : (∫ w,f (z,w) ∂iid ℤ Q)=0 :=
    denseRead_conditional Q hq z s non h8
  simp_rw [H,integral_zero]

end
end C186AT
