module
public import C186BM.RawLeaf
public import C186AS.Contact

@[expose] public section


/-! Original sleeve paint with unmodified raw flags. The only
boundary charge on the right comes from the one actual latest
left start at the split, not from all tested future positions. -/
namespace C186BM
open Set MeasureTheory ProbabilityTheory C186AR C186AS C186BH C186BJ C186BK C186BL
open scoped Classical ENNReal C186AR C186AS C186BF C186BG C186BH
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

def renderRaw (C : Config D) (w : CommonWorld C) : ℤ→Option Bool :=
  paintZ C.width (bottomMark C w.1) (rawCode C w.2.1 w.2.2)
    (fun s i=>valueAt (if rawFlag C w.2.1 s then (w.2.2 s).2.1 else (w.2.2 s).2.2) i)

def rawBoundaryCode (C : Config D) (h : ℤ) (w : CommonWorld C) : Prop :=
  ∃ s,latest C.width (bottomMark C w.1) h=some s ∧ rawCode C w.2.1 w.2.2 s=true

theorem right_latest_agrees (C : Config D) {u U : Geometry} {h x s : ℤ}
    (shared : ∀ i,h < i → u i=U i) (q : latest C.width (bottomMark C u) x=some s)
    (hs : h<s) : latest C.width (bottomMark C U) x=some s := by
  have S := latest_spec q
  have eq (i : ℤ) (H : h < i) : bottomMark C u i=bottomMark C U i := by
    unfold bottomMark marker
    rw [shared i H]
  apply latest_of_max S.1 ((eq s hs).symm.trans S.2.1)
  intro i hi hz
  by_cases H : h < i
  · exact S.2.2 i hi ((eq i H).trans hz)
  · exact (le_of_not_gt H).trans hs.le

private theorem previous_latest_at_split (C : Config D) (u : Geometry) {h x s : ℤ}
    (q : latest C.width (bottomMark C u) x=some s)
    (hx : h<x) (hs : s≤h) : latest C.width (bottomMark C u) h=some s := by
  have S := latest_spec q
  have K := mem_sleeve.mp S.1
  apply latest_of_max (mem_sleeve.mpr ⟨hs,hx.trans K.2⟩) S.2.1
  intro i hi hz
  by_contra! H
  have J := mem_sleeve.mp hi
  exact (not_le_of_gt H) (S.2.2 i (mem_sleeve.mpr ⟨J.1.trans hx.le,by omega⟩) hz)

private theorem raw_paint_inactive (C : Config D) (w : CommonWorld C) {h x : ℤ}
    (hx : h<x) (no : ¬∃ s,latest C.width (bottomMark C w.1) x=some s ∧ h<s)
    (zero : ¬rawBoundaryCode C h w) : renderRaw C w x=none := by
  unfold renderRaw paintZ
  cases q : latest C.width (bottomMark C w.1) x with
  | none=>rfl
  | some s=>
    have h := le_of_not_gt ((fun hs=>no ⟨s,q,hs⟩) : ¬h<s)
    have v : rawCode C w.2.1 w.2.2 s=false := by
      cases c : rawCode C w.2.1 w.2.2 s
      · rfl
      · exact False.elim (zero ⟨s,previous_latest_at_split C w.1 q hx h,c⟩)
    simp [v]

/-- The two unmodified paint fields agree on the shared left; this
does not require either enclosing cell's far wall to be shared. -/
theorem raw_paint_shared_left (C : Config D) (w v : CommonWorld C) {x h : ℤ}
    (xh : x≤h) (geom : ∀ i,i≤h → w.1 i=v.1 i)
    (tape : ∀ j : PhysicalNode D,j.2≤h → w.2.1 j=v.2.1 j)
    (leaf : ∀ i,i≤h → w.2.2 i=v.2.2 i) :
    renderRaw C w x=renderRaw C v x := by
  have E : liveStarts C.width (bottomMark C w.1) x=liveStarts C.width (bottomMark C v.1) x := by
    ext s
    simp only [liveStarts,Finset.mem_filter]
    constructor <;> rintro ⟨hs,hm⟩ <;> refine ⟨hs,?_⟩
    · simpa only [bottomMark,marker,geom s ((mem_sleeve.mp hs).1.trans xh)] using hm
    · simpa only [bottomMark,marker,geom s ((mem_sleeve.mp hs).1.trans xh)] using hm
  have z : latest C.width (bottomMark C w.1) x=latest C.width (bottomMark C v.1) x := by
    unfold latest
    rw [E]
  unfold renderRaw paintZ
  rw [←z]
  cases q : latest C.width (bottomMark C w.1) x with
  | none=>rfl
  | some s=>
    have sh := (mem_sleeve.mp (latest_spec q).1).1.trans xh
    simp only [rawCode,rawFlag,tape (0,s) sh,leaf s sh]

/-- For the entire raw future at or after g, the only possible
discrepancy on the shared right is a true raw coded boundary leaf.
Its start is the real latest start at the split in its own world. -/
theorem raw_paint_shared_right_boundary (C : Config D) (w v : CommonWorld C) {x h : ℤ}
    (hx : h<x) (geom : ∀ i,h < i → w.1 i=v.1 i)
    (tape : ∀ j : PhysicalNode D,h<j.2 → w.2.1 j=v.2.1 j)
    (leaf : ∀ i,h < i → w.2.2 i=v.2.2 i)
    (diff : renderRaw C w x≠renderRaw C v x) :
    x<h+(C.width:ℤ) ∧ (rawBoundaryCode C h w ∨ rawBoundaryCode C h v) := by
  have no (p q : CommonWorld C)
      (G : ∀ i,h < i → p.1 i=q.1 i)
      (T : ∀ j : PhysicalNode D,h<j.2 → p.2.1 j=q.2.1 j)
      (L : ∀ i,h < i → p.2.2 i=q.2.2 i)
      (D : renderRaw C p x≠renderRaw C q x) :
      ¬∃ s,latest C.width (bottomMark C p.1) x=some s ∧ h<s := by
    rintro ⟨s,hs,sh⟩
    have H := right_latest_agrees C G hs sh
    apply D
    unfold renderRaw paintZ
    rw [hs,H]
    simp only [rawCode,rawFlag,T (0,s) sh,L s sh]
  have nw := no w v geom tape leaf diff
  have nv := no v w (fun i q=>(geom i q).symm) (fun i q=>(tape i q).symm)
    (fun i q=>(leaf i q).symm) (Ne.symm diff)
  constructor
  · by_contra! H
    have empty (p : CommonWorld C)
        (N : ¬∃ s,latest C.width (bottomMark C p.1) x=some s ∧ h<s) :
        renderRaw C p x=none := by
      unfold renderRaw paintZ
      cases E : latest C.width (bottomMark C p.1) x with
      | none=>rfl
      | some s=>
        have Q : s≤h := le_of_not_gt (fun hs=>N ⟨s,E,hs⟩)
        have R := (mem_sleeve.mp (latest_spec E).1).2
        omega
    exact diff ((empty w nw).trans (empty v nv).symm)
  · by_contra! H
    exact diff ((raw_paint_inactive C w hx nw H.1).trans (raw_paint_inactive C v hx nv H.2).symm)

private theorem raw_code_measurable (C : Config D) (s : ℤ) :
    Measurable (fun p : PhysicalUpdateField C×LeafField C=>rawCode C p.1 p.2 s) := by
  have F : Measurable (fun w : PhysicalUpdateField C=>rawFlag C w s) :=
    (measurable_pi_apply false).comp (measurable_fst.comp (measurable_pi_apply (0,s)))
  have G : Measurable (fun w : LeafField C=>(w s).1) := measurable_fst.comp (measurable_pi_apply s)
  exact (measurable_of_finite (fun p : Bool×Bool=>p.1 || p.2)).comp (F.prodMap G)

theorem raw_selected_code_mass (C : Config D) (Q₁ Q₀ : Measure (Grain C.width))
    [IsProbabilityMeasure Q₁] [IsProbabilityMeasure Q₀] (s : ℤ) :
    ((physicalUpdateLaw C).prod (leafFieldLaw C Q₁ Q₀))
      {p | rawCode C p.1 p.2 s=true}=ENNReal.ofReal (C.delta:ℝ) := by
  let F := fun w : PhysicalUpdateField C=>rawFlag C w s
  let G := fun w : LeafField C=>(w s).1
  let E : Set (Bool×Bool) := {p | p.1 || p.2}
  have mF : Measurable F := (measurable_pi_apply false).comp
    (measurable_fst.comp (measurable_pi_apply (0,s)))
  have mG : Measurable G := measurable_fst.comp (measurable_pi_apply s)
  have mE : MeasurableSet E := MeasurableSet.of_discrete
  change ((physicalUpdateLaw C).prod (leafFieldLaw C Q₁ Q₀)) ((Prod.map F G) ⁻¹' E)=_
  rw [←Measure.map_apply (mF.prodMap mG) mE,←Measure.map_prod_map _ _ mF mG,
    show (physicalUpdateLaw C).map F=startCoin (flagRateUnit C) from native_leaf_coordinate_law C s false,
    show (leafFieldLaw C Q₁ Q₀).map G=startCoin (extraRate C) from extra_projection C Q₁ Q₀ s]
  exact code_pair_probability C

/-- Conditional only on own geometry, there is at most one fixed
raw boundary code to charge, at its actual selected start. -/
theorem raw_boundary_mass_by_geometry (C : Config D) (Q₁ Q₀ : Measure (Grain C.width))
    [IsProbabilityMeasure Q₁] [IsProbabilityMeasure Q₀] (u : Geometry) (h : ℤ) :
    ((physicalUpdateLaw C).prod (leafFieldLaw C Q₁ Q₀))
      {p | rawBoundaryCode C h (u,p)}≤ENNReal.ofReal (C.delta:ℝ) := by
  cases e : latest C.width (bottomMark C u) h with
  | none =>
    have H : {p : PhysicalUpdateField C×LeafField C | rawBoundaryCode C h (u,p)}=∅ := by
      ext p
      simp [rawBoundaryCode,e]
    rw [H,measure_empty]
    exact (zero_le : (0:ℝ≥0∞)≤_)
  | some s =>
    have H : {p : PhysicalUpdateField C×LeafField C | rawBoundaryCode C h (u,p)}=
        {p | rawCode C p.1 p.2 s=true} := by
      ext p
      simp [rawBoundaryCode,e]
    rw [H,raw_selected_code_mass C Q₁ Q₀ s]

private theorem raw_boundary_measurable (C : Config D) (h : ℤ) :
    MeasurableSet {w : CommonWorld C | rawBoundaryCode C h w} := by
  have m : Measurable (fun w : CommonWorld C=>renderRaw C w h) := by
    have f (s : ℤ) : Measurable (fun w : CommonWorld C=>rawFlag C w.2.1 s) :=
      (measurable_pi_apply false).comp (measurable_fst.comp
        ((measurable_pi_apply (0,s)).comp (measurable_fst.comp measurable_snd)))
    have g (s : ℤ) : Measurable (fun w : CommonWorld C=>w.2.2 s) :=
      (measurable_pi_apply s).comp (measurable_snd.comp measurable_snd)
    apply paintZ_measurable h
    · intro s
      exact ((measurable_pi_apply s).comp (marker_measurable (C.rates 0))).comp measurable_fst
    · intro s
      exact (raw_code_measurable C s).comp measurable_snd
    · intro s i
      exact (measurable_of_finite (fun z : Bool×LeafSample C.width=>
        valueAt (if z.1 then z.2.2.1 else z.2.2.2) i)).comp ((f s).prodMk (g s))
  have e : {w : CommonWorld C | rawBoundaryCode C h w}=
      (fun w : CommonWorld C=>renderRaw C w h) ⁻¹' ({none}ᶜ) := by
    ext w
    unfold renderRaw paintZ
    cases q : latest C.width (bottomMark C w.1) h with
    | none=>simp [rawBoundaryCode,q]
    | some s=>cases t : rawCode C w.2.1 w.2.2 s <;> simp [rawBoundaryCode,q,t]
  rw [e]
  exact m (measurableSet_singleton none).compl

/-- Averaging the actual fixed-geometry correction still costs at
most one δ per world. This is a single boundary event for the
entire future, not a separate charge for every tested site. -/
theorem raw_boundary_mass (C : Config D) (Q₁ Q₀ : Measure (Grain C.width))
    [IsProbabilityMeasure Q₁] [IsProbabilityMeasure Q₀] (h : ℤ) :
    commonWorldLaw C Q₁ Q₀ {w | rawBoundaryCode C h w}≤ENNReal.ofReal (C.delta:ℝ) := by
  unfold commonWorldLaw
  rw [Measure.prod_apply (raw_boundary_measurable C h)]
  calc
    _≤∫⁻ _ : Geometry, ENNReal.ofReal (C.delta:ℝ) ∂uniformLine :=
      lintegral_mono (fun u=>raw_boundary_mass_by_geometry C Q₁ Q₀ u h)
    _=_ := by rw [lintegral_const,measure_univ,mul_one]

/-- At a real paint owner with no ancestor changes along its actual
route, the complete native observed symbol (including transparency
and the selected payload) is exactly the raw paint. -/
theorem native_paint_eq_raw_at_quiet_owner (C : Config D) (p : CommonWorld C) {x s l r : ℤ}
    (q : latest C.width (bottomMark C p.1) x=some s)
    (b : rootAt C p.1 s=some (l,r))
    (quiet : ∀ j<D,¬nativeChangedAt C b p.2.1 j) :
    renderCommon C p x=renderRaw C p x := by
  have C0 := cellAt_some.mp (terminal_bottom_cell C b)
  have s0 : (cutBounds C b D).1=s := by
    by_contra H
    have F := C0.2.2.2.2 s (lt_of_le_of_ne C0.1 H) C0.2.1
    rw [(latest_spec q).2.1] at F
    contradiction
  have E : anchoredFlag C p.1 (replayRootField C p.2.1) s=rawFlag C p.2.1 s := by
    rw [native_flag_eq_descended_if_identity C b p.2.1 D quiet,native_terminal_cut_is_raw,s0]
  unfold renderCommon renderSparse renderRaw paintZ
  change (match latest C.width (bottomMark C p.1) x with
    | none=>_ | some i=>_) = (match latest C.width (bottomMark C p.1) x with
    | none=>_ | some i=>_)
  rw [q]
  simp only [codeAt,payloadAt,E,rawCode]

end
end C186BM
