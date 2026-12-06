module
public import C186Tail.GroupCensus
public import C186Mixed.NativeBound
import Mathlib.Data.Finset.Max

@[expose] public section

/-! The original mixed-law coupling controls several actual heavy
mesh chunks through additive errors at a real physical gap. -/
noncomputable section
namespace C186Tail
open Classical Finset MeasureTheory C186AR C186AT C186AS C186BD
open C186DenseCost C186Mixed C186BJ C186BK
open scoped ENNReal C186AR C186AS C186BF C186BG C186BH
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000

def readsLeft (h : ℤ) (S : Set BinaryLine) : Prop :=
  ∀ y z,(∀ x≤h,y x=z x)→(y∈S↔z∈S)

def readsRight (h : ℤ) (S : Set BinaryLine) : Prop :=
  ∀ y z,(∀ x≥h,y x=z x)→(y∈S↔z∈S)

def mixCharge (b₀ bstar ξ : ℝ) (g : ℕ) : ℝ :=
  (4*(4:ℝ)^ξ*bstar+32*(4:ℝ)^ξ*b₀)*gain ξ g

section
variable {b₀ bstar ξ : ℝ} (b0 : 0<b₀) (b1 : b₀<1) (ξ1 : 1≤ξ) (bs : bstar∈Set.Icc (0:ℝ) 1)

/-- Indicator rectangle bound on the literal fixed material. A
previously verified whole-half coupling supplies one additive defect. -/
theorem native_fixed_material_rectangle {n : ℕ} (n0 : 0<n) {h : ℤ}
    {S T : Set BinaryLine} (sm : MeasurableSet S) (tm : MeasurableSet T)
    (s : readsLeft h S) (t : readsRight (h+(n:ℤ)) T) :
    let μ := denseMixedMaterial b0 b1 ξ1 bs
    μ.real (S∩T)≤μ.real S*μ.real T+mixCharge b₀ bstar ξ n := by
  let ξ0 : 0≤ξ := zero_le_one.trans ξ1
  let Q := originalDensePayload
  let P := rawPairLaw b0 b1 bs ξ0 Q
  let μ := nativeMaterial b0 b1 (mixEta_nonneg ξ) bs ξ0 Q
  have native : μ=denseMixedMaterial b0 b1 ξ1 bs := by
    have eta : mixEta ξ=ξ := max_eq_right ξ1
    have congrEta {η₁ η₂ : ℝ} (e₁ : 0≤η₁) (e₂ : 0≤η₂) (h : η₁=η₂) :
      nativeMaterial b0 b1 e₁ bs ξ0 Q = nativeMaterial b0 b1 e₂ bs ξ0 Q := by subst η₂; rfl
    exact congrEta _ _ eta
  let : IsProbabilityMeasure μ := native_material_probability b0 b1 (mixEta_nonneg ξ) bs ξ0 Q
  let o := Prod.fst ∘ renderedPair b0 b1 ξ (mid n) false
  let d := renderedPair b0 b1 ξ (mid n) true
  let g := shift (Y:=Bool) (-h)
  let old := g ∘ o
  let new := Prod.map g g ∘ d
  let B := mixedHalfBad b0 b1 ξ n
  let A := S×ˢT
  have st := (native_material_stationary_eight b0 b1 (mixEta_nonneg ξ) bs ξ0 Q
    originalDensePayload_eight).1
  have mo : Measurable o := measurable_fst.comp
    (native_rendered_pair_law b0 b1 bs ξ0 Q (mid n) false).measurable
  have md : Measurable d := (native_rendered_pair_law b0 b1 bs ξ0 Q (mid n) true).measurable
  have mg : Measurable g := shift_measurable (-h)
  obtain ⟨_,oldMap,newMap,mass⟩ := native_mixed_material_half_line_coupling b0 b1 bs ξ0 Q n n0
  have O : P.map old=μ := by
    unfold old
    rw [←Measure.map_map mg mo]
    change (P.map o).map g=μ
    rw [show P.map o=μ from oldMap]
    exact st (-h)
  have D : P.map new=μ.prod μ := by
    dsimp [new]
    rw [←Measure.map_map (mg.prodMap mg) md]
    change (P.map d).map (Prod.map g g)=_
    rw [show P.map d=μ.prod μ from newMap,←Measure.map_prod_map μ μ mg mg,st (-h)]
  have I : old⁻¹'(S∩T)⊆new⁻¹'A∪B := by
    intro w W
    by_cases H : w∈B
    · exact Or.inr H
    left
    change (g (d w).1∈S ∧ g (d w).2∈T)
    change old w∈S∧old w∈T at W
    constructor
    · apply (s (old w) (g (d w).1) ?_).1 W.1
      intro x hx
      change o w (x+ -h)=(d w).1 (x+ -h)
      by_contra eq
      exact H (Or.inl ⟨x+ -h,by omega,eq⟩)
    · apply (t (old w) (g (d w).2) ?_).1 W.2
      intro x hx
      change o w (x+ -h)=(d w).2 (x+ -h)
      by_contra eq
      exact H (Or.inr ⟨x+ -h,by omega,eq⟩)
  have bnd : P.real B≤mixCharge b₀ bstar ξ n := by
    have H := ENNReal.toReal_mono ENNReal.ofReal_ne_top mass
    have hb := bs.1
    simp only [mixEta,max_eq_right ξ1] at H
    rw [ENNReal.toReal_ofReal (by unfold gain; positivity)] at H
    exact H
  change (denseMixedMaterial b0 b1 ξ1 bs).real (S∩T)≤_
  rw [←native,←O,measureReal_def,Measure.map_apply (mg.comp mo) (sm.inter tm),O]
  change P.real (old⁻¹'(S∩T))≤μ.real S*μ.real T+_
  calc
    _ ≤ P.real (new⁻¹'A∪B) := measureReal_mono I (measure_ne_top P _)
    _ ≤ P.real (new⁻¹'A)+P.real B := measureReal_union_le _ _
    _ ≤ μ.real S*μ.real T+mixCharge b₀ bstar ξ n := by
      apply add_le_add _ bnd
      unfold Measure.real
      rw [←Measure.map_apply ((mg.prodMap mg).comp md) (sm.prod tm),D,Measure.prod_prod,ENNReal.toReal_mul]

end

end C186Tail
