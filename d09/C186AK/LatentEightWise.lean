module
public import C186AK.QuarticNoiseBound
public import C186AJ.FairField

@[expose] public section

/-! The latent moments come from the actual original two-sided material
law at arbitrary sites. No replacement by an iid latent word is used. -/
noncomputable section
namespace C186AK
open Finset MeasureTheory C186AJ C186Q
open scoped ENNReal symmDiff
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

theorem physical_atom (μ : Measure Field) (h : FairK μ 8)
    (s : Finset ℤ) (hs : s.card≤8) (v : s→Bool) :
    (μ.map (fun (y : Field) (i : s) => y i.val)).real {v}=(1/2:ℝ)^s.card := by
  classical
  let p (y : Field) (i : s) := y i.val
  let w (i : ℤ) : Bool := if hi : i∈s then v ⟨i,hi⟩ else false
  have meas : Measurable p := Measurable.of_eval (fun i => measurable_pi_apply i.val)
  have pre : p ⁻¹' {v} = Set.pi (s:Set ℤ) (fun i => {w i}) := by
    ext y
    constructor
    · intro hy i hi
      change p y=v at hy
      have g := congrFun hy ⟨i,hi⟩
      change y i=w i
      dsimp only [w]
      rw [dite_eq_left (show i∈s from hi)]
      exact g
    · intro hy
      change p y=v
      funext i
      have q := hy i i.property
      change y i.val=w i.val at q
      dsimp only [w] at q
      rw [dite_eq_left i.property] at q
      exact q
  rw [Measure.real,Measure.map_apply meas (measurableSet_singleton _),pre,h s w hs,ENNReal.toReal_pow]
  norm_num

theorem walsh_meas (s : Finset ℤ) : Measurable (walsh s : Field→ℝ) := by
  exact Finset.measurable_fun_prod _ (fun i _ => (measurable_of_finite spin).comp (measurable_pi_apply i))

theorem walsh_int (μ : Measure Field) [IsFiniteMeasure μ] (s : Finset ℤ) : Integrable (walsh s) μ := by
  apply Integrable.of_bound (C:=1) (walsh_meas s).aestronglyMeasurable
  exact ae_of_all _ (fun y => by rw [Real.norm_eq_abs,walsh_abs])

theorem true_walsh (μ : Measure Field) [IsProbabilityMeasure μ] (h : FairK μ 8)
    (s : Finset ℤ) (hs : s.card≤8) :
    (∫ y,walsh s y ∂μ)=if s=∅ then 1 else 0 := by
  classical
  by_cases he : s=∅
  · simp [he,walsh]
  let p (y : Field) (i : s) := y i.val
  let f (w : s→Bool) : ℝ := ∏ i : s,spin (w i)
  have mp : Measurable p := Measurable.of_eval (fun i => measurable_pi_apply i.val)
  have hi : Integrable f (μ.map p) := Integrable.of_finite
  have val (y : Field) : f (p y)=walsh s y := by
    unfold f p walsh
    exact Finset.prod_attach s (fun i => spin (y i))
  simp only [he,ite_false]
  simp_rw [←val]
  rw [←integral_map mp.aemeasurable hi.aestronglyMeasurable, integral_fintype hi]
  simp_rw [show ∀ v : s→Bool, (μ.map p).real {v}=(1/2:ℝ)^s.card from fun v => physical_atom μ h s hs v,
    smul_eq_mul,←Finset.mul_sum]
  unfold f
  rw [←Fintype.prod_sum (fun (_ : s) (z : Bool) => spin z)]
  have nen : Nonempty s := Finset.nonempty_coe_sort.mpr (Finset.nonempty_iff_ne_empty.mpr he)
  simp [spin,Finset.prod_const,Fintype.card_ne_zero,he]

theorem true_walsh_pair (μ : Measure Field) [IsProbabilityMeasure μ] (h : FairK μ 8)
    (s t : Finset ℤ) (card : s.card+t.card≤8) :
    (∫ y,walsh s y*walsh t y ∂μ)=if s=t then 1 else 0 := by
  classical
  simp_rw [walsh_symm]
  rw [true_walsh μ h]
  · by_cases e : s=t
    · simp [e]
    · simp [e, (not_congr (show s ∆ t=∅ ↔ s=t from symmDiff_eq_bot)).mpr e]
  · exact ((Finset.card_le_card Finset.symmDiff_subset_union).trans (Finset.card_union_le _ _)).trans card

theorem layer_int (μ : Measure Field) [IsFiniteMeasure μ] (s : Finset ℤ) (k : ℕ) :
    Integrable (layer s k) μ :=
  integrable_finsetSum _ (fun i _ => walsh_int μ i)

theorem layer_product_int (μ : Measure Field) [IsFiniteMeasure μ] (s t : Finset ℤ) (k l : ℕ) :
    Integrable (fun y => layer s k y*layer t l y) μ := by
  unfold layer
  simp_rw [Finset.sum_mul,Finset.mul_sum,walsh_symm]
  exact integrable_finsetSum _ (fun a _ => integrable_finsetSum _ (fun b _ => walsh_int μ _))

theorem true_layer_product (μ : Measure Field) [IsProbabilityMeasure μ] (h : FairK μ 8)
    (s t : Finset ℤ) (k l : ℕ) (sz : k+l≤8) :
    (∫ y,layer s k y*layer t l y ∂μ)=∑ a∈s.powersetCard k,∑ b∈t.powersetCard l,if a=b then 1 else 0 := by
  classical
  unfold layer
  simp_rw [Finset.sum_mul,Finset.mul_sum]
  have pair (a b : Finset ℤ) : Integrable (fun y => walsh a y*walsh b y) μ := by
    simp_rw [walsh_symm];exact walsh_int μ _
  rw [integral_finsetSum (s.powersetCard k) (fun a _ => integrable_finsetSum _ (fun b _ => pair a b))]
  apply Finset.sum_congr rfl;intro a ha
  rw [integral_finsetSum (t.powersetCard l) (fun b _ => pair a b)]
  apply Finset.sum_congr rfl;intro b hb
  exact true_walsh_pair μ h a b (by
    rw [(Finset.mem_powersetCard.mp ha).2,(Finset.mem_powersetCard.mp hb).2];exact sz)

theorem true_layer_disjoint (μ : Measure Field) [IsProbabilityMeasure μ] (h : FairK μ 8)
    {s t : Finset ℤ} (hd : Disjoint s t) {k l : ℕ} (hk : 0<k) (sz : k+l≤8) :
    (∫ y,layer s k y*layer t l y ∂μ)=0 := by
  classical
  rw [true_layer_product μ h s t k l sz]
  apply Finset.sum_eq_zero;intro a ha
  apply Finset.sum_eq_zero;intro b hb
  have e : a≠b := by
    intro e;subst b
    have hp : 0<a.card := (Finset.mem_powersetCard.mp ha).2 ▸ hk
    obtain ⟨x,hx⟩ := Finset.card_pos.mp hp
    exact (Finset.disjoint_left.mp hd) ((Finset.mem_powersetCard.mp ha).1 hx) ((Finset.mem_powersetCard.mp hb).1 hx)
  simp [e]

theorem true_layer_identical (μ : Measure Field) [IsProbabilityMeasure μ] (h : FairK μ 8)
    (s : Finset ℤ) (k l : ℕ) (sz : k+l≤8) :
    (∫ y,layer s k y*layer s l y ∂μ)=if k=l then (s.card.choose k:ℝ) else 0 := by
  classical
  rw [true_layer_product μ h s s k l sz]
  by_cases eq : k=l
  · subst l
    have v (a : Finset ℤ) (ha : a∈s.powersetCard k) :
        (∑ b∈s.powersetCard k,if a=b then (1:ℝ) else 0)=1 := by
      rw [Finset.sum_eq_single_of_mem a ha]
      · simp
      · intro b _ hn;simp [Ne.symm hn]
    rw [ite_eq_left rfl]
    calc
      _=∑ a∈s.powersetCard k,(1:ℝ) := Finset.sum_congr rfl v
      _=_ := by simp [Finset.card_powersetCard]
  · rw [ite_eq_right eq]
    apply Finset.sum_eq_zero;intro a ha
    apply Finset.sum_eq_zero;intro b hb
    have e : a≠b := by
      intro e;apply eq
      rw [←(Finset.mem_powersetCard.mp ha).2,e,(Finset.mem_powersetCard.mp hb).2]
    simp [e]

theorem quartic_pair_terms (μ : Measure Field) [IsProbabilityMeasure μ] (s t : Finset ℤ) :
    let c := fun u => pairCoeff (Finset.card u)
    let d := fun u => quadCoeff (Finset.card u)
    (∫ y,quartic s y*quartic t y ∂μ) =
      c s*c t*(∫ y,layer s 2 y*layer t 2 y ∂μ)+
      (c s*d t*(∫ y,layer s 2 y*layer t 4 y ∂μ)+
      (d s*c t*(∫ y,layer s 4 y*layer t 2 y ∂μ)+d s*d t*(∫ y,layer s 4 y*layer t 4 y ∂μ))) := by
  let c := fun u : Finset ℤ => pairCoeff u.card
  let d := fun u : Finset ℤ => quadCoeff u.card
  have e (y : Field) : quartic s y*quartic t y =
    c s*c t*(layer s 2 y*layer t 2 y)+
    (c s*d t*(layer s 2 y*layer t 4 y)+
    (d s*c t*(layer s 4 y*layer t 2 y)+d s*d t*(layer s 4 y*layer t 4 y))) := by
    unfold quartic c d; ring
  have b (n m : ℕ) (a : ℝ) : Integrable (fun y => a*(layer s n y*layer t m y)) μ :=
    (layer_product_int μ s t n m).const_mul _
  let A (y : Field) := c s*c t*(layer s 2 y*layer t 2 y)
  let B (y : Field) := c s*d t*(layer s 2 y*layer t 4 y)
  let C (y : Field) := d s*c t*(layer s 4 y*layer t 2 y)
  let D (y : Field) := d s*d t*(layer s 4 y*layer t 4 y)
  have a0 : Integrable A μ := b 2 2 _
  have b0 : Integrable B μ := b 2 4 _
  have c0 : Integrable C μ := b 4 2 _
  have d0 : Integrable D μ := b 4 4 _
  calc
    _=(∫ y,(A+(B+(C+D))) y ∂μ) := integral_congr_ae (ae_of_all _ e)
    _=(∫ y,A y ∂μ)+(∫ y,(B+(C+D)) y ∂μ) := integral_add a0 (b0.add (c0.add d0))
    _=(∫ y,A y ∂μ)+((∫ y,B y ∂μ)+(∫ y,(C+D) y ∂μ)) :=
      congrArg (fun r => (∫ y,A y ∂μ)+r) (integral_add b0 (c0.add d0))
    _=(∫ y,A y ∂μ)+((∫ y,B y ∂μ)+((∫ y,C y ∂μ)+(∫ y,D y ∂μ))) :=
      congrArg (fun r => (∫ y,A y ∂μ)+((∫ y,B y ∂μ)+r)) (integral_add c0 d0)
    _=_ := by simp [A,B,C,D,c,d,integral_const_mul]

theorem quartic_pair_int (μ : Measure Field) [IsFiniteMeasure μ] (s t : Finset ℤ) :
    Integrable (fun y => quartic s y*quartic t y) μ := by
  let c := fun u : Finset ℤ => pairCoeff u.card
  let d := fun u : Finset ℤ => quadCoeff u.card
  have e (y : Field) : quartic s y*quartic t y =
    c s*c t*(layer s 2 y*layer t 2 y)+
    (c s*d t*(layer s 2 y*layer t 4 y)+
    (d s*c t*(layer s 4 y*layer t 2 y)+d s*d t*(layer s 4 y*layer t 4 y))) := by
    unfold quartic c d; ring
  have b (n m : ℕ) (a : ℝ) : Integrable (fun y => a*(layer s n y*layer t m y)) μ :=
    (layer_product_int μ s t n m).const_mul _
  simp_rw [e]
  exact (b ..).add ((b ..).add ((b ..).add (b ..)))

theorem original_block_cross (μ : Measure Field) [IsProbabilityMeasure μ] (h : FairK μ 8)
    (s t : Finset ℤ) (d : Disjoint s t) :
    (∫ y,quartic s y*quartic t y ∂μ)=0 := by
  rw [quartic_pair_terms μ s t]
  simp [true_layer_disjoint μ h d (k:=2) (l:=2) (by decide) (by decide),
    true_layer_disjoint μ h d (k:=2) (l:=4) (by decide) (by decide),
    true_layer_disjoint μ h d (k:=4) (l:=2) (by decide) (by decide),
    true_layer_disjoint μ h d (k:=4) (l:=4) (by decide) (by decide)]

theorem original_block_second_exact (μ : Measure Field) [IsProbabilityMeasure μ] (h : FairK μ 8)
    (s : Finset ℤ) :
    (∫ y,quartic s y^2 ∂μ)=(pairCoeff s.card)^2*(s.card.choose 2:ℝ)+
      (quadCoeff s.card)^2*(s.card.choose 4:ℝ) := by
  simp_rw [pow_two]
  rw [quartic_pair_terms μ s s, true_layer_identical μ h s 2 2 (by decide),
    true_layer_identical μ h s 2 4 (by decide),true_layer_identical μ h s 4 2 (by decide),
    true_layer_identical μ h s 4 4 (by decide)]
  norm_num

end C186AK
