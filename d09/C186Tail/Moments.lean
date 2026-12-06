module
public import C186Tail.Labels
public import C186AK.LatentEightWise

@[expose] public section

/-! The two observational powers on a shared rounded test type. Exact
eight-site moments suffice: distinct original labels themselves are not
assumed independent. -/
noncomputable section
namespace C186Tail
open Classical Finset MeasureTheory C186AT C186AK C186AJ
open scoped ENNReal symmDiff
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

private def fourMask (s : Fin 4→Finset ℤ) : Finset ℤ :=
  s 0 ∆ (s 1 ∆ (s 2 ∆ s 3))

private theorem card_mask_le (a b : Finset ℤ) : (a ∆ b).card≤a.card+b.card :=
  (Finset.card_le_card Finset.symmDiff_subset_union).trans (Finset.card_union_le _ _)

private theorem four_mask_card (s : Fin 4→Finset ℤ) (h : ∀j,(s j).card=2) :
    (fourMask s).card≤8 := by
  have h1 := card_mask_le (s 0) (s 1 ∆ (s 2 ∆ s 3))
  have h2 := card_mask_le (s 1) (s 2 ∆ s 3)
  have h3 := card_mask_le (s 2) (s 3)
  unfold fourMask
  simp only [h] at h1 h2 h3
  omega

private theorem four_mask_nonempty (s : Fin 4→Finset ℤ) (i : Fin 4)
    (p : (s i).Nonempty) (dis : ∀ j,j≠i→Disjoint (s i) (s j)) :
    (fourMask s).Nonempty := by
  obtain ⟨z,zs⟩:=p
  have q (j : Fin 4) (hj : j≠i) : z∉s j :=
    fun h=>Finset.disjoint_left.mp (dis j hj) zs h
  refine ⟨z,?_⟩
  fin_cases i
  · simp [fourMask,Finset.mem_symmDiff,q 1 (by decide),q 2 (by decide),q 3 (by decide)]; exact zs
  · simp [fourMask,Finset.mem_symmDiff,q 0 (by decide),q 2 (by decide),q 3 (by decide)]; exact zs
  · simp [fourMask,Finset.mem_symmDiff,q 0 (by decide),q 1 (by decide),q 3 (by decide)]; exact zs
  · simp [fourMask,Finset.mem_symmDiff,q 0 (by decide),q 1 (by decide),q 2 (by decide)]; exact zs

private theorem four_walsh (s : Fin 4→Finset ℤ) (y : BinaryLine) :
    (∏ j,walsh (s j) y)=walsh (fourMask s) y := by
  rw [Fin.prod_univ_four,mul_assoc,mul_assoc,walsh_symm,walsh_symm,walsh_symm]
  rfl

private theorem four_pair_layer_zero (μ : Measure BinaryLine) [IsProbabilityMeasure μ]
    (fair : FairK μ 8) (s : Fin 4→Finset ℤ) (i : Fin 4)
    (dis : ∀ j,j≠i→Disjoint (s i) (s j)) :
    (∫ y,∏ j,layer (s j) 2 y ∂μ)=0 := by
  let T (j : Fin 4) := (s j).powersetCard 2
  let V := ∀ j : Fin 4,↥(T j)
  have eq (y : BinaryLine) :
      (∏ j,layer (s j) 2 y)=∑ z : V,walsh (fourMask fun j=>(z j).val) y := by
    have each (j : Fin 4) : layer (s j) 2 y = ∑ z : ↥(T j),walsh z.val y := by
      unfold layer
      exact (Finset.sum_attach _ _).symm
    simp_rw [each]
    rw [Fintype.prod_sum]
    exact Finset.sum_congr rfl (fun _ _=>four_walsh _ y)
  simp_rw [eq]
  rw [integral_finsetSum _ (fun z _=>walsh_int μ _)]
  apply Finset.sum_eq_zero
  intro v _
  let w (j : Fin 4) := (v j).val
  have prop (j : Fin 4) : w j⊆s j ∧ (w j).card=2 :=
    Finset.mem_powersetCard.mp (v j).property
  have ne : (w i).Nonempty := Finset.card_pos.mp (by rw [(prop i).2]; decide)
  have nz := four_mask_nonempty w i ne (fun j jn=>
    (dis j jn).mono (prop i).1 (prop j).1)
  rw [true_walsh μ fair _ (four_mask_card w (fun j=>(prop j).2)),ite_eq_right nz.ne_empty]

def quadraticCell (L : ℕ) (A : Finset ℤ) (y : BinaryLine) : ℝ :=
  (2/(L:ℝ)^2)*layer A 2 y

theorem quadratic_cell_center (L : ℕ) (A : Finset ℤ) (y : BinaryLine) :
    quadraticCell L A y=(blockSum A y/(L:ℝ))^2-(A.card:ℝ)/(L:ℝ)^2 := by
  rw [div_pow,(block_low_powers A y).1,add_div,add_sub_cancel_left,quadraticCell,div_mul_eq_mul_div]

private theorem quadratic_cell_bound {L : ℕ} (L0 : 0<L)
    {A : Finset ℤ} (width : A.card≤3*L) (y : BinaryLine) :
    |quadraticCell L A y|≤12 := by
  have Lr : (0:ℝ)<L := by exact_mod_cast L0
  have wr : (A.card:ℝ)≤3*(L:ℝ) := by exact_mod_cast width
  have z : |blockSum A y|≤(A.card:ℝ) := by
    unfold blockSum
    refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
    simp [C186AK.spin_abs]
  have q : |blockSum A y/(L:ℝ)|≤3 := by
    rw [abs_div,abs_of_pos Lr]
    exact (div_le_iff₀ Lr).2 (z.trans wr)
  have u : (blockSum A y/(L:ℝ))^2≤9 := by
    have h := pow_le_pow_left₀ (abs_nonneg _) q 2
    rw [sq_abs] at h
    norm_num at h
    exact h
  have l1 : (1:ℝ)≤L := by exact_mod_cast L0
  have v : (A.card:ℝ)/(L:ℝ)^2≤3 := by
    apply (div_le_iff₀ (sq_pos_of_pos Lr)).2
    nlinarith only [wr, mul_nonneg Lr.le (sub_nonneg.mpr l1)]
  rw [quadratic_cell_center,abs_le]
  constructor
  · linarith only [v,sq_nonneg (blockSum A y/(L:ℝ))]
  · linarith only [u,div_nonneg (Nat.cast_nonneg (α:=ℝ) A.card) (sq_nonneg (L:ℝ))]

private theorem four_quadratic_zero (μ : Measure BinaryLine) [IsProbabilityMeasure μ]
    (fair : FairK μ 8) (L : ℕ) (s : Fin 4→Finset ℤ) (i : Fin 4)
    (dis : ∀ j,j≠i→Disjoint (s i) (s j)) :
    (∫ y,∏ j,quadraticCell L (s j) y ∂μ)=0 := by
  simp_rw [quadraticCell,Finset.prod_mul_distrib]
  rw [integral_const_mul,four_pair_layer_zero μ fair s i dis,mul_zero]

private def mirrored {ι : Type*} (p : Fin 4→ι) : Prop :=
  p 0=p 1 ∧ p 2=p 3 ∨ p 0=p 2 ∧ p 1=p 3 ∨ p 0=p 3 ∧ p 1=p 2

private theorem mirror_or_single {ι : Type*} (p : Fin 4→ι) :
    mirrored p ∨ ∃ j,∀ k,k≠j→p k≠p j := by
  by_contra! absent
  have H (i : Fin 4) := absent.2 i
  have P (i : Fin 4) :
      0≠i ∧ p 0=p i ∨ 1≠i ∧ p 1=p i ∨ 2≠i ∧ p 2=p i ∨ 3≠i ∧ p 3=p i := by
    obtain ⟨j,jne,eq⟩ := H i
    fin_cases j <;> tauto
  have h0 := P 0
  have h1 := P 1
  have h2 := P 2
  have h3 := P 3
  simp at h0 h1 h2 h3
  unfold mirrored at absent
  grind

private def mirrorTemplate {ι : Type*} (j : Fin 4) (x : ι×ι) (i : Fin 4) : ι :=
  if i=0 ∨ i=j then x.1 else x.2

private theorem pair_count {ι : Type*} [Fintype ι] :
    (Finset.univ.filter (mirrored : (Fin 4→ι)→Prop)).card≤3*(Fintype.card ι)^2 := by
  let S (j : Fin 4) := (Finset.univ : Finset (ι×ι)).image (mirrorTemplate j)
  have bound (j : Fin 4) : (S j).card≤(Fintype.card ι)^2 := by
    exact (Finset.card_image_le (s:=Finset.univ) (f:=mirrorTemplate j)).trans_eq (by
      simp [Fintype.card_prod,pow_two])
  have inc : (Finset.univ.filter (mirrored : (Fin 4→ι)→Prop))⊆S 1∪(S 2∪S 3) := by
    intro p hp
    have a := (Finset.mem_filter.mp hp).2
    rw [Finset.mem_union,Finset.mem_union]
    rcases a with ⟨e1,e2⟩|⟨e1,e2⟩|⟨e1,e2⟩
    · left
      apply Finset.mem_image.mpr
      refine ⟨(p 0,p 2),Finset.mem_univ _,?_⟩
      funext i
      fin_cases i <;> simp [mirrorTemplate] <;> assumption
    · right; left
      apply Finset.mem_image.mpr
      refine ⟨(p 0,p 1),Finset.mem_univ _,?_⟩
      funext i
      fin_cases i <;> simp [mirrorTemplate] <;> assumption
    · right; right
      apply Finset.mem_image.mpr
      refine ⟨(p 0,p 1),Finset.mem_univ _,?_⟩
      funext i
      fin_cases i <;> simp [mirrorTemplate] <;> assumption
  refine (Finset.card_le_card inc).trans ((Finset.card_union_le _ _).trans ?_)
  have b := Finset.card_union_le (S 2) (S 3)
  have b1 := bound 1
  have b2 := bound 2
  have b3 := bound 3
  omega

/-- The fourth moment for a quadratic test at a common rounded mesh type.
Four labels in which one occurs exactly once have integral zero by
actual eight-site transfer. At most three pairings of two indices remain. -/
theorem native_common_mesh_quadratic_fourth {ι : Type*} [Fintype ι]
    (μ : Measure BinaryLine) [IsProbabilityMeasure μ] (fair : FairK μ 8)
    {L : ℕ} (L0 : 0<L) (A : ι→Finset ℤ) (width : ∀ j,(A j).card≤3*L)
    (separate : Pairwise fun i j=>Disjoint (A i) (A j)) :
    ∫ y,(∑ j,quadraticCell L (A j) y)^4 ∂μ ≤
      3*(Fintype.card ι:ℝ)^2*12^4 := by
  let P := Fin 4→ι
  let Z (j : ι) := quadraticCell L (A j)
  let F (p : P) (y : BinaryLine) := ∏ i,Z (p i) y
  have prodBd (p : P) (y : BinaryLine) : |F p y|≤(12:ℝ)^4 := by
    unfold F
    rw [Finset.abs_prod]
    calc
      _ ≤ ∏ _i : Fin 4,(12:ℝ) := Finset.prod_le_prod₀ (fun _ _=>abs_nonneg _) (fun _ _=>quadratic_cell_bound L0 (width _) _)
      _ = _ := by norm_num
  have Zi (p : P) : Integrable (F p) μ := by
    apply Integrable.of_bound (C:=(12:ℝ)^4) ?_ (ae_of_all _ (fun y=>by rw [Real.norm_eq_abs]; exact prodBd p y))
    apply Measurable.aestronglyMeasurable
    apply Finset.measurable_fun_prod
    intro j _
    exact (Finset.measurable_fun_sum _ fun k _=>walsh_meas k).const_mul _
  have val (y : BinaryLine) : (∑ j,Z j y)^4=∑ p : P,F p y := Fintype.sum_pow _ _
  change (∫ y,(∑ j,Z j y)^4 ∂μ)≤_
  simp_rw [val]
  rw [integral_finsetSum _ (fun p _=>Zi p),←Finset.sum_filter_add_sum_filter_not Finset.univ mirrored]
  have nzero : (∑ p∈Finset.univ.filter (fun p : P=>¬mirrored p),∫ y,F p y ∂μ)=0 := by
    apply Finset.sum_eq_zero
    intro p hp
    obtain ⟨i,h⟩ := (mirror_or_single p).resolve_left (Finset.mem_filter.mp hp).2
    apply four_quadratic_zero μ fair L _ i
    intro j jn
    exact separate (h j jn).symm
  rw [nzero,add_zero]
  calc
    _ ≤ ∑ _p∈Finset.univ.filter (mirrored : P→Prop),(12:ℝ)^4 := by
      apply Finset.sum_le_sum
      intro p _
      have I := integral_mono (Zi p) (integrable_const ((12:ℝ)^4))
        (fun y=>(le_abs_self _).trans (prodBd p y))
      simpa using I
    _ = ((Finset.univ.filter (mirrored : P→Prop)).card:ℝ)*(12:ℝ)^4 := by
      simp [Finset.sum_const,nsmul_eq_mul]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast (pair_count (ι:=ι))

def quarticCell (L : ℕ) (A : Finset ℤ) (y : BinaryLine) : ℝ :=
  ((A.card:ℝ)/(L:ℝ))^4 * quartic A y

theorem quartic_cell_center {L : ℕ} (L0 : 0<L) (A : Finset ℤ) (y : BinaryLine) :
    quarticCell L A y=(blockSum A y/(L:ℝ))^4-
      (3*(A.card:ℝ)^2-2*(A.card:ℝ))/(L:ℝ)^4 := by
  have l : (L:ℝ)≠0 := by exact_mod_cast L0.ne'
  by_cases E : A=∅
  · simp [E,quarticCell,blockSum]
  have ha : 0<A.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr E)
  have ar : (A.card:ℝ)≠0 := by exact_mod_cast ha.ne'
  rw [quarticCell,quartic_centered _ _ ha]
  field_simp

private theorem quartic_cell_bound {L : ℕ} (L0 : 0<L)
    {A : Finset ℤ} (width : A.card≤3*L) (y : BinaryLine) :
    |quarticCell L A y|≤108 := by
  have Lr : (0:ℝ)<L := by exact_mod_cast L0
  have wr : (A.card:ℝ)≤3*(L:ℝ) := by exact_mod_cast width
  have z : |blockSum A y|≤(A.card:ℝ) := by
    unfold blockSum
    refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
    simp [C186AK.spin_abs]
  have q : |blockSum A y/(L:ℝ)|≤3 := by
    rw [abs_div,abs_of_pos Lr]
    exact (div_le_iff₀ Lr).2 (z.trans wr)
  have u : (blockSum A y/(L:ℝ))^4≤81 := by
    have h := pow_le_pow_left₀ (abs_nonneg _) q 4
    rw [show (4:ℕ)=2*2 by decide,pow_mul,sq_abs,←pow_mul] at h
    norm_num at h
    exact h
  have l1 : (1:ℝ)≤L := by exact_mod_cast L0
  have a0 : (0:ℝ)≤A.card := by positivity
  have P : 0≤3*(A.card:ℝ)^2-2*(A.card:ℝ) := by
    by_cases E : A.card=0
    · simp [E]
    have J : (1:ℝ)≤A.card := by exact_mod_cast Nat.pos_of_ne_zero E
    nlinarith only [mul_nonneg a0 (sub_nonneg.mpr J)]
  have ww := pow_le_pow_left₀ a0 wr 2
  have H := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1) l1 2
  have M : (3*(A.card:ℝ)^2-2*(A.card:ℝ))/(L:ℝ)^4≤27 := by
    apply (div_le_iff₀ (by positivity : 0<(L:ℝ)^4)).2
    nlinarith only [a0,ww, mul_nonneg (sq_nonneg (L:ℝ)) (sub_nonneg.mpr H)]
  rw [quartic_cell_center L0,abs_le]
  constructor
  · linarith only [M,pow_nonneg (by positivity : 0≤|(blockSum A y/(L:ℝ))|) 4,
      show 0≤(blockSum A y/(L:ℝ))^4 by positivity]
  · linarith only [u,div_nonneg P (by positivity : 0≤(L:ℝ)^4)]

/-- The second moment of the centered quartic mesh row on disjoint
actual label supports, using the existing exact eighth-degree
cross-cell cancellation. There is no assumption of independence. -/
theorem native_common_mesh_quartic_second {ι : Type*} [Fintype ι]
    (μ : Measure BinaryLine) [IsProbabilityMeasure μ] (fair : FairK μ 8)
    {L : ℕ} (L0 : 0<L) (A : ι→Finset ℤ) (width : ∀ j,(A j).card≤3*L)
    (separate : Pairwise fun i j=>Disjoint (A i) (A j)) :
    ∫ y,(∑ j,quarticCell L (A j) y)^2 ∂μ ≤ (Fintype.card ι:ℝ)*108^2 := by
  let Z (j : ι) := quarticCell L (A j)
  have formula (i j : ι) (y : BinaryLine) : Z i y*Z j y=
      (((A i).card:ℝ)/(L:ℝ))^4*(((A j).card:ℝ)/(L:ℝ))^4*
        (quartic (A i) y*quartic (A j) y) := by unfold Z quarticCell; ring
  have Zi (i j : ι) : Integrable (fun y=>Z i y*Z j y) μ := by
    simp_rw [formula i j]
    exact (quartic_pair_int μ (A i) (A j)).const_mul _
  have zero (i j : ι) (ij : i≠j) : (∫ y,Z i y*Z j y ∂μ)=0 := by
    simp_rw [formula i j]
    rw [integral_const_mul,original_block_cross μ fair _ _ (separate ij),mul_zero]
  have bds (i : ι) : (∫ y,Z i y*Z i y ∂μ)≤108^2 := by
    have I := integral_mono (Zi i i) (integrable_const ((108:ℝ)^2)) (fun y=>?_ )
    · simpa using I
    rw [←pow_two,←sq_abs]
    have a := quartic_cell_bound L0 (width i) y
    exact pow_le_pow_left₀ (abs_nonneg _) a 2
  change (∫ y,(∑ j,Z j y)^2 ∂μ)≤_
  simp_rw [pow_two,Finset.sum_mul_sum]
  rw [integral_finsetSum _ (fun i _=>integrable_finsetSum _ (fun j _=>Zi i j))]
  calc
    _ = ∑ i,(∫ y,Z i y*Z i y ∂μ) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [integral_finsetSum _ (fun j _=>Zi i j),Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
      intro j _ ij
      exact zero _ _ ij.symm
    _ ≤ ∑ _i : ι,(108:ℝ)^2 := Finset.sum_le_sum (fun i _=>bds i)
    _ = _ := by simp [Finset.sum_const,nsmul_eq_mul,pow_two]

end C186Tail
