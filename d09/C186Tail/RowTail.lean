module
public import C186Tail.Census

@[expose] public section

/-! Quantitative row census bounds under the original eight-site law,
using degree 8 rather than independence of latent label excursions. -/
noncomputable section
namespace C186Tail
open Classical Finset MeasureTheory C186AT C186Intensity C186Pivot C186AK C186AJ
open scoped ENNReal C186AR
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2900000

def manyBad (a : ℤ) (N k : ℕ) (t s : ℝ) (U : Finset ℕ) : Set BinaryLine :=
  {y | s * (U.card:ℝ) < ((U∩badLabels a N k t y).card:ℝ)}

private theorem mesh_markov (μ : Measure BinaryLine) [IsProbabilityMeasure μ]
    {X : BinaryLine→ℝ} {p : ℕ} (even : Even p)
    (hi : Integrable (fun y=>X y^p) μ) {v A : ℝ} (vp : 0<v)
    (mom : ∫ y,X y^p ∂μ≤A) :
    μ.real {y | v<X y}≤A/v^p := by
  have h : {y | v<X y}⊆{y | v^p≤X y^p} := by
    intro y yy
    exact pow_le_pow_left₀ vp.le (show v<X y from yy).le _
  have B := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ (fun y=>even.pow_nonneg (X y))) hi (v^p)
  apply (le_div_iff₀ (pow_pos vp _)).2
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left (measureReal_mono (μ:=μ) h (measure_ne_top μ _))
    (pow_nonneg vp.le _)).trans (B.trans mom)

private theorem cut_moment_integrable (μ : Measure BinaryLine) [IsFiniteMeasure μ]
    {ι : Type*} [Fintype ι] (A : ι→Finset ℤ) (L p : ℕ) (four : Bool) :
    Integrable (fun y=>(∑ j,if four then quarticCell L (A j) y else quadraticCell L (A j) y)^p) μ := by
  let W := Finset.univ.biUnion A
  let R : BinaryLine→(W→Bool) := fun y x=>y x.val
  let extend (w : W→Bool) (z : ℤ) := if h : z∈W then w ⟨z,h⟩ else false
  let X (w : W→Bool) := (∑ j, if four then quarticCell L (A j) (extend w)
    else quadraticCell L (A j) (extend w))^p
  have M : Measurable R := Measurable.of_eval (fun z=>measurable_pi_apply z.val)
  have I : Integrable X (μ.map R) := Integrable.of_finite
  have E (y : BinaryLine) (j : ι) (z : ℤ) (h : z∈A j) : extend (R y) z=y z := by
    have H : z∈W := Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,h⟩
    simp [extend,R,H]
  have cell (y : BinaryLine) (j : ι) (n : ℕ) : layer (A j) n (extend (R y))=layer (A j) n y := by
    apply Finset.sum_congr rfl
    intro B hB
    apply Finset.prod_congr rfl
    intro z hz
    rw [E y j z ((Finset.mem_powersetCard.mp hB).1 hz)]
  have exact (y : BinaryLine) :
      (X ∘ R) y=(∑ j,if four then quarticCell L (A j) y else quadraticCell L (A j) y)^p := by
    unfold X
    simp only [Function.comp_apply]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    cases four <;> simp [quarticCell,quartic,quadraticCell,cell]
  simp_rw [←exact]
  exact (integrable_map_measure (measurable_of_finite X).aestronglyMeasurable M.aemeasurable).mp I

private theorem row_quadratic_tail (μ : Measure BinaryLine) [IsProbabilityMeasure μ]
    (fair : FairK μ 8) {a : ℤ} {k q : ℕ} {U : Finset ℕ} {c : MeshColor}
    (hc : c∈meshColors k q) {v : ℝ} (vp : 0<v)
    (base : 3*(U.card:ℝ)/(labelWidth k:ℝ)≤v) :
    μ.real {y | 2*v<meshEnergy a k q 1 U c y}≤
      (3*(U.card:ℝ)^2*12^4)/v^4 := by
  let R := colorLabels U c.2
  let A (b : R) := cellSites a k q c b.val
  let L := labelWidth k
  have L0 : 0<L := pow_pos (by decide : 0<(2:ℕ)) _
  have Lr : (0:ℝ)<L := by exact_mod_cast L0
  have cU : Fintype.card R≤U.card := by
    rw [Fintype.card_coe]
    exact Finset.card_filter_le _ _
  have cr : (Fintype.card R:ℝ)≤(U.card:ℝ) := by exact_mod_cast cU
  have means : ∑ b : R,(((A b).card:ℝ)/(L:ℝ)^2)≤v := by
    calc
      _ ≤ ∑ _b : R,3/(L:ℝ) := by
        apply Finset.sum_le_sum
        intro b _
        have h : ((A b).card:ℝ)≤3*(L:ℝ) := by exact_mod_cast cell_sites_card hc a b.val
        calc
          _ ≤ (3*(L:ℝ))/(L:ℝ)^2 := div_le_div_of_nonneg_right h (sq_nonneg _)
          _ = _ := by field_simp
      _ = (3*(Fintype.card R:ℝ))/(L:ℝ) := by
        simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
        ring
      _ ≤ 3*(U.card:ℝ)/(L:ℝ) := by gcongr
      _ ≤ v := base
  let X (y : BinaryLine) := ∑ b : R,quadraticCell L (A b) y
  have inc : {y | 2*v<meshEnergy a k q 1 U c y}⊆{y | v<X y} := by
    intro y hy
    have E : meshEnergy a k q 1 U c y=
        ∑ b : R,(blockSum (A b) y/(L:ℝ))^2 := by
      unfold meshEnergy
      exact (Finset.sum_attach _ _).symm
    have Q : X y=meshEnergy a k q 1 U c y-∑ b : R,(((A b).card:ℝ)/(L:ℝ)^2) := by
      rw [E,←Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun b _=>quadratic_cell_center L (A b) y)
    change 2*v<meshEnergy a k q 1 U c y at hy
    change v<X y
    linarith only [hy,Q,means]
  have I : Integrable (fun y=>X y^4) μ := by
    simpa only [Bool.false_eq_true,ite_false,X] using cut_moment_integrable μ A L 4 false
  have H := native_common_mesh_quadratic_fourth μ fair L0 A (fun b=>cell_sites_card hc a b.val)
    (native_mesh_cells_disjoint hc a U)
  have J : (∫ y,X y^4 ∂μ)≤3*(U.card:ℝ)^2*12^4 := H.trans (by gcongr)
  exact (measureReal_mono (μ:=μ) inc (measure_ne_top μ _)).trans
    (mesh_markov μ (by decide) I vp J)

private theorem row_quartic_tail (μ : Measure BinaryLine) [IsProbabilityMeasure μ]
    (fair : FairK μ 8) {a : ℤ} {k q : ℕ} {U : Finset ℕ} {c : MeshColor}
    (hc : c∈meshColors k q) {v : ℝ} (vp : 0<v)
    (base : 27*(U.card:ℝ)/(labelWidth k:ℝ)^2≤v) :
    μ.real {y | 2*v<meshEnergy a k q 2 U c y}≤
      ((U.card:ℝ)*108^2)/v^2 := by
  let R := colorLabels U c.2
  let A (b : R) := cellSites a k q c b.val
  let L := labelWidth k
  have L0 : 0<L := pow_pos (by decide : 0<(2:ℕ)) _
  have Lr : (0:ℝ)<L := by exact_mod_cast L0
  have cU : Fintype.card R≤U.card := by
    rw [Fintype.card_coe]
    exact Finset.card_filter_le _ _
  have cr : (Fintype.card R:ℝ)≤(U.card:ℝ) := by exact_mod_cast cU
  have means : ∑ b : R,((3*((A b).card:ℝ)^2-2*((A b).card:ℝ))/(L:ℝ)^4)≤v := by
    calc
      _ ≤ ∑ _b : R,27/(L:ℝ)^2 := by
        apply Finset.sum_le_sum
        intro b _
        have h : ((A b).card:ℝ)≤3*(L:ℝ) := by exact_mod_cast cell_sites_card hc a b.val
        have nn : (0:ℝ)≤(A b).card := by positivity
        have sq := pow_le_pow_left₀ nn h 2
        calc
          _ ≤ (27*(L:ℝ)^2)/(L:ℝ)^4 := div_le_div_of_nonneg_right
            (by nlinarith only [sq,nn]) (by positivity)
          _ = _ := by field_simp
      _ = (27*(Fintype.card R:ℝ))/(L:ℝ)^2 := by
        simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
        ring
      _ ≤ 27*(U.card:ℝ)/(L:ℝ)^2 := by gcongr
      _ ≤ v := base
  let X (y : BinaryLine) := ∑ b : R,quarticCell L (A b) y
  have inc : {y | 2*v<meshEnergy a k q 2 U c y}⊆{y | v<X y} := by
    intro y hy
    have E : meshEnergy a k q 2 U c y=
        ∑ b : R,(blockSum (A b) y/(L:ℝ))^4 := by
      unfold meshEnergy
      exact (Finset.sum_attach _ _).symm
    have Q : X y=meshEnergy a k q 2 U c y-
        ∑ b : R,((3*((A b).card:ℝ)^2-2*((A b).card:ℝ))/(L:ℝ)^4) := by
      rw [E,←Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun b _=>quartic_cell_center L0 (A b) y)
    change 2*v<meshEnergy a k q 2 U c y at hy
    change v<X y
    linarith only [hy,Q,means]
  have I : Integrable (fun y=>X y^2) μ := by
    simpa only [ite_true,X] using cut_moment_integrable μ A L 2 true
  have H := native_common_mesh_quartic_second μ fair L0 A (fun b=>cell_sites_card hc a b.val)
    (native_mesh_cells_disjoint hc a U)
  have J : (∫ y,X y^2 ∂μ)≤(U.card:ℝ)*108^2 := H.trans (by gcongr)
  exact (measureReal_mono (μ:=μ) inc (measure_ne_top μ _)).trans
    (mesh_markov μ (by decide) I vp J)

private theorem finish_row (μ : Measure BinaryLine) [IsProbabilityMeasure μ]
    {a : ℤ} {N k q p : ℕ} {t s v A : ℝ} {U : Finset ℕ}
    (qt : 0<q) (lt : 0<Real.log t) (gap : 0<(labelWidth k:ℝ)/Real.log t-2*(q:ℝ))
    (fit : 2*v*(meshColors k q).card≤s*U.card*
      (((labelWidth k:ℝ)/Real.log t-2*(q:ℝ))/(labelWidth k:ℝ))^(2*p))
    (row : ∀ c∈meshColors k q,μ.real {y | 2*v<meshEnergy a k q p U c y}≤A) :
    μ.real (manyBad a N k t s U)≤(meshColors k q).card*A := by
  let E (c : MeshColor) := {y | 2*v<meshEnergy a k q p U c y}
  let T := meshColors k q
  have sub : manyBad a N k t s U⊆⋃ c∈T,E c := by
    intro y hy
    change s*(U.card:ℝ)<((U∩badLabels a N k t y).card:ℝ) at hy
    have pos : 0<(((labelWidth k:ℝ)/Real.log t-2*(q:ℝ))/(labelWidth k:ℝ))^(2*p) :=
      pow_pos (div_pos gap (by exact_mod_cast pow_pos (by decide : 0<(2:ℕ)) k)) _
    obtain ⟨c,hc,cb⟩ := native_bad_mass_forces_mesh_row U qt lt gap
      (fit.trans_lt (mul_lt_mul_of_pos_right hy pos))
    exact Set.mem_iUnion₂.mpr ⟨c,hc,cb⟩
  calc
    _ ≤ μ.real (⋃ c∈T,E c) := measureReal_mono (μ:=μ) sub (measure_ne_top μ _)
    _ ≤ ∑ c∈T,μ.real (E c) := measureReal_biUnion_finset_le T E
    _ ≤ ∑ _c∈T,A := Finset.sum_le_sum row
    _ = _ := by simp [T,Finset.sum_const,nsmul_eq_mul]

theorem exact_eight_site_quadratic_label_tail (μ : Measure BinaryLine) [IsProbabilityMeasure μ]
    (fair : FairK μ 8) {a : ℤ} {N k q : ℕ} {t s v : ℝ} (U : Finset ℕ)
    (qt : 0<q) (lt : 0<Real.log t) (gap : 0<(labelWidth k:ℝ)/Real.log t-2*(q:ℝ))
    (vp : 0<v) (base : 3*(U.card:ℝ)/(labelWidth k:ℝ)≤v)
    (fit : 2*v*(meshColors k q).card≤s*U.card*
      (((labelWidth k:ℝ)/Real.log t-2*(q:ℝ))/(labelWidth k:ℝ))^2) :
    μ.real (manyBad a N k t s U)≤(meshColors k q).card*(3*(U.card:ℝ)^2*12^4/v^4) :=
  finish_row μ (p:=1) qt lt gap (by simpa using fit) (fun _ hc=>row_quadratic_tail μ fair hc vp base)

theorem exact_eight_site_quartic_label_tail (μ : Measure BinaryLine) [IsProbabilityMeasure μ]
    (fair : FairK μ 8) {a : ℤ} {N k q : ℕ} {t s v : ℝ} (U : Finset ℕ)
    (qt : 0<q) (lt : 0<Real.log t) (gap : 0<(labelWidth k:ℝ)/Real.log t-2*(q:ℝ))
    (vp : 0<v) (base : 27*(U.card:ℝ)/(labelWidth k:ℝ)^2≤v)
    (fit : 2*v*(meshColors k q).card≤s*U.card*
      (((labelWidth k:ℝ)/Real.log t-2*(q:ℝ))/(labelWidth k:ℝ))^4) :
    μ.real (manyBad a N k t s U)≤(meshColors k q).card*((U.card:ℝ)*108^2/v^2) :=
  finish_row μ (p:=2) qt lt gap (by simpa using fit) (fun _ hc=>row_quartic_tail μ fair hc vp base)

end C186Tail
