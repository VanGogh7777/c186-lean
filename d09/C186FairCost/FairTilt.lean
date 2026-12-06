module
public import C186AO.TailBatches
public import C186AT.Code
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section

/-! Exact finite tilt of completed boxes under the original site
keep-or-fair-replace channel. No assertion of latent independence. -/
noncomputable section
namespace C186FairCost
open Classical Finset Set C186AT C186AK
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

def baseWord {B : ℕ} (y : Fin B→Bool) : ℝ :=
  kernel 0 (fun _=>false) y

def baseEvent {B : ℕ} (E : Set (Fin B→Bool)) : ℝ :=
  C186AL.event baseWord E

def gatedMass {B : ℕ} (E : Set (Fin B→Bool)) (y : Fin B→Bool) : ℝ :=
  (if y∈E then baseWord y else 0)/baseEvent E

def probWord {B : ℕ} (γ : ℝ) (z : Fin B→Bool) (E : Set (Fin B→Bool)) : ℝ :=
  C186AL.event (kernel γ z) E

def spinScore {B : ℕ} (E : Set (Fin B→Bool)) (i : Fin B) : ℝ :=
  ∑ y,gatedMass E y*sign (y i)

def boxSignal {B : ℕ} (E : Set (Fin B→Bool)) (z : Fin B→Bool) : ℝ :=
  ∑ i,sign (z i)*spinScore E i

private theorem gated_nonneg {B : ℕ} {E : Set (Fin B→Bool)} (p : 0<baseEvent E)
    (y : Fin B→Bool) : 0≤gatedMass E y := by
  unfold gatedMass baseWord
  exact div_nonneg (by split_ifs; exacts [kernel_nonneg (by norm_num) (by norm_num) _ _,le_rfl]) p.le

private theorem gated_total {B : ℕ} {E : Set (Fin B→Bool)} (p : 0<baseEvent E) :
    ∑ y,gatedMass E y=1 := by
  unfold gatedMass
  rw [←Finset.sum_div]
  have h : ∑ y,(if y∈E then baseWord y else 0)=baseEvent E := by
    unfold baseEvent C186AL.event C186AL.ex
    apply Finset.sum_congr rfl
    intro y _
    by_cases h : y∈E <;> simp [h]
  rw [h,div_self p.ne']

theorem spinScore_abs {B : ℕ} {E : Set (Fin B→Bool)} (p : 0<baseEvent E) (i : Fin B) :
    |spinScore E i|≤1 := by
  unfold spinScore
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  simp_rw [abs_mul,abs_of_nonneg (gated_nonneg p _)]
  have ss (y : Fin B→Bool) : |sign (y i)|=1 := by cases y i <;> norm_num [sign]
  simp_rw [ss,mul_one,gated_total p]
  exact le_rfl

private theorem site_ratio (γ : ℝ) (x y : Bool) :
    C186AJ.weight γ x y=C186AJ.weight 0 false y*(1+γ*sign x*sign y) := by
  cases x <;> cases y <;> norm_num [keep_replace,sign] <;> ring

private theorem kernel_ratio {B : ℕ} (γ : ℝ) (z y : Fin B→Bool) :
    kernel γ z y=baseWord y*(∏ i : Fin B,(1+γ*sign (z i)*sign (y i))) := by
  unfold baseWord kernel
  rw [←Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _=>site_ratio _ _ _

private theorem site_log_lower {γ : ℝ} (g0 : 0≤γ) (g1 : γ≤1/2) (x y : Bool) :
    γ*sign x*sign y-2*γ^2≤Real.log (1+γ*sign x*sign y) := by
  let z := γ*sign x*sign y
  have az : |z|=γ := by
    cases x <;> cases y <;> simp [z,sign,abs_of_nonneg g0]
  have a : |-z|<1 := by rw [abs_neg,az]; linarith only [g1]
  have h := Real.abs_log_sub_add_sum_range_le a 1
  simp only [Finset.sum_range_one,zero_add,pow_one,Nat.cast_zero,div_one,sub_neg_eq_add,abs_neg,az,
    one_add_one_eq_two] at h
  have h1 : γ^2/(1-γ)≤2*γ^2 := by
    apply (div_le_iff₀ (by linarith only [g1])).mpr
    nlinarith only [mul_le_mul_of_nonneg_right g1 (sq_nonneg γ)]
  have t : -((-z)+Real.log (1+z))≤2*γ^2 := (neg_le_abs _).trans (h.trans h1)
  change z-2*γ^2≤Real.log (1+z)
  linarith only [t]

private theorem exp_tilt {B : ℕ} {γ : ℝ} (g0 : 0≤γ) (g1 : γ≤1/2) (z y : Fin B→Bool) :
    Real.exp (γ*(∑ i : Fin B,sign (z i)*sign (y i))-2*(B:ℝ)*γ^2)≤
      ∏ i : Fin B,(1+γ*sign (z i)*sign (y i)) := by
  have pos (i : Fin B) : 0<1+γ*sign (z i)*sign (y i) := by
    cases z i <;> cases y i <;> simp [sign] <;> linarith
  have pp : 0<∏ i : Fin B,(1+γ*sign (z i)*sign (y i)) := Finset.prod_pos fun i _=>pos i
  apply (Real.le_log_iff_exp_le pp).mp
  rw [Real.log_prod (fun i _=> (pos i).ne')]
  have sum := Finset.sum_le_sum (s:=Finset.univ) (fun i _=>site_log_lower g0 g1 (z i) (y i))
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at sum
  convert sum using 1
  rw [Finset.mul_sum]
  simp_rw [mul_assoc]
  ring

/-- Finite event comparison under the true native physical channel. The
tilt only uses the conditional fair-event mean sign, not a worst-case
uniform relative bound for an exponentially rare event. -/
theorem word_tilt {B : ℕ} {E : Set (Fin B→Bool)} (p : 0<baseEvent E)
    {γ : ℝ} (g0 : 0≤γ) (g1 : γ≤1/2) (z : Fin B→Bool) :
    baseEvent E * Real.exp (γ*boxSignal E z - 2*(B:ℝ)*γ^2) ≤ probWord γ z E := by
  let q := gatedMass E
  let X := fun y : Fin B→Bool=>γ*(∑ i : Fin B,sign (z i)*sign (y i))-2*(B:ℝ)*γ^2
  have sum := gated_total p
  have eq : (∑ y,q y*X y)=γ*boxSignal E z-2*(B:ℝ)*γ^2 := by
    unfold X q boxSignal spinScore
    simp_rw [mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul,sum,one_mul,mul_sum]
    congr 1
    calc
      (∑ y,∑ i,gatedMass E y*(γ*(sign (z i)*sign (y i))))=
          ∑ i,∑ y,γ*(sign (z i)*(gatedMass E y*sign (y i))) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl (fun i _=>Finset.sum_congr rfl (fun y _=>by ring))
      _=_ := by rfl
  have jensen := convexOn_exp.map_sum_le (t:=Finset.univ) (w:=q) (p:=X)
    (fun y _=>gated_nonneg p y) sum (fun _ _=>Set.mem_univ _)
  simp only [smul_eq_mul,eq] at jensen
  have paid : (baseEvent E)*(∑ y,q y*(∏ i : Fin B,(1+γ*sign (z i)*sign (y i))))=probWord γ z E := by
    unfold probWord C186AL.event C186AL.ex q gatedMass
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    rw [kernel_ratio]
    by_cases h : y∈E
    · simp only [ite_eq_left h,mul_one]; field_simp
    · simp [h]
  calc
    _≤baseEvent E*(∑ y,q y*Real.exp (X y)) := mul_le_mul_of_nonneg_left jensen p.le
    _≤baseEvent E*(∑ y,q y*(∏ i : Fin B,(1+γ*sign (z i)*sign (y i)))) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _=>mul_le_mul_of_nonneg_left
        (exp_tilt g0 g1 z y) (gated_nonneg p y)) p.le
    _=_ := paid

def groupSignal {B m : ℕ} (E : Set (Fin B→Bool)) (z : Fin m→Fin B→Bool) : ℝ :=
  (∑ j,boxSignal E (z j))/(m:ℝ)

theorem group_tilt {B m : ℕ} (m0 : 0<m) {E : Set (Fin B→Bool)} (p : 0<baseEvent E)
    {γ : ℝ} (g0 : 0≤γ) (g1 : γ≤1/2) (z : Fin m→Fin B→Bool) :
    (m:ℝ)*baseEvent E*Real.exp (γ*groupSignal E z-2*(B:ℝ)*γ^2)≤
      ∑ j,probWord γ (z j) E := by
  have mp : (0:ℝ)<m := by exact_mod_cast m0
  let f := fun j : Fin m=>γ*boxSignal E (z j)-2*(B:ℝ)*γ^2
  have w : (∑ _ : Fin m,(m:ℝ)⁻¹)=1 := by simp [mp.ne']
  have je := convexOn_exp.map_sum_le (t:=Finset.univ) (w:=fun _ : Fin m=>(m:ℝ)⁻¹)
    (p:=f) (fun _ _=>inv_nonneg.mpr mp.le) w (fun _ _=>Set.mem_univ _)
  simp only [smul_eq_mul] at je
  rw [←Finset.mul_sum,←Finset.mul_sum] at je
  have arg : (m:ℝ)⁻¹*(∑ j,f j)=γ*groupSignal E z-2*(B:ℝ)*γ^2 := by
    unfold f groupSignal
    rw [Finset.sum_sub_distrib,←Finset.mul_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    field_simp [mp.ne']
  rw [arg] at je
  calc
    _≤(m:ℝ)*baseEvent E*((m:ℝ)⁻¹*(∑ j,Real.exp (f j))) :=
      mul_le_mul_of_nonneg_left je (mul_nonneg mp.le p.le)
    _=∑ j,baseEvent E*Real.exp (f j) := by
      rw [←mul_assoc,show ((m:ℝ)*baseEvent E)*(m:ℝ)⁻¹=baseEvent E by field_simp,Finset.mul_sum]
    _≤_ := Finset.sum_le_sum fun j _=>word_tilt p g0 g1 (z j)

end C186FairCost
