module
public import C186AK.FiniteBernstein

@[expose] public section

/-! Original fixed-grid quartic detector with conditional success and
false-pass bounds in the true binary replacement experiment. The latent
blocks can be completely dependent before conditioning. -/
noncomputable section
namespace C186AK
open Finset C186AJ C186F
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
variable {D J : Type*} [Fintype D] [DecidableEq D] [Fintype J] [DecidableEq J]

def blockScore (ρ : ℝ) (y : D→Bool) := adjusted (Finset.univ : Finset D) ρ y
def origScore (y : D→Bool) := quartic (Finset.univ : Finset D) y
def blockCenter (ρ : ℝ) (x y : D→Bool) := blockScore ρ y-ρ^4*origScore x

theorem block_center_zero {ρ : ℝ} (h0 : 0≤ρ) (h1 : ρ≤1) (x : D→Bool) :
    mean ρ x (blockCenter ρ x)=0 := by
  unfold blockCenter blockScore origScore
  rw [mean_sub,adjusted_mean h0 h1,mean_const h0 h1,sub_self]

theorem block_center_second {ρ : ℝ} (h0 : 0≤ρ) (h1 : ρ≤1) (x : D→Bool)
    (hn : 0<Fintype.card D) (small : (1+ρ)^(Fintype.card D)≤2) :
    mean ρ x (fun y => blockCenter ρ x y^2)≤192/(Fintype.card D:ℝ)^4 := by
  let c := ρ^4*origScore x
  have z : mean ρ x (blockScore ρ)=c := adjusted_mean h0 h1 _ _
  have f (y : D→Bool) : blockCenter ρ x y^2=(blockScore ρ y)^2+((-2*c)*blockScore ρ y+c^2) := by
    unfold blockCenter c;ring
  simp_rw [f]
  rw [mean_add,mean_add,mean_scale,mean_const h0 h1,z]
  have R := adjusted_uniform_second h0 h1 x hn small
  change mean ρ x (fun y => blockScore ρ y^2)≤_ at R
  nlinarith only [R,sq_nonneg c]

theorem block_center_bounded {ρ : ℝ} (h0 : 0≤ρ) (h1 : ρ≤1) (x y : D→Bool)
    (hn : 0<Fintype.card D) : |blockCenter ρ x y|≤2 := by
  have b (y : D→Bool) : |blockScore ρ y|≤1 := score_bounded h0 h1 _ _ (by simpa using hn)
  have e : mean ρ x (blockScore ρ)=ρ^4*origScore x := adjusted_mean h0 h1 _ _
  have m : |mean ρ x (blockScore ρ)|≤1 := by
    apply abs_le.mpr
    constructor
    · have h := mean_mono h0 h1 x (fun y => (abs_le.mp (b y)).1)
      rwa [mean_const h0 h1] at h
    · have h := mean_mono h0 h1 x (fun y => (abs_le.mp (b y)).2)
      rwa [mean_const h0 h1] at h
  rw [e] at m
  unfold blockCenter
  rw [sub_eq_add_neg]
  exact (abs_add_le _ _).trans (by rw [abs_neg];linarith [b y])

def conditionalWindow (ρ : ℝ) (x : J→D→Bool) (f : (J→D→Bool)→ℝ) :=
  productMean (fun j => kernel ρ (x j)) f

open Classical in
def observedPass (ρ d : ℝ) (y : J→D→Bool) : ℝ :=
  if 2*(Fintype.card J:ℝ)*ρ^4*d≤∑ j,blockScore ρ (y j) then 1 else 0

def observedFail (ρ d : ℝ) (y : J→D→Bool) : ℝ := 1-observedPass ρ d y

def retainedError (n m : ℕ) (ρ d : ℝ) :=
  Real.exp (-(m:ℝ)*(ρ^4*d)^2/(4*(192/(n:ℝ)^4+ρ^4*d)))

theorem conditional_mono {ρ : ℝ} (h0 : 0≤ρ) (h1 : ρ≤1) (x : J→D→Bool) {f g : (J→D→Bool)→ℝ}
    (h : ∀ y,f y≤g y) : conditionalWindow ρ x f≤conditionalWindow ρ x g := by
  have hp (j : J) : law (kernel ρ (x j)) :=
    ⟨kernel_nonneg h0 h1 _,kernel_total h0 h1 _⟩
  exact Finset.sum_le_sum (fun y _ => mul_le_mul_of_nonneg_left (h y) (product_nonneg _ hp _))

theorem conditional_const {ρ : ℝ} (h0 : 0≤ρ) (h1 : ρ≤1) (x : J→D→Bool) (c : ℝ) :
    conditionalWindow ρ x (fun _ => c)=c := by
  have hp (j : J) : law (kernel ρ (x j)) :=
    ⟨kernel_nonneg h0 h1 _,kernel_total h0 h1 _⟩
  unfold conditionalWindow productMean
  rw [←Finset.sum_mul,product_norm _ hp,one_mul]

theorem conditional_tails {ρ d : ℝ} (h0 : 0<ρ) (h1 : ρ≤1) (hd : 0<d) (x : J→D→Bool)
    (hn : 0<Fintype.card D) (small : (1+ρ)^(Fintype.card D)≤2) :
    let A := ∑ j,origScore (x j)
    let N := (Fintype.card J:ℝ)
    let err := retainedError (Fintype.card D) (Fintype.card J) ρ d
    (A≤N*d → conditionalWindow ρ x (observedPass ρ d)≤err) ∧
    (3*N*d≤A → conditionalWindow ρ x (observedFail ρ d)≤err) := by
  classical
  intro A N err
  let p (j : J) := kernel ρ (x j)
  let Z (j : J) (y : D→Bool) := blockCenter ρ (x j) y
  let v := 192/(Fintype.card D:ℝ)^4
  have hp (j : J) : law (p j) := ⟨kernel_nonneg h0.le h1 _,kernel_total h0.le h1 _⟩
  have zh (j : J) : (∑ w,p j w*Z j w)=0 := block_center_zero h0.le h1 _
  have zv (j : J) : (∑ w,p j w*(Z j w)^2)≤v := block_center_second h0.le h1 _ hn small
  have zb (j : J) (y : D→Bool) : |Z j y|≤2 := block_center_bounded h0.le h1 _ _ hn
  have nn : 0≤N := by positivity
  have v0 : 0≤v := by positivity
  have d0 : 0<ρ^4*d := by positivity
  have eq (y : J→D→Bool) : (∑ j,Z j (y j))=(∑ j,blockScore ρ (y j))-ρ^4*A := by
    simp [Z,A,blockCenter,Finset.sum_sub_distrib,Finset.mul_sum]
  constructor
  · intro h
    refine (conditional_mono h0.le h1 x (g:=fun y => if N*(ρ^4*d)≤∑ j,Z j (y j) then 1 else 0) ?_).trans ?_
    · intro y
      unfold observedPass
      by_cases f : 2*N*ρ^4*d≤∑ j,blockScore ρ (y j)
      · have g : N*(ρ^4*d)≤∑ j,Z j (y j) := by
          rw [eq];nlinarith only [f,mul_le_mul_of_nonneg_left h (pow_nonneg h0.le 4)]
        have ff : 2*(Fintype.card J:ℝ)*ρ^4*d≤∑ j,blockScore ρ (y j) := f
        rw [ite_eq_left ff,ite_eq_left g]
      · have ff : ¬2*(Fintype.card J:ℝ)*ρ^4*d≤∑ j,blockScore ρ (y j) := f
        rw [ite_eq_right ff];split <;> norm_num
    · exact independent_upper_tail _ hp _ v0 d0 zh zv zb
  · intro h
    refine (conditional_mono h0.le h1 x (g:=fun y => if (∑ j,Z j (y j))≤-N*(ρ^4*d) then 1 else 0) ?_).trans ?_
    · intro y
      unfold observedFail observedPass
      by_cases f : 2*N*ρ^4*d≤∑ j,blockScore ρ (y j)
      · have ff : 2*(Fintype.card J:ℝ)*ρ^4*d≤∑ j,blockScore ρ (y j) := f
        rw [ite_eq_left ff,sub_self];split <;> norm_num
      · have g : (∑ j,Z j (y j))≤-N*(ρ^4*d) := by
          rw [eq];nlinarith only [lt_of_not_ge f,mul_le_mul_of_nonneg_left h (pow_nonneg h0.le 4)]
        have ff : ¬2*(Fintype.card J:ℝ)*ρ^4*d≤∑ j,blockScore ρ (y j) := f
        rw [ite_eq_left g,ite_eq_right ff,sub_zero]
    · exact independent_lower_tail _ hp _ v0 d0 zh zv zb

end C186AK
