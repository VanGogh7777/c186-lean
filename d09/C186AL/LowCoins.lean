module
public import C186AL.DyadicPacket
public import C186AK.FiniteBernstein

@[expose] public section


/-! On all-on flags the section 06 emission really draws a fresh fair
orientation and a fresh uniform linear coefficient. A zero pair is an
observable-word-independent certificate of a pure prefix. -/
noncomputable section
namespace C186AL
open Classical Finset C186F
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option backward.isDefEq.respectTransparency false

variable {F J D : Type*} [Field F] [Fintype F] [Fintype J] [DecidableEq J]

def onEmission (T : F→Bool) (x : D→F) (c : F×Bool) (i : D) : Bool :=
  Bool.xor c.2 (T (c.1*x i))
def pristine (c : F×Bool) : Prop := c.1=0 ∧ c.2=false
def pureScore (c : F×Bool) : ℝ := if pristine c then 1 else 0
def pureRate (F : Type*) [Fintype F] : ℝ := 1/(2*(Fintype.card F:ℝ))

theorem pristine_emits_zero (T : F→Bool) (T0 : T 0=false) (x : D→F)
    (c : F×Bool) (ok : pristine c) : onEmission T x c=fun _=>false := by
  funext i
  simp [onEmission,ok.1,ok.2,T0]

theorem pureRate_pos : 0<pureRate F := by
  unfold pureRate
  exact div_pos one_pos (mul_pos (by norm_num) (by exact_mod_cast Fintype.card_pos))

theorem pureRate_le_one : pureRate F≤1 := by
  have h : (1:ℝ)≤Fintype.card F := by
    exact_mod_cast (show 1≤Fintype.card F from Fintype.card_pos)
  have h' : 0<2*(Fintype.card F:ℝ) := by linarith
  unfold pureRate
  apply (div_le_iff₀ h').mpr
  linarith

theorem pristine_mass : ex (uniform (F×Bool)) pureScore=pureRate F := by
  change ex (uniform (F×Bool)) (fun z=>pureScore (z.1,z.2))=_
  rw [uniform_product (fun (a : F) (b : Bool)=>pureScore (a,b))]
  have inner (a : F) : ex (uniform Bool) (fun b=>pureScore (a,b))=if a=0 then 1/2 else 0 := by
    by_cases h:a=0
    · subst a;norm_num [ex,uniform,pureScore,pristine,Fintype.sum_bool]
    · simp [ex,pureScore,pristine,h]
  simp_rw [inner]
  simp [ex,uniform,pureRate,mul_ite]

theorem center_pure_zero :
    ex (uniform (F×Bool)) (fun c=>pureScore c-pureRate F)=0 := by
  have e (c : F×Bool) : pureScore c-pureRate F=pureScore c+(-pureRate F) := by ring
  simp only [e,ex_add,ex_const (uniform_law (U:=F×Bool)),pristine_mass,add_neg_cancel]

theorem center_pure_variance :
    ex (uniform (F×Bool)) (fun c=>(pureScore c-pureRate F)^2)≤pureRate F := by
  have e (c : F×Bool) : (pureScore c-pureRate F)^2=
      (1-2*pureRate F)*pureScore c+(pureRate F)^2 := by
    by_cases h:pristine c <;> simp [pureScore,h] <;> ring
  simp only [e,ex_add,ex_mul,ex_const (uniform_law (U:=F×Bool)),pristine_mass]
  nlinarith only [sq_nonneg (pureRate F)]

theorem center_pure_bound (c : F×Bool) : |pureScore c-pureRate F|≤2 := by
  have p0 := pureRate_pos (F:=F)
  have p1 := pureRate_le_one (F:=F)
  apply abs_le.mpr
  by_cases h : pristine c <;> simp only [pureScore,h,ite_true,ite_false] <;> constructor <;> linarith

theorem pure_count_failure :
    let p := pureRate F
    let M := (Fintype.card J:ℝ)
    event (independent (fun _ : J=>uniform (F×Bool)))
      {x | (∑ j,pureScore (x j))≤M*p/2}≤Real.exp (-M*p/24) := by
  intro p M
  let q (j : J) := uniform (F×Bool)
  have pr : 0<p := pureRate_pos
  have A := C186AK.independent_lower_tail q (fun _=>uniform_law)
    (fun _ c=>pureScore c-p) pr.le (show 0<p/2 by positivity)
    (fun _=>center_pure_zero) (fun _=>center_pure_variance) (fun _=>center_pure_bound)
  have same (x : J→F×Bool) : (∑ j : J,(pureScore (x j)-p))≤ -M*(p/2) ↔
      (∑ j,pureScore (x j))≤ M*p/2 := by
    simp only [sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ,←show M=(Fintype.card J:ℝ) from rfl]
    constructor <;> intro h <;> linarith only [h]
  change C186AK.productMean q (fun x=>if (∑ j : J,(pureScore (x j)-p))≤ -M*(p/2) then 1 else 0)
    ≤ Real.exp (-M*(p/2)^2/(4*(p+p/2))) at A
  simp_rw [same] at A
  have r : -M*(p/2)^2/(4*(p+p/2))= -M*p/24 := by
    have n : p≠0 := pr.ne'
    field_simp [n]
    <;> ring
  rw [r] at A
  exact A

end C186AL
