/- SPDX-License-Identifier: Apache-2.0 -/
module
public import C186AI.CoefficientJets

@[expose] public section
noncomputable section
namespace C186AI
open Real
def enc (x l h : ℝ) := l≤x ∧ x≤h
namespace enc
variable {x l h y a b : ℝ}
theorem point (x : ℝ) : enc x x x := ⟨le_rfl,le_rfl⟩
theorem add (p : enc x l h) (q : enc y a b) : enc (x+y) (l+a) (h+b) :=
  ⟨add_le_add p.1 q.1,add_le_add p.2 q.2⟩
theorem sub (p : enc x l h) (q : enc y a b) : enc (x-y) (l-b) (h-a) :=
  ⟨sub_le_sub p.1 q.2,sub_le_sub p.2 q.1⟩
theorem mul (p : enc x l h) (q : enc y a b) (hp : 0≤l) (hq : 0≤a) : enc (x*y) (l*a) (h*b) :=
  ⟨mul_le_mul p.1 q.1 hq (hp.trans p.1),mul_le_mul p.2 q.2 (hq.trans q.1) (hp.trans (p.1.trans p.2))⟩
theorem hyp (p : enc x l h) (hp : 0≤l) {sl sh cl ch : ℝ}
    (s₁ : sl ≤ sinh l) (s₂ : sinh h≤sh) (c₁ : cl≤cosh l) (c₂ : cosh h≤ch) :
    enc (sinh x) sl sh ∧ enc (cosh x) cl ch := by
  have X := hp.trans p.1
  have H := X.trans p.2
  refine ⟨⟨s₁.trans (sinh_le_sinh.mpr p.1),(sinh_le_sinh.mpr p.2).trans s₂⟩,⟨?_,?_⟩⟩
  · apply c₁.trans; rw [cosh_le_cosh,abs_of_nonneg hp,abs_of_nonneg X]; exact p.1
  · apply le_trans _ c₂; rw [cosh_le_cosh,abs_of_nonneg X,abs_of_nonneg H]; exact p.2
end enc
def lo : ℝ := 5468/1000
def hi : ℝ := 5469/1000
theorem alpha_box : enc alpha (141421356237/100000000000) (141421356238/100000000000) := by
  constructor <;> nlinarith only [alpha_sq,alpha_pos]
def Lprime (t : ℝ) := (t+1)*sinh t+(t+4)*cosh t-4*cosh (alpha*t)+alpha*(t/2-1)*sinh (alpha*t)
theorem L_has_deriv (t : ℝ) : HasDerivAt L (Lprime t) t := by
  have d := hasDerivAt_id t
  have x := d.const_mul alpha
  have A := ((d.add_const 3).mul d.sinh)
  have B := d.mul d.cosh
  have C := (((d.div_const 2).sub_const 1).mul x.cosh)
  have D := x.sinh.const_mul (9*alpha/4)
  have dd := ((((A.const_add 1).add B).add C).sub D)
  change HasDerivAt L _ t at dd
  convert dd using 1
  change Lprime t=1*sinh t+(t+3)*(cosh t*1)+(1*cosh t+t*(sinh t*1))+
    (1/2*cosh (alpha*t)+(t/2-1)*(sinh (alpha*t)*(alpha*1)))-
    (9*alpha/4)*(cosh (alpha*t)*(alpha*1))
  unfold Lprime
  linear_combination (9/4)*cosh (alpha*t)*alpha_sq
end C186AI
