module
import Mathlib.Analysis.Calculus.Deriv.Pow
public import C186AP.Sharp
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section

/-! The uniform drift envelope is derived for the original compact
positive-drift range, including complete erasure; it is not assumed. -/
namespace C186AP
open Classical Finset C186B C186F C186L C186AJ C186AO
noncomputable section

theorem exp_tangent_gap (x : ℝ) : 0≤x*Real.exp x-Real.exp x+1 := by
  have q := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-x)) (Real.exp_pos x).le
  rw [←Real.exp_add,add_neg_cancel,Real.exp_zero] at q
  linarith only [q]

theorem exp_positive_gap {x : ℝ} (x0 : 0≤x) :
    x^2/2≤x*Real.exp x-Real.exp x+1 := by
  let f := fun x : ℝ=>x*Real.exp x-Real.exp x+1-x^2/2
  have derivF (x : ℝ) : HasDerivAt f (x*(Real.exp x-1)) x := by
    have d := (((hasDerivAt_id x).mul (Real.hasDerivAt_exp x)).sub (Real.hasDerivAt_exp x)).add_const 1
    have p := ((hasDerivAt_id x).pow 2).div_const 2
    convert d.sub p using 1
    · funext y
      change y*Real.exp y-Real.exp y+1-y^2/2=y*Real.exp y-Real.exp y+1-y^2/2
      rfl
    · simp only [id_eq,Nat.cast_ofNat]
      ring
  have diff : Differentiable ℝ f := fun x=>(derivF x).differentiableAt
  have mono : MonotoneOn f (Set.Ici 0) := monotoneOn_of_deriv_nonneg
    (convex_Ici 0) diff.continuous.continuousOn diff.differentiableOn (fun y hy=>by
      have ny : 0≤y := interior_subset hy
      rw [(derivF y).deriv]
      exact mul_nonneg ny (sub_nonneg.mpr (Real.one_le_exp_iff.mpr ny)))
  have q := mono (show (0:ℝ)∈Set.Ici 0 by change (0:ℝ)≤0; exact le_rfl) x0 x0
  dsimp [f] at q
  simp only [Real.exp_zero,zero_mul,zero_pow (by norm_num : 2≠0),zero_div,zero_sub,neg_add_cancel,sub_zero] at q
  linarith only [q]

theorem worst_monotone_retention {g h a b z : ℝ} (gH : g≤h)
    (a0 : 0<a) (ab : a<b) (z0 : 0≤z) : worst g a b z≤worst h a b z := by
  rw [worst_formula,worst_formula]
  have e := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (show -b≤a by linarith) z0)
  nlinarith only [mul_nonneg (sub_nonneg.mpr gH) (sub_nonneg.mpr e)]

theorem root_antitone {g h a b : ℝ} (g0 : 0≤g) (gh : g≤h) (h1 : h≤1)
    (a0 : 0<a) (ab : a<b) (drift : a<(1-h)*(a+b)/2) :
    kappa h a b≤kappa g a b := by
  have gd : a<(1-g)*(a+b)/2 := drift.trans_le (by
    nlinarith only [mul_le_mul_of_nonneg_right gh (show 0≤a+b by linarith)])
  have c := root_spec g0 (gh.trans h1) a0 gd
  by_contra! no
  have d := (root_spec (g0.trans gh) h1 a0 drift).2.2 _ c.1 no
  have e := worst_monotone_retention gh a0 ab c.1.le
  rw [c.2.1] at e
  exact (not_le_of_gt d) e

/-- The tilted positive drift is bounded below from the actual two-point
root equation. The low-site term supplies a uniform curvature floor. -/
theorem root_tilted_drift_floor {γ a b : ℝ} (γ0 : 0≤γ) (γ1 : γ≤1)
    (a0 : 0<a) (drift : a<(1-γ)*(a+b)/2) :
    let z := kappa γ a b
    a^2*z/4≤mean (tilt (weight γ false) (gain a b) z) (gain a b) := by
  let P := weight γ false
  let u := gain a b
  let z := kappa γ a b
  let Q := tilt P u z
  let F := fun x : ℝ=>x*Real.exp x-Real.exp x+1
  have lp := site_law γ0 γ1 false
  have lq := (pure_drifts γ0 γ1 a0 drift).1
  have zp : 0<z := (root_spec γ0 γ1 a0 drift).1
  have terms : (∑ i,P i*F (u i*z))=z*mean Q u := by
    have e (i : Bool) : P i*F (u i*z)=z*(Q i*u i)-Q i+P i := by dsimp [F,Q,tilt]; ring
    simp only [e,sum_add_distrib,sum_sub_distrib,←mul_sum,
      show (∑i,Q i)=1 from lq.2,show (∑i,P i)=1 from lp.2,sub_add_cancel,mean]
  have low : (1/2:ℝ)≤P false := by
    simp [P,weight,lowProb]
    linarith only [γ0]
  have floor : (1/2:ℝ)*((a*z)^2/2)≤∑ i,P i*F (u i*z) := by
    rw [Fintype.sum_bool]
    have p : (a*z)^2/2≤F (u false*z) := exp_positive_gap (mul_nonneg a0.le zp.le)
    have b := mul_le_mul low p (by positivity) (lp.1 false)
    have t := mul_nonneg (lp.1 true) (exp_tangent_gap (u true*z))
    linarith only [b,t]
  rw [terms] at floor
  change a^2*z/4≤mean Q u
  apply le_of_mul_le_mul_left _ zp
  nlinarith only [floor]

/-- Original §03B length-enhanced homogeneous lower, uniformly to zero
retention. The calibrated box has length 4·ceil(Ct)+1, i.e. Θ(t). -/
theorem sharp_completed_native {a b γmax : ℝ} (a0 : 0<a) (ab : a<b)
    (max0 : 0≤γmax) (max1 : γmax≤1)
    (drift : a<(1-γmax)*(a+b)/2) :
    ∃ c C T₀ : ℝ,0<c ∧ 0<C ∧ ∀γ,0≤γ→γ≤γmax→∀t≥T₀,
      let B := 4*⌈C*t⌉₊+1
      c*(B:ℝ)*Real.exp (-(kappa γ a b)*t)≤trialProb γ a b (t+1) B ∧
      2*Real.exp (-(t+1))^2≤Real.exp (-t)^2 := by
  let r₀ := kappa γmax a b
  let r₁ := kappa 0 a b
  let d₀ := (1-γmax)*(a+b)/2-a
  let δ := min d₀ (a^2*r₀/4)
  have rp : 0<r₀ := (root_spec max0 max1 a0 drift).1
  have rle : r₀≤r₁ := root_antitone le_rfl max0 max1 a0 ab drift
  have dp : 0<δ := lt_min (sub_pos.mpr drift) (by positivity)
  obtain ⟨c,C,T₀,c0,C0,out⟩ := guarded_sharp_envelope a0 ab rp rle dp
  refine ⟨c,C,T₀,c0,C0,?_⟩
  intro γ γ0 γm t tt
  have g1 := γm.trans max1
  have gdrift : a<(1-γ)*(a+b)/2 := drift.trans_le (by
    nlinarith only [mul_le_mul_of_nonneg_right γm (show 0≤a+b by linarith)])
  have gl : r₀≤kappa γ a b := root_antitone γ0 γm max1 a0 ab drift
  have gu : kappa γ a b≤r₁ := root_antitone le_rfl γ0 g1 a0 ab gdrift
  apply out γ γ0 g1 gdrift gl gu _ _ t tt
  · apply (min_le_left _ _).trans
    change (1-γmax)*(a+b)/2-a≤ -(∑ x,weight γ false x*gain a b x)
    rw [hidden_mean]
    nlinarith only [mul_le_mul_of_nonneg_right γm (show 0≤a+b by linarith)]
  · apply (min_le_right _ _).trans
    apply le_trans _ (root_tilted_drift_floor γ0 g1 a0 gdrift)
    have b := mul_le_mul_of_nonneg_left gl (sq_nonneg a)
    linarith only [b]

/-- The exact original §03B margin u=t+2+max(a,b). The fixed shift in
the common linear box size costs only a uniform multiplicative constant. -/
theorem original_guarded_sharp_completed {a b γmax : ℝ} (a0 : 0<a) (ab : a<b)
    (max0 : 0≤γmax) (max1 : γmax≤1) (drift : a<(1-γmax)*(a+b)/2) :
    ∃ c C T₀ : ℝ,0<c ∧ 0<C ∧ ∀γ,0≤γ→γ≤γmax→∀t≥T₀,
      let B := 4*⌈C*(t+1+b)⌉₊+1
      let u := t+2+max a b
      c*(B:ℝ)*Real.exp (-(kappa γ a b)*t)≤trialProb γ a b u B ∧
      2*Real.exp (-u)^2≤Real.exp (-t)^2 := by
  obtain ⟨c,C,T₀,c0,C0,window⟩ := sharp_completed_native a0 ab max0 max1 drift
  let r := kappa 0 a b
  let d := Real.exp (-(r*(1+b)))
  have b0 : 0<b := a0.trans ab
  have d0 : 0<d := Real.exp_pos _
  refine ⟨c*d,C,T₀,mul_pos c0 d0,C0,?_⟩
  intro γ γ0 γm t ht
  let z := kappa γ a b
  let τ := t+1+b
  let B := 4*⌈C*τ⌉₊+1
  have w := window γ γ0 γm τ (by dsimp [τ]; linarith only [ht,b0])
  have γd : a<(1-γ)*(a+b)/2 := drift.trans_le (by
    nlinarith only [mul_le_mul_of_nonneg_right γm (show 0≤a+b by linarith)])
  have zr : z≤r := root_antitone le_rfl γ0 (γm.trans max1) a0 ab γd
  have exp_bound : d*Real.exp (-z*t)≤Real.exp (-z*τ) := by
    dsimp [d,τ]
    rw [←Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_le_mul_of_nonneg_right zr (show 0≤1+b by linarith)]
  have energy : Real.exp (-τ)^2≤Real.exp (-t)^2 := by
    apply pow_le_pow_left₀ (Real.exp_pos _).le
    exact Real.exp_le_exp.mpr (by dsimp [τ]; linarith only [b0])
  have uEq : t+2+max a b=τ+1 := by rw [max_eq_right ab.le]; dsimp [τ]; ring
  dsimp only
  rw [uEq]
  refine ⟨?_,w.2.trans energy⟩
  calc
    _ = c*(B:ℝ)*(d*Real.exp (-z*t)) := by ring
    _ ≤ c*(B:ℝ)*Real.exp (-z*τ) := mul_le_mul_of_nonneg_left exp_bound (by positivity)
    _ ≤ _ := w.1

end
end C186AP
