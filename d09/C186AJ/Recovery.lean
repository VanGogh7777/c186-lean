module
public import C186AJ.Pure

@[expose] public section

noncomputable section
namespace C186AJ
open C186F C186B C186L Filter
theorem pure_lower {γ a b η : ℝ} (h0 : 0≤γ) (h1 : γ≤1) (ha : 0<a)
    (drift : a<(1-γ)*(a+b)/2) (hη : 0<η) :
    ∃ c T₀ : ℝ, 0<c ∧ ∀T≥T₀, ∃N₀ : ℕ, ∀N≥N₀,
      c/T * Real.exp (-((1+3*η)*T)*kappa γ a b) ≤
        pureCount γ a b N (Real.exp (-T))/N := by
  let P := weight γ false
  let u := gain a b
  let z := kappa γ a b
  let D := tilt P u z
  let α := mean D u
  let β := -(mean P u)
  have lp := site_law h0 h1 false
  obtain ⟨ld,da,db⟩ := pure_drifts h0 h1 ha drift
  have hα : 0<α := da
  have hβ : 0<β := neg_pos.mpr db
  have hz : 0<z := (root_spec h0 h1 ha drift).1
  obtain ⟨C,L₀,hC,hL⟩ := choose_length hα (variance_nonneg D u ld) hη
  obtain ⟨B,R₀,hB,hR⟩ := choose_length hβ (variance_nonneg P u lp) hη
  let A := Real.exp (-α*z)/4
  let Cw := C+B+1
  let c := A/(52*Cw)
  have posCw : 0<Cw := by dsimp [Cw]; linarith
  have posA : 0<A := by dsimp [A]; positivity
  have posc : 0<c := div_pos posA (mul_pos (by norm_num) posCw)
  refine ⟨c,max (max L₀ R₀) (1/η),posc,?_⟩
  intro T hT
  obtain ⟨t1,n,hn,nlo,nhi,nlin,nvar⟩ := hL T ((le_max_left ..).trans ((le_max_left ..).trans hT))
  obtain ⟨_,m,_,mlo,_,mlin,mvar⟩ := hR T ((le_max_right ..).trans ((le_max_left ..).trans hT))
  have ht : 0<T := by linarith
  have ηt : 1≤η*T := by have e := (div_le_iff₀ hη).mp ((le_max_right ..).trans hT); linarith
  let s := (1+η)*T
  let w := n+m+1
  have hw : 0<w := by dsimp [w]; omega
  let g := Real.exp (-((1+3*η)*T)*z)
  have left1 := untilt_slab P u hz.le lp ld n (mul_pos hη ht)
  have left2 := mass_mono P lp n (fun xs => |total u xs-n*α|≤η*T) (fun xs => s≤total u xs) (fun xs h => by
    have e := (abs_le.mp h).1; dsimp [s]; linarith only [nlo,e])
  have expo : Real.exp (-α*z)*g ≤ Real.exp (-(n*α+η*T)*z) := by
    dsimp [g]; rw [←Real.exp_add]; apply Real.exp_le_exp.mpr; nlinarith only [mul_le_mul_of_nonneg_right nhi hz.le]
  have pl : Real.exp (-α*z)*g*(1/2)≤pLeft P u n s := by
    apply le_trans _ (left1.trans left2)
    apply mul_le_mul expo (by linarith only [nvar]) (by norm_num) (Real.exp_pos _).le
  have right1 := slab_chebyshev P u lp m (mul_pos hη ht)
  have right2 := mass_mono P lp m (fun xs => |total u xs-m*mean P u|≤η*T) (fun xs => total u xs≤ -s) (fun xs h => by
    have e := (abs_le.mp h).2; dsimp [s]; dsimp [β] at mlo; linarith only [mlo,e])
  have pr : 1/2≤pRight P u m s := (show 1/2≤1-(m:ℝ)*variance P u/(η*T)^2 by linarith only [mvar]).trans (right1.trans right2)
  have rate : A*g≤pLeft P u n s*pRight P u m s := by
    have hh := mul_le_mul pl pr (by norm_num) (le_trans (by dsimp [g]; positivity) pl)
    dsimp [A]; nlinarith only [hh]
  have wc : (w:ℝ)≤Cw*T := by dsimp [w,Cw]; push_cast; nlinarith only [nlin,mlin,t1]
  refine ⟨52*w,?_⟩
  intro N hN
  obtain ⟨K,fit,scale⟩ := packing w N hw hN
  have Npos : 0<(N:ℝ) := by exact_mod_cast (by omega : 0<N)
  have H := pure_packing (a:=a) (b:=b) h0 h1 (n:=n) (m:=m) hn fit (Real.exp_pos (-T)).le (endpoints_at_energy ηt)
  have scale' : (N:ℝ)≤52*((K:ℝ)*(w:ℝ)) := by exact_mod_cast scale
  have sk : (N:ℝ)≤52*(K*(Cw*T)) := scale'.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left wc (Nat.cast_nonneg K)) (by norm_num))
  have cN : c*N≤(K:ℝ)*A*T := by
    dsimp [c]; rw [div_mul_eq_mul_div,div_le_iff₀ (mul_pos (by norm_num : (0:ℝ)<52) posCw)]
    nlinarith only [mul_le_mul_of_nonneg_left sk posA.le]
  change c/T*g≤_/N
  apply (le_div_iff₀ Npos).mpr
  calc c/T*g*N = (c*N)*g/T := by ring
       _ ≤ ((K:ℝ)*A*T)*g/T  := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right cN (Real.exp_pos _).le) ht.le
       _ = (K:ℝ)*(A*g) := by field_simp
       _ ≤ _ := (mul_le_mul_of_nonneg_left rate (Nat.cast_nonneg K)).trans H

end C186AJ
