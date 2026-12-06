/- SPDX-License-Identifier: Apache-2.0 -/
module
public import C186L.ExpectedLower

@[expose] public section


noncomputable section
namespace C186L
open C186F C186B U8V Finset Filter
open scoped Topology
variable {A : Type*} [Fintype A]
theorem mass_mono (P : A→ℝ) (hP : law P) (n : ℕ) (f g : List A→Prop)
    [DecidablePred f] [DecidablePred g] (h : ∀xs,f xs→g xs) : mass P n f≤mass P n g := by
  apply iid_mono _ hP.1; intro xs _; by_cases hf : f xs
  · simp [hf,h xs hf]
  · simp [hf]; split <;> norm_num

theorem variance_nonneg (P u : A→ℝ) (hP : law P) : 0≤variance P u :=
  sum_nonneg fun x _ => mul_nonneg (hP.1 x) (sq_nonneg _)

/-- Fixed-width ceil rounding: enough mean on each side, a linear cost bound,
and at most one half Chebyshev loss for every sufficiently large log energy. -/
theorem choose_length {α V η : ℝ} (hα : 0<α) (hV : 0≤V) (hη : 0<η) :
    ∃ C T₀ : ℝ, 0<C ∧ ∀T≥T₀, 1≤T ∧ ∃ n : ℕ, 0<n ∧
      (1+2*η)*T≤n*α ∧ n*α≤(1+2*η)*T+α ∧ (n:ℝ)≤C*T ∧
      (n:ℝ)*V/(η*T)^2≤1/2 := by
  let C := (1+2*η)/α+1
  have hC : 0<C := by dsimp [C]; positivity
  refine ⟨C,max 1 (2*C*V/η^2),hC,?_⟩
  intro T hh
  have hT := (le_max_left 1 _).trans hh
  have hv := (div_le_iff₀ (sq_pos_of_pos hη)).mp (show 2*C*V/η^2≤T from (le_max_right _ _).trans hh)
  let y := (1+2*η)*T/α
  have hy : 0<y := by dsimp [y]; positivity
  let n := ⌈y⌉₊
  have hn : y≤(n:ℝ) := Nat.le_ceil _
  have hu : (n:ℝ)≤y+1 := (Nat.ceil_lt_add_one hy.le).le
  have yn : 0<n := by exact_mod_cast (hy.trans_le hn)
  have ey : y*α=(1+2*η)*T := div_mul_cancel₀ _ hα.ne'
  have Ec : y+T=C*T := by dsimp [y,C]; ring
  have nc : (n:ℝ)≤C*T := by linarith only [hu,hT,Ec]
  refine ⟨hT,n,yn,?_,?_,nc,?_⟩
  · nlinarith only [ey,mul_le_mul_of_nonneg_right hn hα.le]
  · nlinarith only [ey,mul_le_mul_of_nonneg_right hu hα.le]
  · apply (div_le_iff₀ (sq_pos_of_pos (by positivity : 0<η*T))).mpr
    nlinarith only [mul_le_mul_of_nonneg_right nc hV,mul_le_mul_of_nonneg_right hv (by positivity : 0≤T)]

/-- Exact integer packing in deterministic cell boxes (not a renewal LLN):
for all sufficiently long N, a common group length pays only O(1/width) per cell. -/
theorem packing (w N : ℕ) (hw : 0<w) (h : 52*w≤N) :
    ∃K : ℕ, 13+13*(K*w)≤N ∧ N≤52*(K*w) := by
  let d := 26*w
  have hd : 0<d := by dsimp [d]; omega
  let K := N/d
  have a : K*d≤N := Nat.div_mul_le_self _ _
  have b : N<K*d+d := Nat.lt_div_mul_add hd
  have e : K*d=26*(K*w) := by dsimp [d]; ring
  rw [e] at a b
  change N<26*(K*w)+26*w at b
  refine ⟨K,?_,?_⟩ <;> omega

theorem endpoints_at_energy {η T : ℝ} (h : 1≤η*T) :
    2*Real.exp (-((1+η)*T))^2 ≤ Real.exp (-T)^2 := by
  have eu := Real.add_one_le_exp (η*T)
  have ee : Real.exp (-((1+η)*T))*Real.exp (η*T)=Real.exp (-T) := by rw [←Real.exp_add]; congr 1; ring
  have pos := Real.exp_pos (-((1+η)*T))
  nlinarith only [mul_le_mul_of_nonneg_left (show 2≤Real.exp (η*T) by linarith) pos.le,ee,
    sq_nonneg (Real.exp (-T)-2*Real.exp (-((1+η)*T))),pos,Real.exp_pos (-T),
    mul_self_le_mul_self (by positivity : 0≤2*Real.exp (-((1+η)*T))) (show 2*Real.exp (-((1+η)*T))≤Real.exp (-T) by
      nlinarith only [ee,mul_le_mul_of_nonneg_left (show 2≤Real.exp (η*T) by linarith) pos.le]),
    sq_nonneg (Real.exp (-((1+η)*T)))]

/-- Two-stage lower tail for the expected finite-volume observable of the
actual stationary sample. For each sufficiently low energy, *all* sufficiently
large boxes work; there is no assumption of IDOS convergence. -/
theorem expected_lower_tail {Q : Cube 12→ℝ} {δ r a b η : ℝ}
    (hd : 0<δ) (hQ : primaryLaw δ Q) (ha : 0<a) (hab : a<b)
    (h0 : 0≤r) (h1 : r≤1) (hη : 0<η) :
    ∃ c T₀ : ℝ, 0<c ∧ ∀T≥T₀, ∃N₀ : ℕ, ∀N≥N₀,
      c/T * Real.exp (-((1+3*η)*T)*cycleRoot Q r a b) ≤
        expCount Q r a b N (Real.exp (-T))/N := by
  let P := cycleP Q r
  let u := cycleU a b
  let z := cycleRoot Q r a b
  let D := tilt P u z
  let α := mean D u
  let β := -(mean P u)
  have lp := cycle_law hQ.1.1 h0 h1
  obtain ⟨ld,da,db⟩ := root_drifts hd hQ ha hab h0 h1
  have hα : 0<α := da
  have hβ : 0<β := neg_pos.mpr db
  have hz : 0<z := (cycleRoot_is hd hQ ha hab h0 h1).1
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
  have H := lower_at_size (a:=a) (b:=b) hQ.1.1 h0 h1 (n:=n) (m:=m) hn fit (Real.exp_pos (-T)).le (endpoints_at_energy ηt)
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

end C186L
