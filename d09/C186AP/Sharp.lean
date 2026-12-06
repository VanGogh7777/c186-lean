module
public import C186AP.GuardedRate

@[expose] public section

/-! Uniform quantitative constants in terms of a positive drift envelope
and a compact root interval. No loss in the exponent or the box-length factor. -/
namespace C186AP
open Classical Finset C186B C186F C186L C186AJ C186AO
noncomputable section

theorem gain_range {a b : ℝ} (a0 : 0<a) (ab : a<b) (x : Bool) :
    -b≤gain a b x ∧ gain a b x≤a := by
  cases x <;> simp [gain] <;> linarith

theorem variance_box {P : Bool→ℝ} (lp : law P) {a b : ℝ} (a0 : 0<a) (ab : a<b) :
    variance P (gain a b)≤(a+b)^2 := by
  let u := gain a b
  have lo : -b≤mean P u := by
    unfold mean
    calc
      _ = ∑x,P x*(-b) := by rw [←sum_mul,lp.2,one_mul]
      _ ≤ _ := sum_le_sum fun x _=>mul_le_mul_of_nonneg_left (gain_range a0 ab x).1 (lp.1 x)
  have hi : mean P u≤a := by
    unfold mean
    calc
      _ ≤ ∑x,P x*a := sum_le_sum fun x _=>mul_le_mul_of_nonneg_left (gain_range a0 ab x).2 (lp.1 x)
      _ = _ := by rw [←sum_mul,lp.2,one_mul]
  change mean P (fun x=>(u x-mean P u)^2)≤(a+b)^2
  unfold mean
  calc
    _ ≤ ∑x,P x*(a+b)^2 := by
      apply sum_le_sum
      intro x _
      apply mul_le_mul_of_nonneg_left _ (lp.1 x)
      have t := gain_range a0 ab x
      change -b≤u x ∧ u x≤a at t
      change (u x-mean P u)^2≤(a+b)^2
      exact sq_le_sq' (by linarith only [hi,t.1]) (by linarith only [lo,t.2])
    _ = _ := by rw [←sum_mul,lp.2,one_mul]

theorem multi_increase {q p : ℝ} (qp : q≤p) (p1 : p≤1) (k : ℕ) :
    multi q k≤multi p k := by
  unfold multi
  exact sub_le_sub_left (pow_le_pow_left₀ (sub_nonneg.mpr p1) (sub_le_sub_left qp 1) k) 1

theorem multi_ratio {q : ℝ} (q0 : 0≤q) (q1 : q≤1) (k : ℕ) :
    ((k:ℝ)*q)/(1+(k:ℝ)*q)≤multi q k := by
  let x := (k:ℝ)*q
  have x0 : 0≤x := by dsimp [x];positivity
  have p := pow_le_pow_left₀ (sub_nonneg.mpr q1)
    (show 1-q≤Real.exp (-q) by linarith only [Real.add_one_le_exp (-q)]) k
  rw [←Real.exp_nat_mul] at p
  have p' : (1-q)^k≤Real.exp (-x) := by
    rw [show (k:ℝ)*(-q)= -x from by dsimp [x];ring] at p
    exact p
  have e : Real.exp (-x)*(1+x)≤1 := by
    have y := mul_le_mul_of_nonneg_left (Real.add_one_le_exp x) (Real.exp_pos (-x)).le
    rw [←Real.exp_add,neg_add_cancel,Real.exp_zero] at y
    simpa only [add_comm x 1] using y
  calc
    x/(1+x) ≤ 1-Real.exp (-x) := by
      apply (div_le_iff₀ (by linarith : 0<1+x)).mpr
      linarith only [e]
    _ ≤ multi q k := sub_le_sub_left p' _

/-- Sharp length-enhanced guarded lower bound, uniform in any actual pure
host/fair law with the given compact drift/root envelope. -/
theorem guarded_sharp_envelope {a b r₀ r₁ δ : ℝ} (a0 : 0<a) (ab : a<b)
    (r0 : 0<r₀) (r01 : r₀≤r₁) (d0 : 0<δ) :
    ∃ c C T₀ : ℝ,0<c ∧ 0<C ∧ ∀ γ,0≤γ→γ≤1→
      a<(1-γ)*(a+b)/2 →
      r₀≤kappa γ a b → kappa γ a b≤r₁ →
      δ≤-(mean (weight γ false) (gain a b)) →
      δ≤mean (tilt (weight γ false) (gain a b) (kappa γ a b)) (gain a b) →
      ∀ t≥T₀,
        let B := 4*⌈C*t⌉₊+1
        c*(B:ℝ)*Real.exp (-(kappa γ a b)*t)≤trialProb γ a b (t+1) B ∧
        2*Real.exp (-(t+1))^2≤Real.exp (-t)^2 := by
  let H := 3/r₀
  let D := (H+b)/δ
  let C := (3+a+H)/δ
  let V := (a+b)^2
  let A := Real.exp (-(r₁*(1+a)))/8
  let W := (C+1)/(D*r₀)
  let c := A/(20*D*(1+W))
  have H0 : 0<H := div_pos (by norm_num) r0
  have b0 : 0<b := a0.trans ab
  have D0 : 0<D := div_pos (add_pos H0 b0) d0
  have C0 : 0<C := div_pos (by linarith only [a0,H0]) d0
  have A0 : 0<A := by dsimp [A]; positivity
  have W0 : 0≤W := by dsimp [W]; positivity
  have c0 : 0<c := by dsimp [c]; positivity
  refine ⟨c,C,max 1 (max (2*(C+1)*V) (2*D/C)),c0,C0,?_⟩
  intro γ γ0 γ1 drift lo hi db da t it
  let P := weight γ false
  let u := gain a b
  let z := kappa γ a b
  let Q := tilt P u z
  let L := ⌈C*t⌉₊
  let K := ⌊(L:ℝ)/D⌋₊
  let B := 4*L+1
  let s := t+1
  let q := A*Real.exp (-z*t)
  have lp := site_law γ0 γ1 false
  obtain ⟨lq,_,_⟩ := pure_drifts γ0 γ1 a0 drift
  have z0 : 0<z := r0.trans_le lo
  have t1 : 1≤t := (le_max_left ..).trans it
  have tp : 0<t := by linarith only [t1]
  have sp : 0<s := by dsimp [s]; linarith
  have α : δ≤mean Q u := da
  have β : δ≤-mean P u := db
  have βp : 0< -mean P u := d0.trans_le β
  have cl : C*t≤(L:ℝ) := Nat.le_ceil _
  have cle : (L:ℝ)≤(C+1)*t := by
    have e := Nat.ceil_lt_add_one (mul_nonneg C0.le tp.le)
    dsimp [L]; linarith only [t1,e]
  have L0 : 0<L := by exact_mod_cast (mul_pos C0 tp).trans_le cl
  have βlen : (3+a+H)*t≤(L:ℝ)*δ := by
    have x := mul_le_mul_of_nonneg_right cl d0.le
    have e : C*δ=3+a+H := div_mul_cancel₀ _ d0.ne'
    calc
      _ = (C*t)*δ := by rw [←e]; ring
      _ ≤ _ := x
  have variance_bound (p : Bool→ℝ) (lawp : law p) : (L:ℝ)*variance p u/t^2≤1/2 := by
    have e : 2*(C+1)*V≤t := (le_max_left ..).trans ((le_max_right ..).trans it)
    have r := mul_le_mul_of_nonneg_left (variance_box lawp a0 ab) (Nat.cast_nonneg L)
    have s := mul_le_mul_of_nonneg_right cle (sq_nonneg (a+b))
    have cs := mul_le_mul_of_nonneg_right e tp.le
    dsimp only [V] at cs
    apply (div_le_iff₀ (sq_pos_of_pos tp)).mpr
    dsimp only [u,V] at *
    nlinarith only [r,s,cs]
  have fall : 1/2≤mass Q L (fun w=>s≤total u w) := by
    have e := slab_chebyshev Q u lq L tp
    have d := mass_mono Q lq L (fun w=>|total u w-(L:ℝ)*mean Q u|≤t)
      (fun w=>s≤total u w) (fun w hw=>by
        have x := (abs_le.mp hw).1
        have y := mul_le_mul_of_nonneg_left α (Nat.cast_nonneg L)
        dsimp [s]
        nlinarith only [x,y,βlen,t1,mul_nonneg a0.le tp.le,mul_nonneg H0.le tp.le])
    exact (by linarith only [variance_bound Q lq] : (1/2:ℝ)≤_).trans (e.trans d)
  have recovery : 1/2≤pRight P u L (s+a+H) := by
    have e := slab_chebyshev P u lp L tp
    have d := mass_mono P lp L (fun w=>|total u w-(L:ℝ)*mean P u|≤t)
      (fun w=>total u w≤ -(s+a+H)) (fun w hw=>by
        have x := (abs_le.mp hw).2
        have y := mul_le_mul_of_nonneg_left β (Nat.cast_nonneg L)
        dsimp [s]
        nlinarith only [x,y,βlen,t1,mul_nonneg a0.le (show 0≤t-1 by linarith),
          mul_nonneg H0.le (show 0≤t-1 by linarith)])
    exact (by linarith only [variance_bound P lp] : (1/2:ℝ)≤_).trans (e.trans d)
  have highBarrier : Real.exp (-(z*H))≤1/4 := by
    have a : 3≤z*H := by
      rw [show 3=r₀*H from by dsimp [H];field_simp]
      exact mul_le_mul_of_nonneg_right lo H0.le
    apply (Real.exp_le_exp.mpr (show -(z*H)≤ -3 by linarith only [a])).trans
    rw [Real.exp_neg,←one_div]
    apply (div_le_iff₀ (Real.exp_pos (3:ℝ))).mpr
    linarith only [Real.add_one_le_exp (3:ℝ)]
  have one : Real.exp (-((s+a)*z))/8≤mass P (4*L)
      (fun w=>cycleMark u s H (L+L) (stopped (bottom u H) w)) := by
    have d := sharp_stopped_fall (U:=a) lp lq z0.le sp.le a0.le (fun x=>(gain_range a0 ab x).2)
      L fall highBarrier
    have r := completed_cycle_law lp sp H0 a0.le (fun x=>(gain_range a0 ab x).2)
      (n:=L) (m:=L) (B:=4*L) (by omega)
    have nn : 0≤Real.exp (-((s+a)*z))/4 := by positivity
    have m := mul_le_mul d recovery (by norm_num) (nn.trans d)
    exact (by linarith only [m] : Real.exp (-((s+a)*z))/8≤_).trans r
  let p := mass P (4*L) (fun w=>cycleMark u s H (L+L) (stopped (bottom u H) w))
  have qp : q≤p := by
    apply le_trans _ one
    have h := mul_le_mul_of_nonneg_right hi (by linarith only [a0] : 0≤1+a)
    dsimp only [q,A,s]
    rw [div_mul_eq_mul_div,←Real.exp_add]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    apply Real.exp_le_exp.mpr
    nlinarith only [h]
  have ku : (K:ℝ)≤(L:ℝ)/D := Nat.floor_le (by positivity)
  have kl : (L:ℝ)/D<(K:ℝ)+1 := Nat.lt_floor_add_one _
  have kd : (K:ℝ)*D≤(L:ℝ) := (le_div_iff₀ D0).mp ku
  have kbig : (L:ℝ)/(2*D)≤(K:ℝ) := by
    have e : 2*D/C≤t := (le_max_right ..).trans ((le_max_right ..).trans it)
    have r := (div_le_iff₀ C0).mp e
    rw [mul_comm t C] at r
    have x : 2*D≤(L:ℝ) := r.trans cl
    apply (div_le_iff₀ (mul_pos (by norm_num) D0)).mpr
    have y := (div_lt_iff₀ D0).mp kl
    nlinarith only [x,y]
  have nd : iid P (4*L) (fun w=>((stopped (bottom u H) w).length:ℝ))≤D :=
    (bounded_cycle_length lp H0.le b0.le (fun x=>(gain_range a0 ab x).1) (neg_pos.mp βp) _).trans
      (div_le_div_of_nonneg_left (by positivity) d0 β)
  have nat := native_guarded_amplification (γ:=γ) (a:=a) (b:=b) (s:=s) (H:=H) (D:=D) γ0 γ1 H0.le D0.le
    (n:=4*L) (R:=L+L) (T:=L+L) (K:=K) (by omega) (by omega) nd
    (by push_cast; nlinarith only [kd])
  have q0 : 0≤q := mul_nonneg A0.le (Real.exp_pos _).le
  have q1 : q≤1 := qp.trans (mass_unit lp _ _).2
  have A1 : A≤1 := by
    dsimp [A]
    have x := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (r0.le.trans r01) (show 0≤1+a by linarith)))
    linarith only [x]
  have kq : (K:ℝ)*q≤W := by
    have ke : (K:ℝ)≤(C+1)*t/D := ku.trans (div_le_div_of_nonneg_right cle D0.le)
    have et : t*Real.exp (-z*t)≤1/r₀ := by
      have e := Real.add_one_le_exp (r₀*t)
      have ee : Real.exp (r₀*t)*Real.exp (-(r₀*t))=1 := by
        rw [←Real.exp_add,add_neg_cancel,Real.exp_zero]
      have d := mul_le_mul_of_nonneg_right e (Real.exp_pos (-(r₀*t))).le
      rw [ee] at d
      have h : r₀≤z := lo
      have rr := mul_le_mul_of_nonneg_right h tp.le
      have comp := Real.exp_le_exp.mpr (show -z*t≤ -(r₀*t) by linarith only [rr])
      have x := mul_le_mul_of_nonneg_left comp tp.le
      apply (le_div_iff₀ r0).mpr
      nlinarith only [d,Real.exp_pos (-(r₀*t)),mul_le_mul_of_nonneg_right x r0.le]
    calc
      _ ≤ ((C+1)*t/D)*Real.exp (-z*t) := by
        apply mul_le_mul ke _ q0 (by positivity)
        dsimp [q]
        exact mul_le_mul_of_nonneg_right A1 (Real.exp_pos _).le |>.trans_eq (one_mul _)
      _ = ((C+1)/D)*(t*Real.exp (-z*t)) := by ring
      _ ≤ ((C+1)/D)*(1/r₀) := mul_le_mul_of_nonneg_left et (by positivity)
      _ = W := by dsimp [W]; ring
  have count : (B:ℝ)≤10*D*(K:ℝ) := by
    have h := (div_le_iff₀ (by positivity : 0<2*D)).mp kbig
    have l : (1:ℝ)≤(L:ℝ) := by exact_mod_cast L0
    dsimp [B]; push_cast; nlinarith only [h,l]
  change c*(B:ℝ)*Real.exp (-z*t)≤trialProb γ a b s B ∧ _
  refine ⟨?_,threshold_margin t⟩
  calc
    _ ≤ c*(10*D*(K:ℝ))*Real.exp (-z*t) := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left count c0.le) (Real.exp_pos _).le
    _ = (1/2:ℝ)*((K:ℝ)*q/(1+W)) := by
      dsimp only [c,q]
      field_simp [D0.ne',show (1:ℝ)+W≠0 by linarith only [W0]]
      ring
    _ ≤ (1/2:ℝ)*((K:ℝ)*q/(1+(K:ℝ)*q)) := by
      gcongr
    _ ≤ (1/2:ℝ)*multi p K := mul_le_mul_of_nonneg_left
      ((multi_ratio q0 q1 K).trans (multi_increase qp (mass_unit lp _ _).2 K)) (by norm_num)
    _ ≤ _ := nat

end
end C186AP
