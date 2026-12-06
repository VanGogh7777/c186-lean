module
public import C186Sum.Cutoffs
public import C186Tail.ClockGeometry

@[expose] public section

/-! Census and summed intensities for the genuine complete three-bin
tests at the finite-scale middle, with the same B as the checked
environmental tails. Bounds outside this range are not used here. -/
namespace C186Sum
open Classical Finset C186Pivot C186Intensity C186Factorial C186Tail C186F C186AO C186AL
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000

theorem mid_card_constant {lo hi : ℝ} (lo0 : 0<lo) :
    ∃ J : ℕ, ∀ (N : ℕ) {t : ℝ}, 0<t → (middleScales N lo hi t).card≤J := by
  obtain ⟨J,hJ⟩ := pow_unbounded_of_one_lt (hi/lo) (show (1:ℝ)<2 by norm_num)
  have top := (div_lt_iff₀ lo0).1 hJ
  refine ⟨J,?_⟩
  intro N t tp
  let S := middleScales N lo hi t
  by_cases ne : S.Nonempty
  · let m := S.min' ne
    have mS : m∈S := min'_mem _ _
    have lb : lo*t≤(labelWidth m:ℝ) := (mem_filter.mp mS).2.1
    have app {k : ℕ} (kS : k∈S) : m≤k := min'_le _ _ kS
    have span_lt {k : ℕ} (kS : k∈S) : k-m<J := by
      by_contra! zz
      have kj := app kS
      have kb : (labelWidth k:ℝ)≤hi*t := (mem_filter.mp kS).2.2
      have pow : (2:ℝ)^J≤(2:ℝ)^(k-m) := pow_le_pow_right₀ (by norm_num) zz
      have eq : (labelWidth k:ℝ)=(labelWidth m:ℝ)*(2:ℝ)^(k-m) := by
        simp only [labelWidth,Nat.cast_pow,Nat.cast_ofNat,←pow_add,Nat.add_sub_of_le kj]
      have low := mul_le_mul lb pow (by positivity : 0≤(2:ℝ)^J) (by positivity : 0≤(labelWidth m:ℝ))
      rw [←eq] at low
      have bad := mul_lt_mul_of_pos_right top tp
      nlinarith only [low,kb,bad]
    calc
      S.card ≤ (range J).card :=
        card_le_card_of_injOn (fun k=>k-m) (fun k h=>mem_range.mpr (span_lt h))
          (fun i ii j jj h=>by
            change i-m=j-m at h
            have a := app ii
            have b := app jj
            omega)
      _ = J := card_range _
  · rw [not_nonempty_iff_eq_empty] at ne
    simp [show middleScales N lo hi t=S by rfl,ne]

theorem B_nonnegative (a : ℤ) (N : ℕ) (lo hi t : ℝ) (y : C186AT.BinaryLine) :
    0≤nativeB a N lo hi t y := by
  unfold nativeB
  exact le_max' _ _ (by simp [excessCandidates])

private theorem B_controls_bad {a : ℤ} {N k : ℕ} {lo hi t : ℝ}
    (hk : k∈middleScales N lo hi t) (y : C186AT.BinaryLine) :
    ((badLabels a N k t y).card:ℝ)≤(starts N k).card*nativeB a N lo hi t y := by
  have f : badFraction a N k t y≤nativeB a N lo hi t y := by
    unfold nativeB
    apply le_max'
    exact mem_insert_of_mem (mem_image.mpr ⟨k,hk,rfl⟩)
  by_cases nz : (starts N k).Nonempty
  · change ((badLabels a N k t y).card:ℝ)/(starts N k).card≤_ at f
    have h := (div_le_iff₀ (by exact_mod_cast Finset.card_pos.mpr nz)).1 f
    rwa [mul_comm] at h
  · rw [not_nonempty_iff_eq_empty] at nz
    simp [badLabels,nz]

private theorem native_size {N k : ℕ} (N0 : 0<N) (hk : k∈scales N) :
    ((starts N k).card:ℝ)*(labelWidth k:ℝ)≤2*(N:ℝ) := by
  rw [starts_eq_range,card_range,←Nat.cast_mul]
  have b := (label_count_product N0 k).2
  have L : labelWidth k≤N := actual_width_le N0 hk
  exact_mod_cast (show labelCount N k*labelWidth k≤2*N by omega)

theorem scale_sum_exact {N : ℕ} (γ u v δ t : ℝ) (y : Fin (4*N)→Bool)
    (γ0 : 0≤γ) (γ1 : γ≤1) :
    nativeLabelSum N (fun _q h=>tag_fit_of_padding le_rfl h) γ u v δ t y =
      ∑ k∈scales N,∑ b∈starts N k,nativeLabelProb γ u v t y (originalWeights δ t) b k := by
  let f (x : Tag) := nativeLabelProb γ u v t y (originalWeights δ t) x.1 x.2
  calc
    _ = ∑ x∈(tagDomain N).attach,f x.val := by
      unfold nativeLabelSum
      exact sum_congr rfl (fun x _=>(completedLabelProb_eq γ0 γ1 u v t y _ _ _).symm)
    _ = ∑ x∈tagDomain N,f x := sum_attach _ f
    _ = _ := by
      unfold tagDomain starts
      rw [Finset.sum_filter,Finset.sum_product,Finset.sum_comm]
      simp_rw [Finset.sum_filter]
      rfl

private theorem middle_contrast_nonneg {u v β : ℝ} (u0 : 0<u) (uv : u<v) (β0 : 0≤β) :
    0≤contrast u v β := by
  unfold contrast
  have h := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (show -v≤u by linarith) β0)
  linarith

/-- One **fixed** width-ratio interval for all t. Every actual middle
scale is bounded in both ways by the native good/bad census. -/
theorem original_middle_summed {u v Γ δ lo hi M : ℝ} (u0 : 0<u) (uv : u<v)
    (Γ0 : 0≤Γ) (Γ1 : Γ≤1) (drift : u<(1-Γ)*(u+v)/2)
    (δp : 0<δ) (lo0 : 0<lo) (lo1 : lo≤1) (hilo : lo≤hi) (M0 : 0≤M) :
    let β := C186AJ.kappa 0 u v
    ∃ C>0, ∀ {N : ℕ} (_N0 : 0<N) {t γ : ℝ}, 1<t →
      0≤γ→γ≤Γ→Real.log (N:ℝ)=β*t→γ*t≤M*Real.log t→
      ∀ (a : ℤ) (y : C186AT.BinaryLine) (k : ℕ), k∈middleScales N lo hi t →
      let U := (N:ℝ)*Real.exp (-C186AJ.kappa γ u v*t)
      let H := ∑ b∈starts N k,nativeLabelProb γ u v t (C186AR.view a (4*N) y) (originalWeights δ t) b k
      H≤C*(1+U*nativeB a N lo hi t y) ∧ H≤C*U := by
  dsimp only
  let β := C186AJ.kappa 0 u v
  have βp : 0<β := (C186AJ.root_spec (γ:=0) le_rfl zero_le_one u0 (by linarith only [uv])).1
  have hip : 0<hi := lo0.trans_le hilo
  let c := weightConstant δ
  have cp : 0<c := weightConstant_pos δp
  have c1 : c≤1 := by
    unfold c weightConstant
    linarith only [Real.rpow_nonneg (show (0:ℝ)≤2 by norm_num) (-δ)]
  let w₀ := c*(min lo (1/hi))^δ
  have w₀p : 0<w₀ := mul_pos cp (Real.rpow_pos_of_pos (lt_min lo0 (by positivity)) _)
  have w₀1 : w₀≤1 := by
    have p := Real.rpow_le_one (show 0≤min lo (1/hi) by positivity)
      ((min_le_left _ _).trans lo1) δp.le
    exact (mul_le_of_le_one_right cp.le p).trans c1
  obtain ⟨K,Kp,root⟩ := native_two_root_label_intensity u0 uv Γ0 Γ1 drift w₀p w₀1
  let d := contrast u v β
  have d0 : 0≤d := middle_contrast_nonneg u0 uv βp.le
  let D := Real.exp (d*M*hi)
  have D1 : 1≤D := Real.one_le_exp (by positivity)
  let C := 2*K*D
  have Cp : 0<C := by unfold C D; positivity
  refine ⟨C,Cp,?_⟩
  intro N N0 t γ ht γ0 γΓ clock logRate a y k km
  let L := labelWidth k
  let U := (N:ℝ)*Real.exp (-C186AJ.kappa γ u v*t)
  let B := nativeB a N lo hi t y
  let S := starts N k
  let F := badLabels a N k t y
  let p (b : ℕ) := nativeLabelProb γ u v t (C186AR.view a (4*N) y) (originalWeights δ t) b k
  have Np : (0:ℝ)<N := by exact_mod_cast N0
  have lp : (0:ℝ)<L := by unfold L labelWidth; positivity
  have tp : 0<t := zero_lt_one.trans ht
  have lg : 0<Real.log t := Real.log_pos ht
  have ks : k∈scales N := (mem_filter.mp km).1
  obtain ⟨low,high⟩ := (mem_filter.mp km).2
  have floor : w₀≤originalWeights δ t k := by
    have e : w₀≤c*(min ((L:ℝ)/t) (t/L))^δ := by
      unfold w₀
      apply mul_le_mul_of_nonneg_left _ cp.le
      apply Real.rpow_le_rpow (by positivity) _ δp.le
      exact le_min ((min_le_left _ _).trans ((le_div_iff₀ tp).2 low))
        ((min_le_right _ _).trans ((div_le_div_iff₀ hip lp).2 (by nlinarith only [high])))
    simpa only [c,originalWeights,weightConstant,L,labelWidth,Nat.cast_pow,Nat.cast_ofNat] using e
  have E : Real.exp (-β*t)=1/(N:ℝ) := by
    have e : Real.exp (β*t)=(N:ℝ) := by
      change Real.log (N:ℝ)=β*t at clock
      rw [←clock,Real.exp_log Np]
    rw [show -β*t=-(β*t) by ring,Real.exp_neg,e,one_div]
  have expU : Real.exp (-C186AJ.kappa γ u v*t)=U/(N:ℝ) := by unfold U; field_simp
  have U0 : 0≤U := by unfold U; positivity
  have B0 : 0≤B := B_nonnegative _ _ _ _ _ _
  have size : (S.card:ℝ)*(L:ℝ)≤2*(N:ℝ) := native_size N0 ks
  have point {b : ℕ} (hs : b∈S) :
      p b ≤ K*(L:ℝ)*min (U/(N:ℝ))
        (Real.exp (-β*t+d*γ*discrepancy (localWord a b k y))) := by
    let fit := start_two_right hs ks
    have q := root (C186AR.view a (4*N) y) γ0 γΓ t (originalWeights δ t) b k fit floor
    rw [←local_word_is_actual_padded_label hs ks a y,expU] at q
    simpa only [p,L,labelWidth,Nat.cast_pow,Nat.cast_ofNat,d,β] using q
  have small (b : ℕ) (hs : b∈S) (h : b∉F) : p b≤K*(L:ℝ)*(D/(N:ℝ)) := by
    have disc : discrepancy (localWord a b k y)≤(L:ℝ)/Real.log t := by
      by_contra! aux
      exact h (mem_filter.mpr ⟨hs,aux⟩)
    have dDisc : d*γ*discrepancy (localWord a b k y)≤d*M*hi := by
      have x := mul_le_mul_of_nonneg_left disc (show 0≤d*γ by positivity)
      have z := mul_le_mul_of_nonneg_left high (show 0≤γ by exact γ0)
      have w := mul_le_mul_of_nonneg_left logRate hip.le
      have e : γ*(L:ℝ)≤(M*hi)*Real.log t := by
        linarith only [z,w,show γ*(hi*t)=hi*(γ*t) by ring,show hi*(M*Real.log t)=(M*hi)*Real.log t by ring]
      have f := (div_le_iff₀ lg).2 e
      have g := mul_le_mul_of_nonneg_left f d0
      calc
        _ ≤ d*γ*(L/Real.log t) := x
        _ = d*(γ*L/Real.log t) := by ring
        _ ≤ _ := by nlinarith only [g]
    have h := (point hs).trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity : 0≤K*(L:ℝ)))
    rw [Real.exp_add,E] at h
    apply h.trans
    have eb := Real.exp_le_exp.mpr dDisc
    have ee := mul_le_mul_of_nonneg_left eb (show 0≤1/(N:ℝ) by positivity)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simpa [D,div_eq_mul_inv,mul_comm] using ee
  have big (b : ℕ) (hs : b∈S) : p b≤K*(L:ℝ)*(U/(N:ℝ)) :=
    (point hs).trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity))
  have finbound {Z : ℝ} (Z0 : 0≤Z) : (S.card:ℝ)*(K*(L:ℝ)*(Z/(N:ℝ)))≤2*K*Z := by
    have a := mul_le_mul_of_nonneg_right size (show 0≤K*(Z/(N:ℝ)) by positivity)
    calc
      _ = (S.card:ℝ)*(L:ℝ)*(K*(Z/(N:ℝ))) := by ring
      _ ≤ _ := a
      _ = _ := by field_simp
  have badsz : (F.card:ℝ)≤(S.card:ℝ)*B := B_controls_bad km y
  change (∑ b∈S,p b)≤C*(1+U*B) ∧ (∑ b∈S,p b)≤C*U
  constructor
  · calc
      _ = (∑ b∈F,p b)+∑ b∈S.filter (fun b=>¬((L:ℝ)/Real.log t<discrepancy (localWord a b k y))),p b := by
        simpa only [F,badLabels,S,L] using (sum_filter_add_sum_filter_not S
          (fun b=>(L:ℝ)/Real.log t<discrepancy (localWord a b k y)) p).symm
      _ ≤ (F.card:ℝ)*(K*L*(U/N))+(S.card:ℝ)*(K*L*(D/N)) := by
        apply add_le_add
        · simpa only [sum_const,nsmul_eq_mul] using
            (sum_le_sum (s:=F) (fun b fb=>big b (mem_filter.mp fb).1))
        · let J := S.filter (fun b=>¬((L:ℝ)/Real.log t<discrepancy (localWord a b k y)))
          have h : (∑ b∈J,p b)≤∑ _b∈J,K*L*(D/N) := by
            apply sum_le_sum
            intro b hb
            obtain ⟨hs,nf⟩ := mem_filter.mp hb
            exact small b hs (fun hb' => nf (mem_filter.mp hb').2)
          rw [sum_const,nsmul_eq_mul] at h
          exact h.trans (mul_le_mul_of_nonneg_right
            (by exact_mod_cast card_filter_le (s:=S) (fun b=>¬((L:ℝ)/Real.log t<discrepancy (localWord a b k y))))
            (by positivity))
      _ ≤ (2*K*U)*B+2*K*D := by
        apply add_le_add _ (finbound (by unfold D; positivity))
        calc
          _ ≤ ((S.card:ℝ)*B)*(K*L*(U/N)) := mul_le_mul_of_nonneg_right badsz (by positivity)
          _ = ((S.card:ℝ)*(K*L*(U/N)))*B := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (finbound U0) B0
      _ ≤ _ := by
        have h := mul_nonneg (sub_nonneg.mpr D1) (show 0≤2*K*U*B by positivity)
        unfold C
        nlinarith only [h]
  · calc
      _ ≤ ∑ _b∈S,K*L*(U/N) := sum_le_sum (fun b hb=>big b hb)
      _ = (S.card:ℝ)*(K*L*(U/N)) := by simp [nsmul_eq_mul]
      _ ≤ 2*K*U := finbound U0
      _ ≤ C*U := by unfold C; nlinarith only [mul_nonneg (sub_nonneg.mpr D1) (show 0≤2*K*U by positivity)]

end
end C186Sum

