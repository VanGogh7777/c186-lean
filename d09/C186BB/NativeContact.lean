module
public import C186BB.Retention

@[expose] public section


/-! Full native S_J-prefixes are longer than an O(J) guarded tile.
Apply the actual B256 bound with a scale-dependent log factor, and
verify its vanishing on the literal logarithmic dyadic width. -/
namespace C186BB
open Set Filter MeasureTheory C186AR C186AS C186AT C186AU C186AW C186AX C186AY C186AZ C186BA
open scoped Classical ENNReal BigOperators Topology C186AR C186AS
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 650000

theorem literal_sparse_width_log_upper {j : ℕ} (j2 : 2≤j) :
    (sparseWidth j:ℝ)≤2*(j:ℝ)*Real.log ((j:ℝ)+1) := by
  let t := (j:ℝ)+1
  let v := (j:ℝ)*Real.log t
  have j2r : (2:ℝ)≤j := by exact_mod_cast j2
  have tp : 0<t := by dsimp [t];positivity
  have l1 : 1≤Real.log t := by
    have h : Real.exp 1≤t := Real.exp_one_lt_d9.le.trans (by dsimp [t];linarith)
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) h
  have v1 : 1≤v := by
    have h := le_mul_of_one_le_right (show 0≤(j:ℝ) by positivity) l1
    dsimp [v]
    linarith
  have vp : 0<v := zero_lt_one.trans_le v1
  have lb : 0≤Real.logb 2 v := Real.logb_nonneg (by norm_num) v1
  have h : (sparseWidth j:ℝ)≤2*v := by
    change (((2:ℕ)^⌈Real.logb 2 v⌉₊:ℕ):ℝ)≤_
    rw [Nat.cast_pow,Nat.cast_ofNat,←Real.rpow_natCast]
    calc
      _≤(2:ℝ)^(Real.logb 2 v+1) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.ceil_lt_add_one lb).le
      _=_ := by
        rw [Real.rpow_add (by norm_num),Real.rpow_logb (by norm_num) (by norm_num) vp,
          Real.rpow_one,mul_comm]
  exact h.trans_eq (by dsimp [v,t];ring)

private def laterActive (depth : ℕ→ℕ) (J K : ℕ) (j : ℕ) : Finset ℕ :=
  if J≤j then sparseLaterDepths depth J K j else ∅

private theorem later_active_eq (depth : ℕ→ℕ) (J K M : ℕ) (a : ℤ) :
    nativeTileLate (laterActive depth J K) J M a=afterTarget depth J K M a := by
  have e (i : ℕ) : laterActive depth J K (J+i)=sparseLaterDepths depth J K (J+i) := by
    exact ite_eq_left (Nat.le_add_right _ _)
  unfold afterTarget nativeTileLate
  simp only [e]

theorem native_packet_budget_eq (b₀ : ℝ) (J K : ℕ) :
    packetBudget b₀ K J=sparseBudget b₀ J K := by
  unfold packetBudget sparseBudget squareBudget
  rw [mul_one_div]
  field_simp

def completePrefixCost (b₀ bstar : ℝ) (J : ℕ) : ℝ :=
  (1+2*Real.log ((J:ℝ)+1))*(bstar+4*b₀)/(J:ℝ)

/-- This applies the actual original B256 dense and sparse laws, with
active future depths and original width and erasure cap. The width
of a full original prefix costs a logarithm, not a fixed O(J) factor. -/
theorem original_full_prefix_contact (C : (j R : ℕ)→Config R) (q : ℕ→ℕ)
    (hq : ∀ j,0<q j) (hS : ∀ j R,(C j R).width=2^q j)
    (depth : ℕ→ℕ) {b₀ bstar ξ : ℝ} (b0p : 0≤b₀) (bs : bstar∈Icc (0:ℝ) 1) (hξ : 0≤ξ)
    (Q : (j : ℕ)→Measure (Grain (denseWidth j))) [∀ j,IsProbabilityMeasure (Q j)]
    {J K : ℕ} (J2 : 2≤J) (target : (C J K).width=partialWidth J)
    (widths : ∀ j R,J≤j → R∈sparseLaterDepths depth J K j → (C j R).width=partialWidth j)
    (cap : ∀ j R,J≤j → R∈sparseLaterDepths depth J K j → ((C j R).delta:ℝ)≤
      packetBudget b₀ R j*(1+(partialWidth j:ℝ))^(-(C j R).eta)) (a : ℤ) :
    ((stackLaw (denseSchedule bs hξ Q)).prod
      (sparseGridLaw (originalSparseFamily C q hq hS (fun j=>nativeBinaryRead (q j) (hq j)))))
      (afterTarget depth J K (C J K).width a) ≤
      ENNReal.ofReal (completePrefixCost b₀ bstar J) := by
  let depths := laterActive depth J K
  let c := 2*Real.log ((J:ℝ)+1)
  have c0 : 0≤c := by
    have l : 0≤Real.log ((J:ℝ)+1) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) J])
    dsimp [c]
    positivity
  have Sfit : ((C J K).width:ℝ)≤c*(J:ℝ) := by
    rw [target]
    change (sparseWidth J:ℝ)≤_
    exact (literal_sparse_width_log_upper J2).trans_eq (by dsimp [c];ring)
  have hd (j R : ℕ) (hr : R∈depths j) : J≤j ∧ R∈sparseLaterDepths depth J K j := by
    by_cases h : J≤j
    · exact ⟨h,by simpa [depths,laterActive,h] using hr⟩
    · simp [depths,laterActive,h] at hr
  have w (j R : ℕ) (hr : R∈depths j) : (C j R).width=sparseWidth j :=
    widths j R (hd j R hr).1 (hd j R hr).2
  have p (j R : ℕ) (hr : R∈depths j) : ((C j R).delta:ℝ)≤
      sparseBudget b₀ j R*(1+(sparseWidth j:ℝ))^(-(C j R).eta) := by
    have h := cap j R (hd j R hr).1 (hd j R hr).2
    rw [native_packet_budget_eq] at h
    exact h
  have B := native_mixed_late_tile_budget C q hq hS (fun j=>nativeBinaryRead (q j) (hq j))
    depths b0p bs hξ c0 Q J2 Sfit w p a
  rw [later_active_eq] at B
  exact B

theorem complete_prefix_cost_tendsto (b₀ bstar : ℝ) :
    Tendsto (fun J : ℕ=>ENNReal.ofReal (completePrefixCost b₀ bstar J)) atTop (𝓝 0) := by
  have add1 : Tendsto (fun J : ℕ=>(J:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have logpart : Tendsto (fun J : ℕ=>Real.log ((J:ℝ)+1)/((J:ℝ)+1)) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp add1
  have inv : Tendsto (fun J : ℕ=>1/(J:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have ratio : Tendsto (fun J : ℕ=>((J:ℝ)+1)/(J:ℝ)) atTop (𝓝 1) := by
    have h := tendsto_const_nhds.add inv (a:= (1:ℝ))
    rw [add_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop (1:ℕ)] with J hJ
    have j : (J:ℝ)≠0 := by exact_mod_cast (show J≠0 by omega)
    field_simp
  have B : Tendsto (fun J : ℕ=>
      (1/(J:ℝ)+2*(Real.log ((J:ℝ)+1)/((J:ℝ)+1))*(((J:ℝ)+1)/(J:ℝ)))*(bstar+4*b₀))
      atTop (𝓝 0) := by
    simpa only [mul_zero,add_zero,zero_mul] using
      (inv.add ((logpart.const_mul 2).mul ratio)).mul_const (bstar+4*b₀)
  have H : Tendsto (completePrefixCost b₀ bstar) atTop (𝓝 0) := by
    refine B.congr' ?_
    filter_upwards [eventually_ge_atTop (1:ℕ)] with J hJ
    have j : (J:ℝ)≠0 := by exact_mod_cast (show J≠0 by omega)
    have k : (J:ℝ)+1≠0 := by positivity
    unfold completePrefixCost
    field_simp
    
  simpa only [ENNReal.ofReal_zero,Function.comp_def] using (ENNReal.continuous_ofReal.tendsto (0:ℝ)).comp H

/-- For any fixed finite family of windows the actual conditional
retention factor tends to one. No uniform assertion for a growing
number of windows is made. -/
theorem complete_prefix_retention_tendsto {I : Type*} [Fintype I] (b₀ bstar : ℝ) :
    Tendsto (fun J : ℕ=>1-∑ _i : I,2*ENNReal.ofReal (completePrefixCost b₀ bstar J)) atTop (𝓝 1) := by
  have P : Tendsto (fun J : ℕ=>2*ENNReal.ofReal (completePrefixCost b₀ bstar J)) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      ENNReal.Tendsto.const_mul (a:=2) (complete_prefix_cost_tendsto b₀ bstar) (Or.inr (by norm_num))
  have L : Tendsto (fun J : ℕ=>∑ _i : I,2*ENNReal.ofReal (completePrefixCost b₀ bstar J)) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using
      (tendsto_finsetSum (f:=fun (_i : I) (J : ℕ)=>2*ENNReal.ofReal (completePrefixCost b₀ bstar J))
        (a:=fun _=>0) Finset.univ fun _ _=>P)
  simpa only [tsub_zero,Function.comp_def] using
    ((ENNReal.continuous_sub_left (a:=1) (by simp)).tendsto 0).comp L

private theorem self_sparse_update (L : ℕ→ℕ→MarkLayer) (J K : ℕ) :
    updateSparse L J K (L J K)=L := by
  funext j r
  unfold updateSparse
  split
  · rename_i eq
    cases Prod.mk.inj eq with
    | intro a b => subst j;subst r;rfl
  · rfl

/-- The actual mixed schedule retains a relative fraction of the B336
rare measured ready event, with no subtraction of a typical-scale
error from its absolute mass. The real target coordinate equals its
scheduled law, so the final stationary material is not modified. -/
theorem original_grouped_selected_retention {I : Type*} [Fintype I]
    (C : (j R : ℕ)→Config R) (q : ℕ→ℕ)
    (hq : ∀ j,0<q j) (hS : ∀ j R,(C j R).width=2^q j)
    (depth : ℕ→ℕ) {b₀ bstar ξ : ℝ}
    (b0p : 0≤b₀) (bs : bstar∈Icc (0:ℝ) 1) (hξ : 0≤ξ)
    (Q : (j : ℕ)→Measure (Grain (denseWidth j))) [∀ j,IsProbabilityMeasure (Q j)]
    {J K : ℕ} (J2 : 2≤J) (K0 : 0<K) (Kd : K≤depth J) (H : ℕ)
    (target : (C J K).width=partialWidth J)
    (widths : ∀ j R,J≤j → R∈sparseLaterDepths depth J K j → (C j R).width=partialWidth j)
    (cap : ∀ j R,J≤j → R∈sparseLaterDepths depth J K j → ((C j R).delta:ℝ)≤
      packetBudget b₀ R j*(1+(partialWidth j:ℝ))^(-(C j R).eta))
    (a : ℤ) (w : I→ℤ) (N : I→ℕ) (runs : ∀ j,0<N j/(3*(C J K).width)) :
    let A := C J K
    let bit := fun j=>nativeBinaryRead (q j) (hq j)
    let F := actualFields (q J) (hq J) A.width (hS J K)
    let T := sparseWorldLaw A (flaggedWordLaw F (bit J)) (unflaggedCodeLaw F (bit J))
    let L := originalSparseFamily C q hq hS bit
    (1-∑ _i : I,2*ENNReal.ofReal (completePrefixCost b₀ bstar J))*
       T (physicallyReadyWorld A H a w N) ≤
       stationaryStack (mixedSchedule depth (denseSchedule bs hξ Q) L) (settledPrefixes A w N) := by
  dsimp only
  let bit := fun j=>nativeBinaryRead (q j) (hq j)
  let L := originalSparseFamily C q hq hS bit
  have bound (x : ℤ) := original_full_prefix_contact C q hq hS depth b0p bs hξ Q J2 target widths cap x
  have h := native_selected_stationary_lower (C J K) (hq J) (hS J K) (bit J)
    (H:=H) a w N depth J K K0 Kd (denseSchedule bs hξ Q) L runs _ bound
  change _≤stationaryStack (mixedSchedule depth (denseSchedule bs hξ Q) (updateSparse L J K (L J K))) _ at h
  rwa [self_sparse_update] at h

/-- Same-world sparse activation through settling, using the actual
B336 rare probability and the native later contact budget. The
three losses (geometry, pure count, and later paint) are factored. -/
theorem original_stationary_frame_lower {I : Type*} [Fintype I]
    (C : (j R : ℕ)→Config R) (q : ℕ→ℕ)
    (hq : ∀ j,0<q j) (hS : ∀ j R,(C j R).width=2^q j)
    (depth : ℕ→ℕ) {b₀ bstar ξ : ℝ}
    (b0p : 0≤b₀) (bs : bstar∈Icc (0:ℝ) 1) (hξ : 0≤ξ)
    (Q : (j : ℕ)→Measure (Grain (denseWidth j))) [∀ j,IsProbabilityMeasure (Q j)]
    {J K : ℕ} (J2 : 2≤J) (K0 : 0<K) (Kd : K≤depth J) {H : ℕ} (H0 : 0<H)
    (target : (C J K).width=partialWidth J)
    (widths : ∀ j R,J≤j → R∈sparseLaterDepths depth J K j → (C j R).width=partialWidth j)
    (cap : ∀ j R,J≤j → R∈sparseLaterDepths depth J K j → ((C j R).delta:ℝ)≤
      packetBudget b₀ R j*(1+(partialWidth j:ℝ))^(-(C j R).eta))
    (a : ℤ) (w : I→ℤ) (N : I→ℕ)
    (wL : ∀ j,a≤w j) (wR : ∀ j,w j+(N j:ℤ)≤a+(H:ℤ))
    (runs : ∀ j,0<N j/(3*(C J K).width)) :
    let A := C J K
    let bit := fun j=>nativeBinaryRead (q j) (hq j)
    let L := originalSparseFamily C q hq hS bit
    let f := protectedFloor A.b A.eta A.s (physicalLengthBudget A.rates H)
      (physicalArityBudget A.rates H) K
    (1-∑ _i : I,2*ENNReal.ofReal (completePrefixCost b₀ bstar J))*
       ((ENNReal.ofReal (f*flagP A.s)*(1-∑ i,pureWindowLoss A (N i)))*uniformLine (goodFrame A H a w N)) ≤
       stationaryStack (mixedSchedule depth (denseSchedule bs hξ Q) L) (settledPrefixes A w N) := by
  dsimp only
  have ready := native_measured_ready_lower (C J K) (hq J) (hS J K) (nativeBinaryRead (q J) (hq J))
    (nativeBinaryRead_nonzero (q J) (hq J)) H0 a w N wL wR runs
  have kept := original_grouped_selected_retention C q hq hS depth b0p bs hξ Q J2 K0 Kd H
    target widths cap a w N runs
  exact (mul_le_mul' le_rfl ready).trans kept

end
end C186BB
