module
public import C186Tail.CutJoin

@[expose] public section

/-! Summed native long-cut costs. The final rare exponent needs only
a cubic extra power for mismatch, so no additional logarithmic
asymptotic about sparse layer indices is used. -/
noncomputable section
namespace C186Tail
open Classical Finset MeasureTheory C186AR C186AS C186AT C186AZ C186BD
open C186Mixed C186DenseCost C186Environment
open scoped ENNReal C186AR C186AS
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

def contactEnvelope (D M : ℕ) (ξ : ℝ) : ℝ :=
  (1+(M:ℝ)/(D:ℝ))*(D:ℝ)^(-ξ)

private theorem tail_envelope_mono {D W M : ℕ} (D0 : 0<D) (dw : D≤W)
    {ξ : ℝ} (ξ0 : 0≤ξ) :
    contactEnvelope W M ξ≤contactEnvelope D M ξ := by
  have d : (0:ℝ)<D := by exact_mod_cast D0
  have w : (D:ℝ)≤W := by exact_mod_cast dw
  unfold contactEnvelope
  apply mul_le_mul
  · apply add_le_add le_rfl
    exact div_le_div_of_nonneg_left (by positivity) d w
  · exact Real.rpow_le_rpow_of_nonpos d w (neg_nonpos.mpr ξ0)
  · positivity
  · positivity

private theorem square_total (A : ℝ) (hA : 0≤A) :
    (∑' j : ℕ,ENNReal.ofReal (A*squareBudget j))≤ENNReal.ofReal (2*A) := by
  rw [tsum_eq_zero_add' CompleteLattice.summable]
  have tail : (∑' k : ℕ,ENNReal.ofReal (A*squareBudget (k+1)))≤ENNReal.ofReal (A/1) := by
    simpa only [Nat.add_comm,Nat.cast_one] using weighted_square_tail A hA 1 (by decide)
  have t : ENNReal.ofReal (A*squareBudget 0)=ENNReal.ofReal A := by simp [squareBudget]
  rw [t]
  refine (add_le_add le_rfl tail).trans_eq ?_
  simp only [div_one,←ENNReal.ofReal_add hA hA]
  congr 1
  ring

private theorem square_two_total (A : ℝ) (hA : 0≤A) :
    (∑' k : ℕ×ℕ,ENNReal.ofReal (A*squareBudget k.1*squareBudget k.2))≤
      ENNReal.ofReal (4*A) := by
  rw [tsum_prod']
  have h (j : ℕ) : (∑' R : ℕ, ENNReal.ofReal (A*squareBudget j*squareBudget R))≤
      ENNReal.ofReal (2*(A*squareBudget j)) :=
    square_total (A*squareBudget j) (by unfold squareBudget; positivity)
  refine (tsum_le_tsum h).trans ?_
  have E (j : ℕ) : 2*(A*squareBudget j)=(2*A)*squareBudget j := by ring
  simp_rw [E]
  refine (square_total _ (by positivity)).trans_eq ?_
  congr 1
  ring

private theorem original_sparse_delta {b₀ ξ : ℝ} (b0 : 0<b₀) (b1 : b₀<1)
    (ξ1 : 1≤ξ) (j R : ℕ) :
    (((sparseC b0 b1 ξ (j,R)).delta:UnitRate):ℝ)≤
      b₀*squareBudget j*squareBudget R*((sparseC b0 b1 ξ (j,R)).width+1:ℝ)^(-ξ) := by
  let I := sourceIndex j
  let d := (sparseC b0 b1 ξ (j,R)).delta
  let W := (sparseC b0 b1 ξ (j,R)).width
  have P : (d:ℝ)≤packetBudget b₀ R I*(1+(W:ℝ))^(-ξ) := by
    have B := (epsilon_spec b0 b1 (mixEta_nonneg ξ) I R).2.2
    simpa only [d,W,sparseC,nativeConfigs,protoConfigs,originalConfig,I,mixEta,max_eq_right ξ1] using B
  have K : j≤I := le_max_right _ _
  have E : packetBudget b₀ R I≤b₀*squareBudget j*squareBudget R := by
    unfold packetBudget squareBudget
    have i : (j:ℝ)+1≤(I:ℝ)+1 := by exact_mod_cast Nat.succ_le_succ K
    have r : 1≤(R:ℝ)+1 := by linarith only [Nat.cast_nonneg (α:=ℝ) R]
    have r2 : ((R:ℝ)+1)^2≤((R:ℝ)+1)^4 := by
      rw [show (4:ℕ)=2+2 by decide,pow_add]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (one_le_pow₀ r : (1:ℝ)≤((R:ℝ)+1)^2) (by positivity)
    rw [mul_one_div,mul_one_div,div_div]
    apply div_le_div_of_nonneg_left b0.le (by positivity)
    gcongr
  change (d:ℝ)≤b₀*squareBudget j*squareBudget R*((W:ℝ)+1)^(-ξ)
  rw [add_comm (W:ℝ) 1]
  exact P.trans (mul_le_mul_of_nonneg_right E (by positivity))

private theorem dense_layer_envelope {bstar ξ : ℝ} (bs : bstar∈Set.Icc (0:ℝ) 1)
    (ξ0 : 0≤ξ) {D M j : ℕ} (D0 : 0<D) (dj : D<denseWidth j) :
    (denseSchedule bs ξ0 originalDensePayload j).risk M≤
      ENNReal.ofReal ((bstar*contactEnvelope D M ξ)*squareBudget j) := by
  let W := denseWidth j
  have b0 := bs.1
  have w : 0<(W:ℝ) := by exact_mod_cast D0.trans dj
  have W0 : D≤W := dj.le
  change ENNReal.ofReal (((W:ℝ)+M)*(bstar*squareBudget j*(W:ℝ)^(-1-ξ)))≤_
  apply ENNReal.ofReal_le_ofReal
  have id : (W:ℝ)^(-1-ξ)=(W:ℝ)⁻¹*(W:ℝ)^(-ξ) := by
    rw [sub_eq_add_neg,Real.rpow_add w,Real.rpow_neg_one]
  rw [id]
  calc
    _ = (bstar*squareBudget j)*contactEnvelope W M ξ := by
      unfold contactEnvelope
      field_simp
    _ ≤ (bstar*squareBudget j)*contactEnvelope D M ξ := mul_le_mul_of_nonneg_left
      (tail_envelope_mono D0 W0 ξ0) (by unfold squareBudget; positivity)
    _ = _ := by ring

private theorem sparse_layer_envelope {b₀ ξ : ℝ} (b0 : 0<b₀) (b1 : b₀<1) (ξ1 : 1≤ξ)
    {D M : ℕ} (D0 : 0<D) (k : ℕ×ℕ) (d : D<(sparseC b0 b1 ξ k).width) :
    (literalSparse b0 b1 ξ k.1 k.2).risk M≤
      ENNReal.ofReal ((b₀*contactEnvelope D M ξ)*squareBudget k.1*squareBudget k.2) := by
  let W := (sparseC b0 b1 ξ k).width
  let δ := (sparseC b0 b1 ξ k).delta
  have ww : (0:ℝ)<W := by exact_mod_cast D0.trans d
  have Dlt : (D:ℝ)≤W := by exact_mod_cast d.le
  have a := original_sparse_delta b0 b1 ξ1 k.1 k.2
  have ξ0 : 0≤ξ := by linarith
  have b := Real.rpow_le_rpow_of_nonpos ww (by linarith : (W:ℝ)≤(W:ℝ)+1) (neg_nonpos.mpr ξ0)
  change ENNReal.ofReal ((δ:ℝ)*(1+(M:ℝ)/(W:ℝ)))≤_
  apply ENNReal.ofReal_le_ofReal
  have p0 : 0≤b₀*squareBudget k.1*squareBudget k.2 := by unfold squareBudget; positivity
  have de : (δ:ℝ)≤b₀*squareBudget k.1*squareBudget k.2*(W:ℝ)^(-ξ) :=
    a.trans (mul_le_mul_of_nonneg_left b p0)
  calc
    _ ≤ b₀*squareBudget k.1*squareBudget k.2*(W:ℝ)^(-ξ)*(1+(M:ℝ)/(W:ℝ)) :=
      mul_le_mul_of_nonneg_right de (by positivity)
    _ = b₀*squareBudget k.1*squareBudget k.2*contactEnvelope W M ξ := by unfold contactEnvelope; ring
    _ ≤ b₀*squareBudget k.1*squareBudget k.2*contactEnvelope D M ξ :=
      mul_le_mul_of_nonneg_left (tail_envelope_mono D0 d.le ξ0) p0
    _ = _ := by ring

theorem original_long_contact_power {b₀ bstar ξ : ℝ} (b0 : 0<b₀) (b1 : b₀<1)
    (ξ1 : 1≤ξ) (bs : bstar∈Set.Icc (0:ℝ) 1)
    {D : ℕ} (D0 : 0<D) (a : ℤ) (M : ℕ) :
    cutWorldLaw b0 b1 bs (zero_le_one.trans ξ1) (Attached.longContact (ξ:=ξ) b0 b1 D a M)≤
      ENNReal.ofReal ((2*bstar+4*b₀)*contactEnvelope D M ξ) := by
  refine (Attached.native_long_contact_budget b0 b1 bs (zero_le_one.trans ξ1) D a M).trans ?_
  have p0 : 0≤contactEnvelope D M ξ := by unfold contactEnvelope; positivity
  have A := square_total (bstar*contactEnvelope D M ξ) (mul_nonneg bs.1 p0)
  have B := square_two_total (b₀*contactEnvelope D M ξ) (mul_nonneg b0.le p0)
  have eDense : (∑' j : ℕ, if D<denseWidth j then (denseSchedule bs
      (zero_le_one.trans ξ1) originalDensePayload j).risk M else 0) ≤
        ENNReal.ofReal (2*(bstar*contactEnvelope D M ξ)) := by
    apply le_trans _ A
    apply tsum_le_tsum
    intro j
    dsimp only
    split_ifs with H
    · exact dense_layer_envelope bs (zero_le_one.trans ξ1) D0 H
    · exact zero_le
  have eSparse : (∑' k : ℕ×ℕ, if k.2∈positiveDepths (originalDepth k.1) ∧
      D<(sparseC b0 b1 ξ k).width then (literalSparse b0 b1 ξ k.1 k.2).risk M else 0) ≤
        ENNReal.ofReal (4*(b₀*contactEnvelope D M ξ)) := by
    apply le_trans _ B
    apply tsum_le_tsum
    intro k
    dsimp only
    split_ifs with H
    · exact sparse_layer_envelope b0 b1 ξ1 D0 k H.2
    · exact zero_le
  apply (add_le_add eDense eSparse).trans_eq
  have hb := bs.1
  rw [←ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

private theorem sparse_mismatch_envelope {b₀ ξ : ℝ} (b0 : 0<b₀) (b1 : b₀<1) (ξ1 : 1≤ξ)
    {D M : ℕ} (D0 : 0<D) (k : ℕ×ℕ) (d : D<(sparseC b0 b1 ξ k).width) :
    2*((sparseC b0 b1 ξ k).delta:ℝ)*(zeroBranch (nativeDegree k.1):ℝ)*
      (1+((M-1:ℕ):ℝ)/(sparseC b0 b1 ξ k).width)≤
        (2*b₀*contactEnvelope D M (ξ+3))*squareBudget k.1*squareBudget k.2 := by
  let W := (sparseC b0 b1 ξ k).width
  let δ := (sparseC b0 b1 ξ k).delta
  have ww : (0:ℝ)<W := by exact_mod_cast D0.trans d
  have ξ0 : 0≤ξ := by linarith
  have a := original_sparse_delta b0 b1 ξ1 k.1 k.2
  have b := Real.rpow_le_rpow_of_nonpos ww (by linarith : (W:ℝ)≤(W:ℝ)+1) (neg_nonpos.mpr ξ0)
  have p0 : 0≤b₀*squareBudget k.1*squareBudget k.2 := by unfold squareBudget; positivity
  have de : (δ:ℝ)≤b₀*squareBudget k.1*squareBudget k.2*(W:ℝ)^(-ξ) :=
    a.trans (mul_le_mul_of_nonneg_left b p0)
  have zero : (zeroBranch (nativeDegree k.1):ℝ)=1/(W:ℝ)^3 :=
    zero_branch_rate (native_degree_pos _) (native_configs_width b0 b1 (mixEta_nonneg ξ) k.1 k.2)
  rw [zero]
  have R : ((M-1:ℕ):ℝ)≤M := by exact_mod_cast Nat.sub_le M 1
  have exactPow : (W:ℝ)^(-ξ)*(1/(W:ℝ)^3)=(W:ℝ)^(-(ξ+3)) := by
    have H : (W:ℝ)^(-3:ℝ)=((W:ℝ)^3)⁻¹ := by
      rw [show (-3:ℝ)=-(3:ℝ) by rfl,Real.rpow_neg ww.le,Real.rpow_ofNat]
    rw [show -(ξ+3)= -ξ+(-3) by ring,Real.rpow_add ww,H,one_div]
  change 2*(δ:ℝ)*(1/(W:ℝ)^3)*(1+((M-1:ℕ):ℝ)/(W:ℝ))≤_
  calc
    _ ≤ 2*(b₀*squareBudget k.1*squareBudget k.2*(W:ℝ)^(-ξ))*
        (1/(W:ℝ)^3)*(1+(M:ℝ)/(W:ℝ)) := by gcongr
    _ = 2*(b₀*squareBudget k.1*squareBudget k.2)*contactEnvelope W M (ξ+3) := by
      unfold contactEnvelope
      rw [←exactPow]
      ring
    _ ≤ 2*(b₀*squareBudget k.1*squareBudget k.2)*contactEnvelope D M (ξ+3) :=
      mul_le_mul_of_nonneg_left (tail_envelope_mono D0 d.le (by linarith)) (by positivity)
    _ = _ := by ring

theorem original_mismatch_power {b₀ bstar ξ : ℝ} (b0 : 0<b₀) (b1 : b₀<1)
    (ξ1 : 1≤ξ) (bs : bstar∈Set.Icc (0:ℝ) 1)
    {D : ℕ} (D0 : 0<D) (a : ℤ) (M : ℕ) :
    cutWorldLaw b0 b1 bs (zero_le_one.trans ξ1)
      (Attached.actualWindowMismatch (ξ:=ξ) b0 b1 D a M)≤
      ENNReal.ofReal ((8*b₀)*contactEnvelope D M (ξ+3)) := by
  refine (Attached.native_material_same_mask_mismatch_bound b0 b1 bs (zero_le_one.trans ξ1) D a M).trans ?_
  have p0 : 0≤contactEnvelope D M (ξ+3) := by unfold contactEnvelope; positivity
  have A := square_two_total (2*b₀*contactEnvelope D M (ξ+3)) (by positivity)
  refine (tsum_le_tsum (fun k=>?_)).trans (A.trans_eq ?_)
  · split_ifs with H
    · exact ENNReal.ofReal_le_ofReal (sparse_mismatch_envelope b0 b1 ξ1 D0 k H.2)
    · exact zero_le
  · congr 1
    ring

end C186Tail
