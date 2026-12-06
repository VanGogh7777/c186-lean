module

public import C186Mixed.NativeProduct
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

@[expose] public section
namespace C186Mixed
open Set Finset MeasureTheory C186AR C186AS C186AT C186AV C186BD C186AZ C186BH C186BJ C186BK
open scoped Classical ENNReal C186AR C186AS C186BF C186BG C186BH
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

def denseBad {b₀ : ℝ} {b0 : 0<b₀} {b1 : b₀<1} {ξ : ℝ}
    (n j : ℕ) : Set (RawPair b0 b1 ξ) :=
  (fun w=>w.2.1 j) ⁻¹' denseCrossBad (denseWidth j) n

def sparseBad {b₀ : ℝ} (b0 : 0<b₀) (b1 : b₀<1) (ξ : ℝ)
    (n : ℕ) (k : ℕ×ℕ) : Set (RawPair b0 b1 ξ) :=
  (fun w=>w.2.2 k) ⁻¹' C186Uniform.halfMismatch (sparseC b0 b1 ξ k) n

theorem dense_bad_measurable {b₀ : ℝ} {b0 : 0<b₀} {b1 : b₀<1} {ξ : ℝ} (n j : ℕ) :
    MeasurableSet (denseBad (b0:=b0) (b1:=b1) (ξ:=ξ) n j) :=
  (measurable_pi_apply j).comp (measurable_fst.comp measurable_snd) (dense_cross_bad_measurable _ _)

theorem sparse_bad_measurable {b₀ : ℝ} (b0 : 0<b₀) (b1 : b₀<1) (ξ : ℝ)
    (n : ℕ) (k : ℕ×ℕ) : MeasurableSet (sparseBad b0 b1 ξ n k) :=
  (measurable_pi_apply k).comp (measurable_snd.comp measurable_snd)
    (C186Uniform.half_mismatch_measurable _ _)

def sourcesBad {b₀ : ℝ} (b0 : 0<b₀) (b1 : b₀<1) (ξ : ℝ) (n : ℕ) :
    Set (RawPair b0 b1 ξ) :=
  (⋃ j : ℕ,denseBad n j) ∪
  (⋃ j : ℕ,⋃ R ∈ positiveDepths (originalDepth j), sparseBad b0 b1 ξ n (j,R))

/-- Disagree on any actually visible final binary site on either half-line. -/
def mixedHalfBad {b₀ : ℝ} (b0 : 0<b₀) (b1 : b₀<1) (ξ : ℝ) (n : ℕ) :
    Set (RawPair b0 b1 ξ) :=
  {w | (∃ x : ℤ,x≤0 ∧ (renderedPair b0 b1 ξ (mid n) false w).1 x ≠
          (renderedPair b0 b1 ξ (mid n) true w).1 x) ∨
       (∃ x : ℤ,(n:ℤ)≤x ∧ (renderedPair b0 b1 ξ (mid n) false w).1 x ≠
          (renderedPair b0 b1 ξ (mid n) true w).2 x)}

private theorem in_depths {m R : ℕ} (R0 : 0<R) (le : R≤m) : R∈positiveDepths m := by
  unfold positiveDepths
  exact Finset.mem_map.mpr ⟨R-1,Finset.mem_range.mpr (by omega),by simp; omega⟩

private theorem scale_merge_site {m : ℕ} {a b : MarkedLine} {u v : ℕ→MarkedLine} {x : ℤ}
    (d : a x=b x) (s : ∀ i∈positiveDepths m,u i x=v i x) :
    scaleMerge m (a,u) x=scaleMerge m (b,v) x := by
  induction m with
  | zero => exact d
  | succ m ih =>
    have old : ∀ i∈positiveDepths m,u i x=v i x := by
      intro i hi
      apply s
      unfold positiveDepths at hi ⊢
      exact Finset.map_subset_map.mpr ((Finset.range_mono (Nat.le_succ m))) hi
    have tail := s (m+1) (in_depths (by omega) le_rfl)
    simp only [scaleMerge,mergeMark,mergeMarkAt]
    rw [ih old,tail]

private theorem settled_at_shared_sources {u v : GroupInput} {x : ℤ}
    (b : u.1.1 x=v.1.1 x) (d : ∀ j,u.1.2 j x=v.1.2 j x)
    (s : ∀ j R,R∈positiveDepths (originalDepth j) → u.2 (j,R) x=v.2 (j,R) x) :
    settled (splitGroup originalDepth u) x=settled (splitGroup originalDepth v) x := by
  have g (j : ℕ) : (splitGroup originalDepth u).2 j x=(splitGroup originalDepth v).2 j x :=
    scale_merge_site (d j) (fun R hR=>s j R hR)
  have stages (k : ℕ) : stagePaint k (splitGroup originalDepth u) x=
      stagePaint k (splitGroup originalDepth v) x := by
    induction k with
    | zero => exact b
    | succ k ih => simp only [stagePaint,ih,g]
  unfold settled
  simp_rw [stages]

private def pick {A : Type*} (left : Bool) (w : A×A) : A :=
  if left then w.1 else w.2

private theorem shared_selected_half {b₀ : ℝ} (b0 : 0<b₀) (b1 : b₀<1) (ξ : ℝ)
    (n : ℕ) (hn : 0<n) (w : RawPair b0 b1 ξ) (good : w∉sourcesBad b0 b1 ξ n)
    (left : Bool) (x : ℤ) (hx : if left then x≤0 else (n:ℤ)≤x) :
    (renderedPair b0 b1 ξ (mid n) false w).1 x=
      pick left (renderedPair b0 b1 ξ (mid n) true w) x := by
  let R := unzipGrouped (readCharts b0 b1 ξ (mid n) false w)
  let C := unzipGrouped (readCharts b0 b1 ξ (mid n) true w)
  have he : pick left (renderedPair b0 b1 ξ (mid n) true w) =
      settled (splitGroup originalDepth (pick left C)) := by cases left <;> rfl
  rw [he]
  change settled (splitGroup originalDepth R.1) x=_
  apply settled_at_shared_sources
  · cases left
    · have rx : (n:ℤ)≤x := hx
      have hh : ¬ x≤mid n := by unfold mid; omega
      simp [R,C,unzipGrouped,readCharts,pairedTape,pick,tapePair,tapeSplice,hh]
    · have lx : x≤0 := hx
      have hh : x≤mid n := lx.trans (by unfold mid; positivity)
      simp [R,C,unzipGrouped,readCharts,pairedTape,pick,tapePair,tapeSplice,hh]
  · intro j
    have ok : w.2.1 j ∉ denseCrossBad (denseWidth j) n :=
      fun bad=>good (Or.inl (Set.mem_iUnion.mpr ⟨j,bad⟩))
    cases left
    · exact dense_right_literal _ _ _ (show (n:ℤ)≤x from hx) ok
    · exact dense_left_literal _ _ _ (show x≤0 from hx)
  · intro j R' hR
    let k := (j,R')
    let config := sparseC b0 b1 ξ k
    have ok : w.2.2 k ∉ C186Uniform.halfMismatch config n :=
      fun bad=>good (Or.inr (Set.mem_iUnion.mpr ⟨j,Set.mem_iUnion₂.mpr ⟨R',hR,bad⟩⟩))
    cases left
    · by_contra ne
      exact ok (Or.inr ⟨x,show (n:ℤ)≤x from hx,ne⟩)
    · by_contra ne
      exact ok (Or.inl ⟨x,show x≤0 from hx,ne⟩)

theorem actual_mixed_mismatch_subset {b₀ : ℝ} (b0 : 0<b₀) (b1 : b₀<1) (ξ : ℝ)
    (n : ℕ) (hn : 0<n) : mixedHalfBad b0 b1 ξ n⊆sourcesBad b0 b1 ξ n := by
  intro w H
  by_contra no
  rcases H with ⟨x,hx,bad⟩ | ⟨x,hx,bad⟩
  · exact bad (shared_selected_half b0 b1 ξ n hn w no true x hx)
  · exact bad (shared_selected_half b0 b1 ξ n hn w no false x hx)

section Budget
variable {b₀ bstar ξ : ℝ} (b0 : 0<b₀) (b1 : b₀<1)
variable (bs : bstar∈Icc (0:ℝ) 1) (hξ : 0≤ξ)
variable (Q : (j : ℕ)→Measure (Grain (denseWidth j))) [∀ j,IsProbabilityMeasure (Q j)]

private theorem dense_pair_marginal (j : ℕ) :
    (rawPairLaw b0 b1 bs hξ Q).map (fun w=>w.2.1 j)=
      (dTapeLaw bs hξ Q j).prod (dTapeLaw bs hξ Q j) := by
  change (rawPairLaw b0 b1 bs hξ Q).map ((fun (w : ∀ i : ℕ,DenseTape i×DenseTape i)=>w j) ∘
    (Prod.fst ∘ Prod.snd))=_
  unfold rawPairLaw
  rw [←Measure.map_map (measurable_pi_apply j) (measurable_fst.comp measurable_snd),
    ←Measure.map_map measurable_fst measurable_snd,
    Measure.map_snd_prod,measure_univ,one_smul,Measure.map_fst_prod,measure_univ,one_smul,
    Measure.infinitePi_map_eval]

private theorem sparse_pair_marginal (k : ℕ×ℕ) :
    (rawPairLaw b0 b1 bs hξ Q).map (fun w=>w.2.2 k)=
      (sTapeLaw b0 b1 ξ k).prod (sTapeLaw b0 b1 ξ k) := by
  change (rawPairLaw b0 b1 bs hξ Q).map
    ((fun (w : ∀ i : ℕ×ℕ,SparseTape b0 b1 ξ i×SparseTape b0 b1 ξ i)=>w k) ∘
      (Prod.snd ∘ Prod.snd))=_
  unfold rawPairLaw
  rw [←Measure.map_map (measurable_pi_apply k) (measurable_snd.comp measurable_snd),
    ←Measure.map_map measurable_snd measurable_snd,
    Measure.map_snd_prod,measure_univ,one_smul,Measure.map_snd_prod,measure_univ,one_smul,
    Measure.infinitePi_map_eval]

def gain (ξ : ℝ) (n : ℕ) : ℝ := (1+(n:ℝ))^(-ξ)
def denseCharge (ξ bstar : ℝ) (n : ℕ) : ℝ := 2*(4:ℝ)^ξ*bstar*gain ξ n
def sparseCharge (ξ b₀ : ℝ) (n : ℕ) : ℝ := 8*(4:ℝ)^(mixEta ξ)*b₀*gain ξ n

private theorem dense_local_charge (n j : ℕ) :
    rawPairLaw b0 b1 bs hξ Q (denseBad n j) ≤
      ENNReal.ofReal (denseCharge ξ bstar n*squareBudget j) := by
  have m : Measurable (fun w : RawPair b0 b1 ξ=>w.2.1 j) :=
    (measurable_pi_apply j).comp (measurable_fst.comp measurable_snd)
  unfold denseBad
  rw [←Measure.map_apply m (dense_cross_bad_measurable _ _),dense_pair_marginal b0 b1 bs hξ Q j]
  refine (native_dense_cross_cost (denseTheta bs hξ j) (Q j) n).trans ?_
  by_cases near : (n:ℤ)<mid n+(denseWidth j:ℤ)
  · rw [ite_eq_left near]
    let T : ℝ := (denseWidth j:ℕ)
    have T0 : 0<T := by
      dsimp [T]
      exact_mod_cast (Nat.zero_lt_succ j).trans_le (denseWidth_ge j)
    have bound : (1+(n:ℝ))/4≤T := by
      have t : (1+(n:ℤ))≤4*(denseWidth j:ℤ) := by unfold mid at near; omega
      have tN : 1+n≤4*denseWidth j := by exact_mod_cast t
      have tR := (Nat.cast_le (α:=ℝ)).mpr tN
      push_cast at tR
      dsimp [T]
      linarith
    have dec := Real.rpow_le_rpow_of_nonpos (show 0<(1+(n:ℝ))/4 by positivity)
      bound (neg_nonpos.mpr hξ)
    have prodPow : T*T^(-1-ξ)=T^(-ξ) := by
      rw [show -ξ=(1:ℝ)+(-1-ξ) by ring,Real.rpow_add T0,Real.rpow_one]
    have splitPow : ((1+(n:ℝ))/4)^(-ξ)=(4:ℝ)^ξ*gain ξ n := by
      unfold gain
      rw [Real.div_rpow (by positivity) (by norm_num),Real.rpow_neg (by norm_num : 0≤(4:ℝ)),div_inv_eq_mul,mul_comm]
    change ENNReal.ofReal (2*T*(bstar*squareBudget j*T^(-1-ξ)))≤_
    apply ENNReal.ofReal_le_ofReal
    have bs0 := bs.1
    calc
      _ = (2*bstar*squareBudget j)*(T*T^(-1-ξ)) := by ring
      _ ≤ (2*bstar*squareBudget j)*(((1+(n:ℝ))/4)^(-ξ)) := by
        rw [prodPow]
        exact mul_le_mul_of_nonneg_left dec (by unfold squareBudget; positivity)
      _ = _ := by rw [splitPow]; unfold denseCharge; ring
  · rw [ite_eq_right near]
    exact zero_le

private theorem sparse_budget_dominated {b : ℝ} (b0 : 0≤b) (j R : ℕ) :
    (R+1:ℝ)*packetBudget b R (sourceIndex j)≤b*squareBudget j*squareBudget R := by
  let J : ℝ := (j:ℝ)+1
  let S : ℝ := (sourceIndex j:ℝ)+1
  let K : ℝ := (R:ℝ)+1
  have J0 : 0<J := by unfold J; positivity
  have K0 : 0<K := by unfold K; positivity
  have K1 : 1≤K := le_add_of_nonneg_left (by positivity : 0≤(R:ℝ))
  have JS : J≤S := by
    dsimp [J,S,sourceIndex]
    gcongr
    exact le_max_right _ _
  have S0 := J0.trans_le JS
  have sqJS := pow_le_pow_left₀ J0.le JS 2
  have sqK : K^2≤K^3 := by
    rw [pow_succ]
    exact le_mul_of_one_le_right (sq_nonneg K) K1
  change K*(b/(S^2*K^4))≤b*(1/J^2)*(1/K^2)
  calc
    _ = b/(S^2*K^3) := by field_simp
    _ ≤ b/(J^2*K^2) := div_le_div_of_nonneg_left b0 (by positivity)
      (mul_le_mul sqJS sqK (sq_nonneg K) (sq_nonneg S))
    _ = _ := by field_simp

private theorem sparse_local_charge (n : ℕ) (hn : 0<n) (j R : ℕ) :
    rawPairLaw b0 b1 bs hξ Q (sparseBad b0 b1 ξ n (j,R)) ≤
      ENNReal.ofReal (sparseCharge ξ b₀ n*squareBudget j*squareBudget R) := by
  let k := (j,R)
  let C := sparseC b0 b1 ξ k
  have cal : (C.delta:ℝ)≤C.b*(1+(C.width:ℝ))^(-C.eta) :=
    (epsilon_spec b0 b1 (mixEta_nonneg ξ) (sourceIndex j) R).2.2
  have m : Measurable (fun w : RawPair b0 b1 ξ=>w.2.2 k) :=
    (measurable_pi_apply k).comp (measurable_snd.comp measurable_snd)
  change rawPairLaw b0 b1 bs hξ Q ((fun w=>w.2.2 k) ⁻¹' C186Uniform.halfMismatch C n)≤_
  rw [←Measure.map_apply m (C186Uniform.half_mismatch_measurable C n),sparse_pair_marginal b0 b1 bs hξ Q k]
  refine (C186Uniform.native_protected_half_line_bound C (sparseUpper b0 b1 ξ k)
    (sparseLower b0 b1 ξ k) n hn cal).trans (ENNReal.ofReal_le_ofReal ?_)
  have g : gain (mixEta ξ) n≤gain ξ n :=
    Real.rpow_le_rpow_of_exponent_le
      (le_add_of_nonneg_right (by positivity : 0≤(n:ℝ))) (neg_le_neg (le_max_right 1 ξ))
  have hB := sparse_budget_dominated b0.le j R
  change 8*(4:ℝ)^(mixEta ξ)*(R+1:ℝ)*packetBudget b₀ R (sourceIndex j)*gain (mixEta ξ) n≤_
  calc
    _ = (8*(4:ℝ)^(mixEta ξ))*((R+1:ℝ)*packetBudget b₀ R (sourceIndex j))*gain (mixEta ξ) n := by ring
    _ ≤ (8*(4:ℝ)^(mixEta ξ))*(b₀*squareBudget j*squareBudget R)*gain ξ n :=
      mul_le_mul (mul_le_mul_of_nonneg_left hB (by positivity)) g
        (by unfold gain; positivity) (by unfold squareBudget; positivity)
    _ = _ := by unfold sparseCharge; ring

private theorem square_sum (A : ℝ) (hA : 0≤A) :
    (∑' j,ENNReal.ofReal (A*squareBudget j))≤ENNReal.ofReal (2*A) := by
  rw [tsum_eq_zero_add' CompleteLattice.summable]
  have z : A*squareBudget 0=A := by norm_num [squareBudget]
  rw [z]
  have tail : (∑' k : ℕ,ENNReal.ofReal (A*squareBudget (k+1)))≤ENNReal.ofReal A := by
    simpa only [Nat.add_comm,Nat.cast_one,div_one] using (weighted_square_tail A hA 1 (by decide))
  refine (add_le_add le_rfl tail).trans_eq ?_
  rw [←ENNReal.ofReal_add hA hA]
  congr 1
  ring

/-- Uniform bound on the mismatch of the two entire *settled* observed
halves, on the exact independent dense/sparse physical source measure. -/
theorem native_mixed_material_half_line_bound (n : ℕ) (hn : 0<n) :
    rawPairLaw b0 b1 bs hξ Q (mixedHalfBad b0 b1 ξ n) ≤
      ENNReal.ofReal ((4*(4:ℝ)^ξ*bstar + 32*(4:ℝ)^(mixEta ξ)*b₀)*gain ξ n) := by
  let M := rawPairLaw b0 b1 bs hξ Q
  let A := denseCharge ξ bstar n
  let B := sparseCharge ξ b₀ n
  have bs0 := bs.1
  have A0 : 0≤A := by unfold A denseCharge gain; positivity
  have B0 : 0≤B := by unfold B sparseCharge gain; positivity
  have D : M (⋃ j : ℕ,denseBad n j)≤ENNReal.ofReal (2*A) :=
    (measure_iUnion_le _).trans ((tsum_le_tsum (fun j=>dense_local_charge b0 b1 bs hξ Q n j)).trans
      (square_sum A A0))
  have S (j : ℕ) : M (⋃ R∈positiveDepths (originalDepth j),sparseBad b0 b1 ξ n (j,R))≤
      ENNReal.ofReal ((2*B)*squareBudget j) := by
    refine (measure_biUnion_finset_le _ _).trans ?_
    calc
      _ ≤ ∑ R ∈ positiveDepths (originalDepth j),ENNReal.ofReal ((B*squareBudget j)*squareBudget R) :=
        Finset.sum_le_sum (fun R _=>sparse_local_charge b0 b1 bs hξ Q n hn j R)
      _ ≤ ∑' R,ENNReal.ofReal ((B*squareBudget j)*squareBudget R) :=
        sum_le_tsum _
      _ ≤ _ := (square_sum (B*squareBudget j) (by unfold squareBudget; positivity)).trans_eq (by congr 1;ring)
  have S' : M (⋃ j : ℕ,⋃ R∈positiveDepths (originalDepth j),sparseBad b0 b1 ξ n (j,R))≤
      ENNReal.ofReal (4*B) := by
    refine ((measure_iUnion_le _).trans (tsum_le_tsum S)).trans ?_
    exact (square_sum (2*B) (by positivity)).trans_eq (by congr 1;ring)
  refine (measure_mono (actual_mixed_mismatch_subset b0 b1 ξ n hn)).trans ?_
  unfold sourcesBad
  refine ((measure_union_le _ _).trans (add_le_add D S')).trans_eq ?_
  rw [←ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  unfold A B denseCharge sparseCharge
  ring

private theorem side_event_measurable {Ω : Type*} [MeasurableSpace Ω]
    (R : ℤ→Prop) (u v : Ω→BinaryLine) (mu : Measurable u) (mv : Measurable v) :
    MeasurableSet {w | ∃ x : ℤ,R x ∧ u w x≠v w x} := by
  let C : Set (Bool×Bool) := {z | z.1≠z.2}
  let F (x : ℤ) (w : Ω) := (u w x,v w x)
  have mC : MeasurableSet C := (Set.to_countable _).measurableSet
  have mF (x : ℤ) : Measurable (F x) :=
    ((measurable_pi_apply x).comp mu).prodMk ((measurable_pi_apply x).comp mv)
  have e : {w | ∃ x : ℤ,R x ∧ u w x≠v w x}=
      ⋃ x : ℤ, {w | R x} ∩ (F x ⁻¹' C) := by ext w; simp [F,C]
  rw [e]
  exact MeasurableSet.iUnion (fun x=>(MeasurableSet.const _).inter (mF x mC))

include bs hξ Q in
theorem mixed_half_bad_measurable (n : ℕ) : MeasurableSet (mixedHalfBad b0 b1 ξ n) := by
  let f := renderedPair b0 b1 ξ (mid n) false
  let g := renderedPair b0 b1 ξ (mid n) true
  have mf : Measurable f := (native_rendered_pair_law b0 b1 bs hξ Q (mid n) false).measurable
  have mg : Measurable g := (native_rendered_pair_law b0 b1 bs hξ Q (mid n) true).measurable
  exact (side_event_measurable (fun x=>x≤0) (Prod.fst ∘ f) (Prod.fst ∘ g)
      (measurable_fst.comp mf) (measurable_fst.comp mg)).union
    (side_event_measurable (fun x=>(n:ℤ)≤x) (Prod.fst ∘ f) (Prod.snd ∘ g)
      (measurable_fst.comp mf) (measurable_snd.comp mg))

/-- Exact coupling witness: one full observed binary original, independent
full binary completions of that same law, and the original polynomial bound
for mismatch at any site on the two inspected half-lines. -/
theorem native_mixed_material_half_line_coupling (n : ℕ) (hn : 0<n) :
    let P := rawPairLaw b0 b1 bs hξ Q
    let μ := nativeMaterial b0 b1 (mixEta_nonneg ξ) bs hξ Q
    MeasurableSet (mixedHalfBad b0 b1 ξ n) ∧
    P.map (fun w=>(renderedPair b0 b1 ξ (mid n) false w).1)=μ ∧
    P.map (renderedPair b0 b1 ξ (mid n) true)=μ.prod μ ∧
    P (mixedHalfBad b0 b1 ξ n)≤
      ENNReal.ofReal ((4*(4:ℝ)^ξ*bstar + 32*(4:ℝ)^(mixEta ξ)*b₀)*gain ξ n) := by
  have mr := native_rendered_pair_law b0 b1 bs hξ Q (mid n) false
  have mc := native_rendered_pair_law b0 b1 bs hξ Q (mid n) true
  let μ := nativeMaterial b0 b1 (mixEta_nonneg ξ) bs hξ Q
  let : IsProbabilityMeasure μ := native_material_probability b0 b1 (mixEta_nonneg ξ) bs hξ Q
  refine ⟨mixed_half_bad_measurable b0 b1 bs hξ Q n,?_,mc.map_eq,native_mixed_material_half_line_bound b0 b1 bs hξ Q n hn⟩
  change (rawPairLaw b0 b1 bs hξ Q).map (Prod.fst ∘ renderedPair b0 b1 ξ (mid n) false)=μ
  rw [←Measure.map_map measurable_fst mr.measurable,mr.map_eq,Measure.map_fst_prod,measure_univ,one_smul]

end Budget

end
end C186Mixed
