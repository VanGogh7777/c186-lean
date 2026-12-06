module
public import C186Factorial.Native
import Mathlib.Data.List.Pairwise
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

@[expose] public section

/-! The actual finite count exposes distinct dyadic labels with
disjoint forcing supports in the complete native padded observation. -/
noncomputable section
namespace C186Factorial
open Classical Finset C186F C186AL C186AO C186Pivot C186Intensity
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option linter.unusedSimpArgs false

/-- All dyadic bins whose left edge lies before the actual observation
prefix ends, including complete three-bin tests requiring padding. -/
def tagDomain (M : ℕ) : Finset Tag :=
  ((range M) ×ˢ (scales M)).filter (fun b=>b.1*2^b.2<M)

/-- The full domain is complete in a padded word of length 4M. The
more general endpoint below only needs the corresponding geometric fit. -/
theorem tag_fit_of_padding {M N : ℕ} (pad : 4*M≤N)
    {a : Tag} (ha : a∈tagDomain M) : a.1*2^a.2+3*2^a.2≤N := by
  obtain ⟨hu,left⟩ := mem_filter.mp ha
  obtain ⟨_,hk⟩ := mem_product.mp hu
  have hm : M≠0 := by omega
  have k : a.2≤Nat.log 2 M := by
    unfold scales at hk
    exact Nat.lt_succ_iff.mp (mem_range.mp hk)
  have L : (2:ℕ)^a.2≤M :=
    (Nat.pow_le_pow_right (by decide) k).trans (Nat.pow_log_le_self 2 hm)
  omega

private theorem witness_mem {h : ℕ→ℝ} {t : ℝ} {w : ℕ→ℝ} {M : ℕ}
    {c : Witness} (cv : WitnessValid h t w M c) (cl : c.last<M) :
    c.label∈tagDomain M := by
  apply mem_filter.mpr
  have l : c.lo<M := cv.ordered.trans_lt cl
  constructor
  · apply mem_product.mpr
    exact ⟨mem_range.mpr ((Nat.div_le_self _ _).trans_lt l),cv.scale_mem⟩
  · exact (Nat.div_mul_le_self _ _).trans_lt l

/-- First M actual outputs from the supplied padded native word. -/
def physicalPrefix {M N : ℕ} (mn : M≤N) (x : Word N) : Word M :=
  C186Intensity.view (a:=0) (show 0+M≤N by simpa only [zero_add] using mn) x

private def mask {N : ℕ} (x : Word N) (c : Witness) : Word N :=
  fun i=>if i.val∈c.hull then flip x i else false

private theorem mask_below {N : ℕ} (x : Word N) (c : Witness) :
    below (mask x c) (flip x) := by
  intro i hi
  by_cases h : i.val∈c.hull
  · simpa [mask,h] using hi
  · simp [mask,h] at hi

private theorem mask_mem {N : ℕ} (x : Word N) (c : Witness) (i : Fin N)
    (hi : mask x c i=true) : i.val∈c.hull := by
  by_contra h
  simp [mask,h] at hi

private theorem mask_separated {N : ℕ} (x : Word N) {c d : Witness}
    (h : Disjoint c.hull d.hull) : separated (mask x c) (mask x d) := by
  intro i ic id
  exact disjoint_left.mp h (mask_mem x c i ic) (mask_mem x d i id)

private theorem test_mask {M N : ℕ} (mn : M≤N) (u v τ : ℝ) (x : Word N)
    (w : ℕ→ℝ) {c : Witness} (cl : c.last<M)
    (cv : WitnessValid (diagonal u v (physicalPrefix mn x)) (Real.exp (-τ)) w M c) :
    test u v τ w c.label (mask x c) := by
  unfold test
  apply label_forced (Real.exp_pos (-τ)).le cv
  intro j hj
  have jM := (mem_Ico.mp hj).2
  have jM' : j<M := by omega
  have jN := jM'.trans_le mn
  rw [diagonal_on_word u v _ jM',diagonal_on_word u v _ jN]
  simp [physicalPrefix,C186Intensity.view,C186Intensity.viewEmbedding,flip,mask,hj]

/-- Actual count forces at least its own number of distinct labels.
The full three-bin candidate tests may overlap; the physical forcing
supports chosen inside the measured prefix are disjoint. -/
theorem actual_count_tags {M N : ℕ} (mn : M≤N) (u v : ℝ) (x : Word N)
    {δ τ : ℝ} (δp : 0<δ) (τp : 0<τ) :
    ∃ T⊆tagDomain M,
      countLow u v (Real.exp (-τ)) (physicalPrefix mn x)≤T.card ∧
      nativeDisjoint u v τ (originalWeights δ τ) T x := by
  let w := originalWeights δ τ
  obtain ⟨L,rank,apart,H⟩ :=
    actual_countLow_original_disjoint_witnesses u v (physicalPrefix mn x) δp τp
  let T := (L.map Witness.label).toFinset
  have nodup : (L.map Witness.label).Nodup := by
    apply List.pairwise_map.mpr
    exact apart.imp (fun h=>h.2.1)
  have mem_pre {a : Tag} (h : a∈T) : ∃ c∈L,c.label=a := by
    simpa only [T,List.mem_toFinset,List.mem_map] using h
  have cardT : T.card=L.length := by
    unfold T
    rw [List.toFinset_card_of_nodup nodup,List.length_map]
  refine ⟨T,?_,by rwa [cardT],?_⟩
  · intro a ha
    obtain ⟨c,hc,rfl⟩ := mem_pre ha
    exact witness_mem (H c hc).1 (H c hc).2.1
  · let c (a : Tag) (ha : a∈T) : Witness := Classical.choose (mem_pre ha)
    have chosen (a : Tag) (ha : a∈T) : c a ha∈L ∧ (c a ha).label=a :=
      Classical.choose_spec (mem_pre ha)
    let U (a : Tag) : Word N := if ha : a∈T then mask x (c a ha) else fun _=>false
    let R : Witness→Witness→Prop := fun a b=>Disjoint a.hull b.hull
    let symmR : Std.Symm R := ⟨fun _ _ h=>h.symm⟩
    have dl : L.Pairwise R := apart.imp (fun h=>h.1)
    refine ⟨U,?_,?_⟩
    · intro a ha
      have h := chosen a ha
      have hv := H (c a ha) h.1
      have ht := test_mask mn u v τ x w hv.2.1 hv.1
      rw [h.2] at ht
      simpa only [U,dite_eq_left ha] using
        (show below (mask x (c a ha)) (flip x) ∧ test u v τ w a (mask x (c a ha)) from
          ⟨mask_below x _,ht⟩)
    · intro a ha b hb ab
      simp only [U,dite_eq_left ha,dite_eq_left hb]
      have h := chosen a ha
      have k := chosen b hb
      have ne : c a ha≠c b hb := by
        intro q
        exact ab (h.2.symm.trans ((congrArg Witness.label q).trans k.2))
      exact mask_separated x (dl.forall h.1 k.1 ne)

/-- Pointwise certificate of the factorial count by actual simultaneous
disjoint-occurrence indicators on all r-subsets of the padded labels. -/
theorem native_count_pointwise {M N : ℕ} (mn : M≤N) (u v : ℝ) (x : Word N)
    {δ τ : ℝ} (δp : 0<δ) (τp : 0<τ) (r : ℕ) :
    ((countLow u v (Real.exp (-τ)) (physicalPrefix mn x)).choose r : ℝ) ≤
      ∑ S∈(tagDomain M).powersetCard r,
        indicator (nativeDisjoint u v τ (originalWeights δ τ) S x) := by
  let A (S : Finset Tag) := nativeDisjoint u v τ (originalWeights δ τ) S x
  obtain ⟨T,sub,rank,hT⟩ := actual_count_tags mn u v x δp τp
  have yes (S : Finset Tag) (hS : S∈T.powersetCard r) : indicator (A S)=1 := by
    have ok : A S := allOcc_subset ((mem_powersetCard.mp hS).1) hT
    simp [indicator,ok]
  calc
    _ ≤ (T.card.choose r : ℝ) := by exact_mod_cast Nat.choose_le_choose r rank
    _ = ∑ _S∈T.powersetCard r,(1:ℝ) := by simp [card_powersetCard]
    _ = ∑ S∈T.powersetCard r,indicator (A S) := sum_congr rfl (fun S hS=>(yes S hS).symm)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (powersetCard_mono sub) (by
      intro S _ _
      unfold A indicator
      split <;> norm_num)

/-- Exact factorial coefficient estimate, not an independence premise
on overlapping labels or on ordered eigenvalues. -/
theorem native_count_factorial_coefficient {M N : ℕ} (mn : M≤N)
    {γ u v δ τ : ℝ} (γ0 : 0≤γ) (γ1 : γ≤1) (h : -v≤u) (δp : 0<δ) (τp : 0<τ)
    (y : Word N) (r : ℕ) :
    ex (C186AK.kernel γ y) (fun x=>((countLow u v (Real.exp (-τ)) (physicalPrefix mn x)).choose r : ℝ)) ≤
      ∑ S∈(tagDomain M).powersetCard r,
        ∏ a∈S,nativeLabelProb γ u v τ y (originalWeights δ τ) a.1 a.2 := by
  let f (S : Finset Tag) (x : Word N) :=
    indicator (nativeDisjoint u v τ (originalWeights δ τ) S x)
  let P := (tagDomain M).powersetCard r
  calc
    _ ≤ ex (C186AK.kernel γ y) (fun x=>∑ S∈P,f S x) :=
      ex_mono (physical_channel_law γ0 γ1 y) (fun x=>native_count_pointwise mn u v x δp τp r)
    _ = ∑ S∈P,ex (C186AK.kernel γ y) (f S) := C186AK.mean_sum γ y P f
    _ ≤ _ := sum_le_sum (fun S _=>native_disjoint_label_product γ0 γ1 h τ y _ S)

end C186Factorial
