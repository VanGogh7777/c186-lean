module
public import C186Factorial.Count
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Nat.Factorial.Basic

@[expose] public section

/-! Actual conditional spectral factorial and tail bounds for the
original labels. This stops before any annealed layer calculation. -/
noncomputable section
namespace C186Factorial
open Classical Finset C186F C186AL C186AO C186Pivot C186Intensity
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2350000
set_option linter.unusedSimpArgs false

private def elSym {α : Type*} (s : Finset α) (p : α→ℝ) (r : ℕ) : ℝ :=
  ∑ a∈s.powersetCard r,∏ j∈a,p j

private theorem elSym_step {α : Type*} (s : Finset α) (p : α→ℝ)
    (pp : ∀ a∈s,0≤p a) (r : ℕ) :
    ((r+1:ℕ):ℝ)*elSym s p (r+1) ≤ (∑ a∈s,p a)*elSym s p r := by
  let D : Finset (Σ _ : Finset α,α) := (s.powersetCard (r+1)).sigma (fun u=>u)
  let I (x : Σ _ : Finset α,α) : α×Finset α := (x.2,x.1.erase x.2)
  let F (x : α×Finset α) : ℝ := p x.1 * (∏ j∈x.2,p j)
  have one (x : Σ _ : Finset α,α) (hx : x∈D) :
      F (I x)=∏ a∈x.1,p a := mul_prod_erase _ _ (mem_sigma.mp hx).2
  have hi : Set.InjOn I D := by
    rintro ⟨a,i⟩ ha ⟨b,j⟩ hb eq
    have im := (mem_sigma.mp ha).2
    have jm := (mem_sigma.mp hb).2
    change i ∈ a at im
    change j ∈ b at jm
    have eu : i=j := congrArg Prod.fst eq
    subst j
    have hv : a.erase i=b.erase i := congrArg Prod.snd eq
    have z : a=b := by rw [←insert_erase im,hv,insert_erase jm]
    subst b
    rfl
  have sub : D.image I⊆s×ˢ(s.powersetCard r) := by
    intro a ha
    obtain ⟨z,hz,rfl⟩ := mem_image.mp ha
    obtain ⟨st,mi⟩ := mem_sigma.mp hz
    obtain ⟨ss,sc⟩ := mem_powersetCard.mp st
    refine mem_product.mpr ⟨ss mi,mem_powersetCard.mpr ⟨(erase_subset _ _).trans ss,?_⟩⟩
    rw [card_erase_of_mem mi,sc,Nat.add_sub_cancel]
  have aa (a : Finset α) (ha : a∈s.powersetCard (r+1)) :
      (∑ _i∈a,∏ j∈a,p j)=((r+1:ℕ):ℝ)*(∏ j∈a,p j) := by
    simp [(mem_powersetCard.mp ha).2,nsmul_eq_mul]
  calc
    _ = ∑ z∈D,∏ a∈z.1,p a := by
      unfold D elSym
      rw [sum_sigma,Finset.mul_sum]
      exact sum_congr rfl (fun a ha=>(aa a ha).symm)
    _ = ∑ z∈D,F (I z) := sum_congr rfl (fun z hz=>(one z hz).symm)
    _ = ∑ z∈D.image I,F z := (sum_image hi).symm
    _ ≤ ∑ z∈s×ˢ(s.powersetCard r),F z := by
      refine sum_le_sum_of_subset_of_nonneg sub ?_
      intro z hz _
      obtain ⟨az,bz⟩ := mem_product.mp hz
      exact mul_nonneg (pp _ az) (prod_nonneg fun j hj=>pp _ ((mem_powersetCard.mp bz).1 hj))
    _ = _ := by
      rw [sum_product]
      simp only [F,elSym,Finset.mul_sum,Finset.sum_mul]
      exact sum_comm

private theorem elSym_factorial {α : Type*} (s : Finset α) (p : α→ℝ)
    (pp : ∀ a∈s,0≤p a) (r : ℕ) :
    (Nat.factorial r:ℝ)*elSym s p r ≤ (∑ a∈s,p a)^r := by
  induction r with
  | zero => simp [elSym]
  | succ r ih =>
      calc
        _ = (Nat.factorial r:ℝ)*((((r+1:ℕ):ℝ))*elSym s p (r+1)) := by
          rw [Nat.factorial_succ,Nat.cast_mul]
          ring
        _ ≤ (Nat.factorial r:ℝ)*((∑ a∈s,p a)*elSym s p r) :=
          mul_le_mul_of_nonneg_left (elSym_step s p pp r) (by positivity)
        _ = (∑ a∈s,p a)*((Nat.factorial r:ℝ)*elSym s p r) := by ring
        _ ≤ (∑ a∈s,p a)*(∑ a∈s,p a)^r :=
          mul_le_mul_of_nonneg_left ih (sum_nonneg pp)
        _ = _ := by rw [pow_succ,mul_comm]

/-- The physical readout law on the complete original three-bin label. -/
def completedLabelProb {N : ℕ} (γ u v τ : ℝ) (y : Word N) (w : ℕ→ℝ)
    (a : Tag) (fit : a.1*2^a.2+3*2^a.2≤N) : ℝ :=
  ex (C186AK.kernel γ (view fit y)) (fun z=>indicator
    (∃ (row : Bool) (e : Fin (3*2^a.2)),
      w a.2 < bandMass (diagonal u v z) (Real.exp (-τ)) 0 (3*2^a.2) a.2 row e.val))

theorem completedLabelProb_eq {N : ℕ} {γ : ℝ} (γ0 : 0≤γ) (γ1 : γ≤1)
    (u v τ : ℝ) (y : Word N) (w : ℕ→ℝ) (a : Tag)
    (fit : a.1*2^a.2+3*2^a.2≤N) :
    nativeLabelProb γ u v τ y w a.1 a.2 = completedLabelProb γ u v τ y w a fit := by
  unfold nativeLabelProb completedLabelProb
  rw [←view_expect fit γ0 γ1 y]
  apply congrArg (ex (C186AK.kernel γ y))
  funext x
  unfold indicator
  exact if_congr (label_view x u v _ w a.1 a.2 fit) rfl rfl

/-- Summed true marginals on the complete original three-bin domain,
with the geometry fit used in each exact native channel restriction. -/
def nativeLabelSum (M : ℕ) {N : ℕ}
    (fit : ∀ a∈tagDomain M,a.1*2^a.2+3*2^a.2≤N)
    (γ u v δ τ : ℝ) (y : Word N) : ℝ :=
  ∑ a∈(tagDomain M).attach,
    completedLabelProb γ u v τ y (originalWeights δ τ) a.val (fit a.val a.property)

/-- The §03B/§04B actual conditional factorial count, for the full
padded label domain and arbitrary finite r. The fit is purely the
geometry of the supplied same native observed and latent coordinates. -/
theorem native_conditional_factorial {M N : ℕ} (mn : M≤N)
    (fit : ∀ a∈tagDomain M,a.1*2^a.2+3*2^a.2≤N)
    {γ u v δ τ : ℝ} (γ0 : 0≤γ) (γ1 : γ≤1) (h : -v≤u) (δp : 0<δ) (τp : 0<τ)
    (y : Word N) (r : ℕ) :
    ex (C186AK.kernel γ y) (fun x=>((countLow u v (Real.exp (-τ)) (physicalPrefix mn x)).choose r : ℝ)) ≤
      nativeLabelSum M fit γ u v δ τ y ^ r / (Nat.factorial r : ℝ) := by
  let p (a : Tag) := nativeLabelProb γ u v τ y (originalWeights δ τ) a.1 a.2
  have ne (a : Tag) (_ : a∈tagDomain M) : 0≤p a := by
    unfold p
    rw [←label_probability]
    exact prob_nonneg _ (heads_nonneg _ γ0 γ1 _) (heads_le_one _ γ0 γ1 _) _
  apply (native_count_factorial_coefficient mn γ0 γ1 h δp τp y r).trans
  have hf := elSym_factorial (tagDomain M) p ne r
  have factp : 0 < (Nat.factorial r : ℝ) := by exact_mod_cast Nat.factorial_pos r
  have value : ∑ a∈tagDomain M,p a=nativeLabelSum M fit γ u v δ τ y := by
    calc
      _ = ∑ a∈(tagDomain M).attach,p a.val := (sum_attach _ p).symm
      _ = _ := sum_congr rfl (fun a _=>completedLabelProb_eq γ0 γ1 u v τ y _ _ _)
  apply (le_div_iff₀ factp).mpr
  rw [←value,mul_comm]
  exact hf

/-- The corresponding actual conditional upper tail; the trivial
probability cap is exact and does not use the middle intensity. -/
theorem native_conditional_tail {M N : ℕ} (mn : M≤N)
    (fit : ∀ a∈tagDomain M,a.1*2^a.2+3*2^a.2≤N)
    {γ u v δ τ : ℝ} (γ0 : 0≤γ) (γ1 : γ≤1) (h : -v≤u) (δp : 0<δ) (τp : 0<τ)
    (y : Word N) (r : ℕ) :
    ex (C186AK.kernel γ y) (fun x=>indicator (r≤countLow u v (Real.exp (-τ)) (physicalPrefix mn x))) ≤
       min 1 (nativeLabelSum M fit γ u v δ τ y ^ r / (Nat.factorial r : ℝ)) := by
  have lh := physical_channel_law γ0 γ1 y
  apply le_min
  · rw [←ex_const lh 1]
    apply ex_mono lh
    intro x
    unfold indicator
    split <;> norm_num
  · refine (ex_mono lh (f:=fun x=>indicator (r≤countLow u v (Real.exp (-τ)) (physicalPrefix mn x)))
        (g:=fun x=>((countLow u v (Real.exp (-τ)) (physicalPrefix mn x)).choose r : ℝ)) ?_).trans
        (native_conditional_factorial mn fit γ0 γ1 h δp τp y r)
    intro x
    unfold indicator
    split_ifs with yes
    · exact_mod_cast (by simpa using Nat.choose_le_choose r yes)
    · exact Nat.cast_nonneg _

end C186Factorial
