module
public import C186AK.QuarticAlgebra
public import C186AJ.Noise

@[expose] public section

/-! Same actual independent keep-or-fair-replace site law as B80, now
for the quartic detector in §08B rather than an erasure spectral limit. -/
noncomputable section
namespace C186AK
open Finset C186AJ
open scoped symmDiff
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
variable {D : Type*} [Fintype D] [DecidableEq D]

def kernel (ρ : ℝ) (x y : D→Bool) := ∏ i,weight ρ (x i) (y i)
def mean (ρ : ℝ) (x : D→Bool) (g : (D→Bool)→ℝ) := ∑ y,kernel ρ x y * g y
def reference (g : (D→Bool)→ℝ) := mean 0 (fun _ => false) g

theorem keep_replace (ρ : ℝ) (x y : Bool) :
    weight ρ x y=ρ*(if x=y then 1 else 0)+(1-ρ)/2 := by
  cases x <;> cases y <;> norm_num [weight,lowProb] <;> ring

theorem site_spin (ρ : ℝ) (x : Bool) : (∑ y : Bool,weight ρ x y*spin y)=ρ*spin x := by
  cases x <;> simp [weight,lowProb,spin] <;> ring

theorem kernel_nonneg {ρ : ℝ} (h0 : 0≤ρ) (h1 : ρ≤1) (x y : D→Bool) : 0≤kernel ρ x y :=
  Finset.prod_nonneg (fun i _ => (site_law h0 h1 (x i)).1 (y i))

theorem kernel_total {ρ : ℝ} (h0 : 0≤ρ) (h1 : ρ≤1) (x : D→Bool) : (∑ y,kernel ρ x y)=1 := by
  unfold kernel
  rw [←Fintype.prod_sum]
  simp only [fun i => (site_law h0 h1 (x i)).2,Finset.prod_const_one]

theorem mean_const {ρ : ℝ} (h0 : 0≤ρ) (h1 : ρ≤1) (x : D→Bool) (c : ℝ) :
    mean ρ x (fun _ => c)=c := by
  rw [mean,←Finset.sum_mul,kernel_total h0 h1,one_mul]

theorem mean_add (ρ : ℝ) (x : D→Bool) (f g : (D→Bool)→ℝ) :
    mean ρ x (fun y => f y+g y)=mean ρ x f+mean ρ x g := by
  simp only [mean,mul_add,Finset.sum_add_distrib]

theorem mean_sub (ρ : ℝ) (x : D→Bool) (f g : (D→Bool)→ℝ) :
    mean ρ x (fun y => f y-g y)=mean ρ x f-mean ρ x g := by
  simp only [mean,mul_sub,Finset.sum_sub_distrib]

theorem mean_scale (ρ : ℝ) (x : D→Bool) (f : (D→Bool)→ℝ) (c : ℝ) :
    mean ρ x (fun y => c*f y)=c*mean ρ x f := by
  simp only [mean,Finset.mul_sum]
  apply Finset.sum_congr rfl;intro i _;ring

theorem mean_sum {J : Type*} (ρ : ℝ) (x : D→Bool) (S : Finset J) (f : J→(D→Bool)→ℝ) :
    mean ρ x (fun y => ∑ i∈S,f i y)=∑ i∈S,mean ρ x (f i) := by
  simp only [mean,Finset.mul_sum];exact Finset.sum_comm

theorem mean_mono {ρ : ℝ} (h0 : 0≤ρ) (h1 : ρ≤1) (x : D→Bool) {f g : (D→Bool)→ℝ}
    (h : ∀ y,f y≤g y) : mean ρ x f≤mean ρ x g :=
  Finset.sum_le_sum (fun y _ => mul_le_mul_of_nonneg_left (h y) (kernel_nonneg h0 h1 x y))

theorem walsh_prod (s : Finset D) (x : D→Bool) :
    walsh s x = ∏ i,if i∈s then spin (x i) else 1 := by
  rw [Finset.prod_ite,Finset.prod_const_one,mul_one]
  congr 1
  ext i;simp

theorem mean_walsh {ρ : ℝ} (h0 : 0≤ρ) (h1 : ρ≤1) (x : D→Bool) (s : Finset D) :
    mean ρ x (walsh s)=ρ^s.card*walsh s x := by
  unfold mean
  have hs (y : D→Bool) : kernel ρ x y*walsh s y =
      ∏ i, weight ρ (x i) (y i)*(if i∈s then spin (y i) else 1) := by
    rw [kernel,walsh_prod,Finset.prod_mul_distrib]
  simp_rw [hs]
  let f (i : D) (b : Bool) : ℝ := weight ρ (x i) b*(if i∈s then spin b else 1)
  change (∑ y : D→Bool,∏ i : D,f i (y i))=_
  rw [←Fintype.prod_sum f]
  dsimp only [f]
  have e (i : D) : (∑ y : Bool, weight ρ (x i) y * (if i∈s then spin y else 1))=
      if i∈s then ρ*spin (x i) else 1 := by
    by_cases h : i∈s
    · simpa [h] using site_spin ρ (x i)
    · simpa [h] using (site_law h0 h1 (x i)).2
  simp only [e,Finset.prod_ite,Finset.prod_const_one,mul_one,Finset.prod_mul_distrib,Finset.prod_const]
  have S : (Finset.univ : Finset D).filter (fun i => i∈s)=s := by ext i;simp
  rw [S]
  exact rfl

theorem mean_layer {ρ : ℝ} (h0 : 0≤ρ) (h1 : ρ≤1) (x : D→Bool) (s : Finset D) (k : ℕ) :
    mean ρ x (layer s k)=ρ^k*layer s k x := by
  unfold layer
  rw [mean_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl;intro t ht
  rw [mean_walsh h0 h1, (Finset.mem_powersetCard.mp ht).2]

theorem adjusted_mean {ρ : ℝ} (h0 : 0≤ρ) (h1 : ρ≤1) (s : Finset D) (x : D→Bool) :
    mean ρ x (adjusted s ρ)=ρ^4*quartic s x := by
  unfold adjusted quartic
  rw [mean_add,mean_scale,mean_scale,mean_layer h0 h1,mean_layer h0 h1];ring

omit [Fintype D] in
theorem walsh_abs (s : Finset D) (x : D→Bool) : |walsh s x|=1 := by
  unfold walsh
  rw [Finset.abs_prod];simp [spin_abs]

theorem reference_walsh (s : Finset D) :
    reference (walsh s)=if s=∅ then 1 else 0 := by
  unfold reference
  rw [mean_walsh (by norm_num) (by norm_num)]
  by_cases h : s=∅
  · simp [h,walsh]
  · simp [h,(Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr h))]

omit [Fintype D] in
theorem walsh_symm (s t : Finset D) (x : D→Bool) :
    walsh s x*walsh t x=walsh (s ∆ t) x := by
  have h (a : Finset D) (sub : a⊆s∪t) :
      walsh a x=∏ i∈s∪t,if i∈a then spin (x i) else 1 := by
    calc
      _=∏ i∈a,if i∈a then spin (x i) else 1 := by
        apply Finset.prod_congr rfl;intro i hi;simp [hi]
      _=_ := Finset.prod_subset sub (fun i _ hi => by simp [hi])
  rw [h s Finset.subset_union_left,h t Finset.subset_union_right,h _ Finset.symmDiff_subset_union,
    ←Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl;intro i _
  by_cases ha : i∈s <;> by_cases hb : i∈t <;>
    simp [Finset.mem_symmDiff,ha,hb,←pow_two,spin_sq]

theorem orthogonal (s t : Finset D) :
    reference (fun x => walsh s x*walsh t x)=if s=t then 1 else 0 := by
  simp_rw [walsh_symm];rw [reference_walsh]
  have h : s ∆ t=∅ ↔ s=t := symmDiff_eq_bot
  by_cases eq : s=t
  · simp [eq]
  · simp [eq,not_congr h |>.mpr eq]

theorem reference_layers (s : Finset D) (k l : ℕ) :
    reference (fun x => layer s k x*layer s l x)=
      if k=l then ((s.card.choose k : ℕ):ℝ) else 0 := by
  unfold layer reference
  simp_rw [Finset.sum_mul,Finset.mul_sum,mean_sum]
  change (∑ a∈s.powersetCard k,∑ b∈s.powersetCard l,
    reference (fun x => walsh a x*walsh b x))=_
  simp only [orthogonal]
  by_cases eq : k=l
  · subst l
    have h (a : Finset D) (ha : a∈s.powersetCard k) :
        (∑ b∈s.powersetCard k,if a=b then (1:ℝ) else 0)=1 := by
      rw [Finset.sum_eq_single_of_mem a ha]
      · simp
      · intro b _ hn;simp [Ne.symm hn]
    rw [ite_eq_left rfl]
    calc
      _ = ∑ a∈s.powersetCard k,(1:ℝ) := Finset.sum_congr rfl h
      _ = _ := by simp [Finset.card_powersetCard]
  · rw [ite_eq_right eq]
    apply Finset.sum_eq_zero;intro a ha
    apply Finset.sum_eq_zero;intro b hb
    have h : a≠b := by
      intro h;apply eq
      rw [←(Finset.mem_powersetCard.mp ha).2,h,(Finset.mem_powersetCard.mp hb).2]
    simp [h]

theorem adjusted_reference_power (s : Finset D) (ρ : ℝ) :
    reference (fun x => adjusted s ρ x^2)=
      (ρ^2*pairCoeff s.card)^2*(s.card.choose 2:ℝ)+
      (quadCoeff s.card)^2*(s.card.choose 4:ℝ) := by
  let a := ρ^2*pairCoeff s.card
  let b := quadCoeff s.card
  have h (x : D→Bool) : adjusted s ρ x^2 =
      a^2*(layer s 2 x*layer s 2 x)+
       (2*a*b*(layer s 2 x*layer s 4 x)+b^2*(layer s 4 x*layer s 4 x)) := by
    unfold adjusted a b;ring
  simp_rw [h,reference,mean_add,mean_scale]
  change a^2*reference (fun x => layer s 2 x*layer s 2 x)+
    (2*a*b*reference (fun x => layer s 2 x*layer s 4 x)+b^2*reference (fun x => layer s 4 x*layer s 4 x))=_
  simp [reference_layers,a,b]

end C186AK
