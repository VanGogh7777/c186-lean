module
public import C186AL.AffineFlags

@[expose] public section


/-! The finite §05 child-residual law, with exact child marginals and the
balanced protected submeasure on the actual merge. -/
noncomputable section
namespace C186AL
open Classical Finset C186F
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

variable {U : Type*} [Fintype U]
def protectedBy (p e : ℝ) (a : U→ℝ) (lo hi : U) : Prop :=
  ∀ x,e*endpoints p lo hi x≤a x

def residual (p τ : ℝ) (a : U→ℝ) (lo hi x : U) :=
  (a x-τ*endpoints p lo hi x)/(1-τ)

theorem residual_law {p τ e : ℝ} (p0 : 0≤p) (p1 : p≤1) (le : τ≤e) (l1 : τ<1)
    {a : U→ℝ} (ha : law a) {lo hi : U} (prot : protectedBy p e a lo hi) :
    law (residual p τ a lo hi) := by
  have hp := endpoints_law p0 p1 lo hi
  refine ⟨fun x=>div_nonneg (sub_nonneg.mpr ((mul_le_mul_of_nonneg_right le (hp.1 x)).trans (prot x)))
    (sub_nonneg.mpr l1.le),?_⟩
  simp only [residual,div_eq_mul_inv,←sum_mul,sum_sub_distrib,←mul_sum,ha.2,hp.2,mul_one]
  rw [←div_eq_mul_inv]
  exact div_self (sub_ne_zero.mpr l1.ne')

theorem residual_split (p τ : ℝ) (l1 : τ<1) (a : U→ℝ) (lo hi : U) :
    mix τ (residual p τ a lo hi) (endpoints p lo hi)=a := by
  funext x
  unfold mix residual
  field_simp [sub_ne_zero.mpr l1.ne']
  ring

section Node
variable {F J : Type*} [Field F] [Fintype F] [Fintype J] [DecidableEq J]
variable {T : J→Type*} [∀ j,Fintype (T j)]

def assign (lo hi : ∀ j,T j) (flags : J→Bool) (j : J) : T j :=
  if flags j then hi j else lo j

def merge (M : Finset F) (arg : J→F) (τ : ℝ) (a : ∀ j,T j→ℝ) (lo hi : ∀ j,T j) :
    (∀ j,T j)→ℝ :=
  mix τ (independent (fun j=>residual (flagRate M) τ (a j) (lo j) (hi j)))
    (push (assign lo hi) (affineLaw M arg))

theorem merge_law (M : Finset F) (arg : J→F) {τ : ℝ} (l0 : 0≤τ) (l1 : τ<1)
    {a : ∀ j,T j→ℝ} (ha : ∀ j,law (a j)) {lo hi : ∀ j,T j}
    (prot : ∀ j,protectedBy (flagRate M) τ (a j) (lo j) (hi j)) :
    law (merge M arg τ a lo hi) :=
  mix_law l0 l1.le (independent_law _ (fun j =>
    residual_law (rate_unit M).1 (rate_unit M).2 le_rfl l1 (ha j) (prot j)))
    (push_law _ (affine_law M arg))

theorem merge_protected (M : Finset F) (arg : J→F) {τ : ℝ} (l0 : 0≤τ) (l1 : τ<1)
    {a : ∀ j,T j→ℝ} (ha : ∀ j,law (a j)) {lo hi : ∀ j,T j}
    (prot : ∀ j,protectedBy (flagRate M) τ (a j) (lo j) (hi j)) :
    protectedBy (flagRate M) (τ/(Fintype.card F:ℝ)) (merge M arg τ a lo hi) lo hi := by
  intro x
  let A := push (assign lo hi) (affineLaw M arg)
  have ap : (1/(Fintype.card F:ℝ))*endpoints (flagRate M) lo hi x≤ A x := by
    change _≤ex (affineLaw M arg) (fun flags=>atom (assign lo hi flags) x)
    calc
      _=ex (endpoints (flagRate M) (fun _ : J=>false) (fun _=>true))
          (fun flags=>(1/(Fintype.card F:ℝ))*atom (assign lo hi flags) x) := by
        rw [ex_mul,endpoint_ex]
        have e0 : assign lo hi (fun _=>false)=lo := by funext j;simp [assign]
        have e1 : assign lo hi (fun _=>true)=hi := by funext j;simp [assign]
        rw [e0,e1];rfl
      _≤_ := sum_le_sum fun flags _=>by
        have b := mul_le_mul_of_nonneg_right (affine_protected M arg flags)
          (atom_nonneg (assign lo hi flags) x)
        convert b using 1;ring
  have nn := (independent_law _
    (fun j=>residual_law (rate_unit M).1 (rate_unit M).2 le_rfl l1 (ha j) (prot j))).1 x
  calc
    _=τ*((1/(Fintype.card F:ℝ))*endpoints (flagRate M) lo hi x) := by ring
    _≤τ*A x := mul_le_mul_of_nonneg_left ap l0
    _≤_ := by unfold merge mix;change τ*A x≤(1-τ)*_+τ*A x
              linarith only [mul_nonneg (sub_nonneg.mpr l1.le) nn]

theorem merge_child (M : Finset F) (arg : J→F) {τ : ℝ} (l1 : τ<1)
    {a : ∀ j,T j→ℝ} (ha : ∀ j,law (a j)) {lo hi : ∀ j,T j}
    (prot : ∀ j,protectedBy (flagRate M) τ (a j) (lo j) (hi j))
    (j : J) (g : T j→ℝ) :
    ex (merge M arg τ a lo hi) (fun x=>g (x j))=ex (a j) g := by
  unfold merge
  rw [ex_mix,independent_marginal _ (fun i=>residual_law
    (rate_unit M).1 (rate_unit M).2 le_rfl l1 (ha i) (prot i)),
    push_ex]
  change (1-τ)*ex (residual (flagRate M) τ (a j) (lo j) (hi j)) g+
    τ*ex (affineLaw M arg) (fun flags=>(fun b=>g (if b then hi j else lo j)) (flags j))=_
  let h (b : Bool) := g (if b then hi j else lo j)
  rw [show (fun flags : J→Bool=>(fun b=>g (if b then hi j else lo j)) (flags j))=(fun flags=>h (flags j)) from rfl,
    affine_one M arg j h]
  conv_rhs => rw [←residual_split (flagRate M) τ l1 (a j) (lo j) (hi j),ex_mix,endpoint_ex]
  simp [h]

end Node

theorem transfer_protection {p τ e : ℝ} (p0 : 0≤p) (p1 : p≤1) (le : τ≤e)
    {a : U→ℝ} {lo hi : U} (h : protectedBy p e a lo hi) :
    protectedBy p τ a lo hi := fun x =>
  (mul_le_mul_of_nonneg_right le ((endpoints_law p0 p1 lo hi).1 x)).trans (h x)

theorem protected_all_on {p e : ℝ} {a : U→ℝ} {lo hi : U} (hne : hi≠lo)
    (h : protectedBy p e a lo hi) : e*p≤a hi := by
  have H := h hi
  simpa [endpoints,mix,atom,hne] using H

end C186AL
