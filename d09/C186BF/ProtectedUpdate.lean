module
public import C186BE.HalfLine

@[expose] public section


/-! A finite actual packet node has a common diagonal component with
the independent-child proposal, obtained directly from the protected
residuals defining the original affine merge. -/
namespace C186BF
open Finset C186AR C186AS C186AL C186F
open scoped Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxHeartbeats 1000000

structure Update (X : Type*) [Fintype X] (out : X→ℝ) (cap : ℝ) where
  proposal : X→ℝ
  proposalLaw : law proposal
  joint : X→X→ℝ
  nonnegative : ∀ x y,0≤joint x y
  leftLaw : ∀ x, (∑ y,joint x y)=proposal x
  rightLaw : ∀ y, (∑ x,joint x y)=out y
  change_bound : ∑ x,∑ y, (if x=y then 0 else joint x y)≤cap

def commonCoupling {X : Type*} [Fintype X]
    {P Q A : X→ℝ} (hP : law P) (hQ : law Q) (ap : ∀ x,0≤A x)
    (pa : ∀ x,A x≤P x) (qa : ∀ x,A x≤Q x)
    {c cap : ℝ} (tot : ∑ x,A x=c) (c1 : c<1) (loss : 1-c≤cap) :
    Update X Q cap := by
  let μ := fun x y=>(if x=y then A x else 0)+(P x-A x)*(Q y-A y)/(1-c)
  have gp : ∑ x,(P x-A x)=1-c := by rw [sum_sub_distrib,hP.2,tot]
  have gq : ∑ x,(Q x-A x)=1-c := by rw [sum_sub_distrib,hQ.2,tot]
  have res (x y : X) : 0≤(P x-A x)*(Q y-A y)/(1-c) :=
    div_nonneg (mul_nonneg (sub_nonneg.mpr (pa x)) (sub_nonneg.mpr (qa y))) (sub_nonneg.mpr c1.le)
  refine ⟨P,hP,μ,?_,?_,?_,?_⟩
  · intro x y
    exact add_nonneg (by split <;> simp [ap]) (res x y)
  · intro x
    have s : ∑ y,(if x=y then A x else 0)=A x := by
      rw [Finset.sum_eq_single x]
      · simp
      · intro y _ e
        simp [Ne.symm e]
      · simp
    simp only [μ,sum_add_distrib,←sum_div,←mul_sum,gq,s]
    rw [mul_div_cancel_right₀ _ (sub_ne_zero.mpr c1.ne')]
    ring
  · intro y
    have s : ∑ x,(if x=y then A x else 0)=A y := by
      rw [Finset.sum_eq_single y]
      · simp
      · intro x _ e
        simp [e]
      · simp
    simp only [μ,sum_add_distrib,←sum_div,←sum_mul,gp,s]
    rw [mul_comm (1-c),mul_div_cancel_right₀ _ (sub_ne_zero.mpr c1.ne')]
    ring
  · apply le_trans _ loss
    calc
      _≤∑ x,∑ y,(P x-A x)*(Q y-A y)/(1-c) := by
        apply sum_le_sum fun x _=>sum_le_sum fun y _=>?_
        by_cases e : x=y
        · simpa only [e,ite_true] using res x y
        · simp [μ,e]
      _=1-c := by
        simp only [←sum_div,←mul_sum,gq,mul_div_cancel_right₀ _ (sub_ne_zero.mpr c1.ne'),gp]

def identityUpdate {X : Type*} [Fintype X] {Q : X→ℝ} (good : law Q) :
    Update X Q 0 := by
  refine ⟨Q,good,(fun x y=>if x=y then Q x else 0),?_,?_,?_,?_⟩
  · intro x y
    split <;> simp [good.1]
  · intro x
    simp
  · intro y
    simp
  · have h (x y : X) : (if x=y then 0 else if x=y then Q x else 0)=0 := by
      split <;> simp_all
    simp only [h,sum_const_zero,le_refl]

theorem bernoulli_loss {τ : ℝ} (p : 0≤τ) (q : τ≤1) (n : ℕ) :
    1-(1-τ)^n≤(n:ℝ)*τ := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have w : (1-τ)^n≤1 := pow_le_one₀ (sub_nonneg.mpr q) (by linarith)
    rw [pow_succ,Nat.cast_succ]
    have t := mul_le_mul_of_nonneg_right w p
    nlinarith only [ih,t]

/-- Exact original packet node. The proposal law is the independent
product of the actual children. The target is the actual affine
merge, not a surrogate product or a law selected for a budget. -/
def protectedNode {p b η : ℝ} {m : ℕ} (b0 : 0<b) (b1 : b<1) (η0 : 0≤η)
    (d : NodeData p m) (C : Fin (m+1)→Active p) :
    letI := (joinActual b0 b1 η0 d C).finite
    Update (joinActual b0 b1 η0 d C).Word (joinActual b0 b1 η0 d C).lawFun
      (b*(1+(d.length:ℝ))^(-η)) := by
  letI : Field d.K := d.field
  letI : Fintype d.K := d.finite
  letI (j : Fin (m+1)) : Fintype (C j).Word := (C j).finite
  let τ := chosenWeight b η d C
  let lo := fun j=>(C j).zeroWord
  let hi := fun j=>(C j).oneWord
  let A := fun j=>(C j).lawFun
  let R := fun j=>residual (flagRate d.selection) τ (A j) (lo j) (hi j)
  let P := independent A
  let Q := merge d.selection d.sites τ A lo hi
  let F := independent R
  let c := (1-τ)^(m+1)
  have l := chosenWeight_range b0 b1 η0 d C
  have rt := rate_unit d.selection
  have H (j : Fin (m+1)) : protectedBy (flagRate d.selection) τ (A j) (lo j) (hi j) := by
    apply transfer_protection rt.1 rt.2 (chosenWeight_child b η d C j)
    rw [d.ratio]
    exact (C j).protected_mass
  have rLaw (j : Fin (m+1)) : law (R j) := residual_law rt.1 rt.2 le_rfl l.2 (C j).goodLaw (H j)
  have fLaw : law F := independent_law R rLaw
  have pLaw : law P := independent_law A (fun j=>(C j).goodLaw)
  have qLaw : law Q := merge_law d.selection d.sites l.1.le l.2 (fun j=>(C j).goodLaw) H
  have c0 : 0≤c := pow_nonneg (sub_nonneg.mpr l.2.le) _
  have ch : c≤1-τ := by
    unfold c
    rw [pow_succ]
    exact (mul_le_mul_of_nonneg_right (pow_le_one₀ (sub_nonneg.mpr l.2.le) (by linarith [l.1]))
      (sub_nonneg.mpr l.2.le)).trans_eq (one_mul _)
  have C1 : c<1 := ch.trans_lt (by linarith [l.1])
  have pc (x : ∀ j,(C j).Word) : c*F x≤P x := by
    have one (j : Fin (m+1)) : (1-τ)*R j (x j)≤A j (x j) := by
      have y := congrFun (residual_split (flagRate d.selection) τ l.2 (A j) (lo j) (hi j)) (x j)
      change (1-τ)*R j (x j)+τ*endpoints (flagRate d.selection) (lo j) (hi j) (x j)=_ at y
      have h := mul_nonneg l.1.le ((endpoints_law rt.1 rt.2 (lo j) (hi j)).1 (x j))
      linarith only [h,y]
    change c*(∏ j,R j (x j))≤∏ j,A j (x j)
    have z := Finset.prod_le_prod₀ (s:=Finset.univ)
      (fun j _=>mul_nonneg (sub_nonneg.mpr l.2.le) ((rLaw j).1 (x j)))
      (fun j _=>one j)
    rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin] at z
    exact z
  have qc (x : ∀ j,(C j).Word) : c*F x≤Q x := by
    have np := (push_law (assign lo hi) (affine_law d.selection d.sites)).1
    have h := mul_nonneg l.1.le (np x)
    change c*F x≤(1-τ)*F x+τ*push (assign lo hi) (affineLaw d.selection d.sites) x
    exact (mul_le_mul_of_nonneg_right ch (fLaw.1 x)).trans (le_add_of_nonneg_right h)
  have budget : 1-c≤b*(1+(d.length:ℝ))^(-η) := by
    apply (bernoulli_loss l.1.le l.2.le (m+1)).trans
    have lc : τ≤updateCap b η d.length m := min_le_right _ _
    have t : (0:ℝ)<(m:ℝ)+2 := by positivity
    have y := (le_div_iff₀ t).mp lc
    rw [Nat.cast_succ]
    nlinarith only [y,l.1]
  change Update (∀ j,(C j).Word) Q _
  apply commonCoupling pLaw qLaw (A:=fun x=>c*F x)
    (fun x=>mul_nonneg c0 (fLaw.1 x)) pc qc _ C1 budget
  rw [←mul_sum,fLaw.2,mul_one]

/-- The source really is the child product, and each true output
coordinate keeps the full original child law. -/
theorem protected_node_child_marginal {p b η : ℝ} {m : ℕ} (b0 : 0<b) (b1 : b<1) (η0 : 0≤η)
    (d : NodeData p m) (C : Fin (m+1)→Active p) (j : Fin (m+1)) (f : (C j).Word→ℝ) :
    letI := (joinActual b0 b1 η0 d C).finite
    letI := (C j).finite
    let U := protectedNode b0 b1 η0 d C
    ex U.proposal (fun x=>f (x j))=ex (C j).lawFun f ∧
      ex (joinActual b0 b1 η0 d C).lawFun (fun x=>f (x j))=ex (C j).lawFun f := by
  letI : Field d.K := d.field
  letI : Fintype d.K := d.finite
  letI (j : Fin (m+1)) : Fintype (C j).Word := (C j).finite
  let τ := chosenWeight b η d C
  let lo := fun j=>(C j).zeroWord
  let hi := fun j=>(C j).oneWord
  let P := fun j=>(C j).lawFun
  have t := chosenWeight_range b0 b1 η0 d C
  have H (i : Fin (m+1)) : protectedBy (flagRate d.selection) τ (P i) (lo i) (hi i) := by
    apply transfer_protection (rate_unit d.selection).1 (rate_unit d.selection).2
      (chosenWeight_child b η d C i)
    rw [d.ratio]
    exact (C i).protected_mass
  exact ⟨independent_marginal P (fun i=>(C i).goodLaw) j f,
    merge_child d.selection d.sites t.2 (fun i=>(C i).goodLaw) H j f⟩

def packetCap {p : ℝ} (b η : ℝ) (T : PacketTree p) : ℝ :=
  match T with
  | .leaf=>0
  | .node _ d _=>b*(1+(d.length:ℝ))^(-η)

def treeUpdate {p b η : ℝ} (p0 : 0≤p) (p1 : p≤1) (b0 : 0<b) (b1 : b<1) (η0 : 0≤η)
    (T : PacketTree p) :
    let A := evaluate p0 p1 b0 b1 η0 T
    letI := A.finite
    Update A.Word A.lawFun (packetCap b η T) := by
  cases T with
  | leaf =>
    exact @identityUpdate (bareLeaf p p0 p1).Word (bareLeaf p p0 p1).finite _ (bareLeaf p p0 p1).goodLaw
  | node m d cs => exact protectedNode b0 b1 η0 d (fun j=>evaluate p0 p1 b0 b1 η0 (cs j))

end
end C186BF
