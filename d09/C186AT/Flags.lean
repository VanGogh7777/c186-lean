module
public import C186AS.Tape

@[expose] public section


/-! Distinct leaves of the actual evaluated recursive final-root law
are pairwise Bernoulli; this does not assert independence of three flags. -/
namespace C186AT
open Finset Set MeasureTheory ProbabilityTheory C186F C186AL C186AQ C186AR C186AS
open scoped Classical ENNReal C186AR C186AS
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000

def bmean (p : ℝ) (g : Bool → ℝ) : ℝ := (1-p)*g false+p*g true

theorem slope_factor {I : Type*} [Fintype I] [DecidableEq I] {X : I → Type*} [∀ i,Fintype (X i)]
    (p : ∀ i,X i → ℝ) (hp : ∀ i,C186F.law (p i)) {i j : I} (ij : i≠j)
    (f : X i → ℝ) (g : X j → ℝ) :
    ex (independent p) (fun w=>f (w i)*g (w j))=ex (p i) f*ex (p j) g := by
  let F (k : I) (x : X k) : ℝ :=
    if e : k=i then f (cast (congrArg X e) x)
    else if e : k=j then g (cast (congrArg X e) x)
    else 1
  have P (h : I → ℝ) (hi : ∀ k,k≠i → k≠j → h k=1) :
      (∏ k,h k)=h i*h j := by
    rw [←prod_erase_mul _ _ (mem_univ i)]
    have jm : j∈(univ : Finset I).erase i := mem_erase.mpr ⟨ij.symm,mem_univ _⟩
    rw [←prod_erase_mul _ _ jm]
    have z : ∏ k∈((univ : Finset I).erase i).erase j,h k=1 := by
      apply prod_eq_one
      intro k hk
      exact hi k (mem_erase.mp (mem_erase.mp hk).2).1 (mem_erase.mp hk).1
    rw [z,one_mul,mul_comm]
  have E (w : ∀ i,X i) : (∏ k,F k (w k))=f (w i)*g (w j) := by
    rw [P _ (fun k ki kj=>by simp [F,ki,kj])]
    simp [F,ij.symm]
  simp_rw [←E]
  rw [independent_factor,P _ (fun k ki kj=>by simp [F,ki,kj,ex_const (hp k)])]
  simp [F,ij.symm]

theorem residual_bmean {X : Type*} [Fintype X] {a : X → ℝ} {lo hi : X} {p τ : ℝ}
    (t1 : τ < 1) (flag : X → Bool) (low : flag lo=false) (high : flag hi=true)
    (f : Bool → ℝ) (m : ex a (fun w=>f (flag w))=bmean p f) :
    ex (residual p τ a lo hi) (fun w=>f (flag w))=bmean p f := by
  have H:=congrArg (fun b : X → ℝ=>ex b (fun w=>f (flag w))) (residual_split p τ t1 a lo hi)
  rw [ex_mix,endpoint_ex,low,high,m] at H
  unfold bmean at *
  have hn : 1-τ≠0 := (sub_pos.mpr t1).ne'
  apply mul_left_cancel₀ hn
  linarith

theorem merge_two_reads {F I : Type*} [Field F] [Fintype F] [Fintype I] [DecidableEq I]
    {X : I → Type*} [∀ i,Fintype (X i)]
    (M : Finset F) (arg : I↪F) {τ : ℝ} (t1 : τ < 1)
    (a : ∀ i,X i → ℝ) (lo hi : ∀ i,X i) (ha : ∀ i,C186F.law (a i))
    (prot : ∀ i,protectedBy (flagRate M) τ (a i) (lo i) (hi i))
    {i j : I} (ij : i≠j) (f : X i → Bool) (g : X j → Bool)
    (f0 : f (lo i)=false) (f1 : f (hi i)=true)
    (g0 : g (lo j)=false) (g1 : g (hi j)=true)
    (u v : Bool → ℝ)
    (A : ex (a i) (fun w=>u (f w))=bmean (flagRate M) u)
    (B : ex (a j) (fun w=>v (g w))=bmean (flagRate M) v) :
    ex (merge M arg τ a lo hi) (fun w=>u (f (w i))*v (g (w j)))=
      bmean (flagRate M) u*bmean (flagRate M) v := by
  have l (k : I) : C186F.law (residual (flagRate M) τ (a k) (lo k) (hi k)) :=
    residual_law (rate_unit M).1 (rate_unit M).2 le_rfl t1 (ha k) (prot k)
  unfold merge
  have R := slope_factor (fun k=>residual (flagRate M) τ (a k) (lo k) (hi k)) l ij
    (fun w=>u (f w)) (fun w=>v (g w))
  rw [ex_mix,R,residual_bmean t1 f f0 f1 u A,residual_bmean t1 g g0 g1 v B,
    push_ex]
  have E : (fun flags : I → Bool=>u (f (assign lo hi flags i))*v (g (assign lo hi flags j)))=
      (fun z=>u (z i)*v (z j)) := by
    funext z
    cases e : z i <;> cases q : z j <;> simp [assign,e,q,f0,f1,g0,g1]
  change (1-τ)*(bmean (flagRate M) u*bmean (flagRate M) v)+
      τ*ex (affineLaw M arg) (fun flags=>u (f (assign lo hi flags i))*v (g (assign lo hi flags j)))=_
  rw [E,affine_two M arg (fun h=>ij (arg.injective h)) (fun x y=>u x*v y)]
  simp_rw [endpoint_ex]
  unfold bmean
  ring

theorem zero_flag {p b η : ℝ} (p0 : 0 ≤ p) (p1 : p ≤ 1)
    (b0 : 0 < b) (b1 : b < 1) (η0 : 0 ≤ η) :
    ∀ (T : PacketTree p) (l : LeafPath T),
      readLeaf p0 p1 b0 b1 η0 T l (evaluate p0 p1 b0 b1 η0 T).zeroWord=false := by
  intro T
  induction T with
  | leaf => intro _;rfl
  | node m d C ih =>
    intro l
    rcases l with ⟨i,l⟩
    exact ih i l

theorem one_flag {p b η : ℝ} (p0 : 0 ≤ p) (p1 : p ≤ 1)
    (b0 : 0 < b) (b1 : b < 1) (η0 : 0 ≤ η) :
    ∀ (T : PacketTree p) (l : LeafPath T),
      readLeaf p0 p1 b0 b1 η0 T l (evaluate p0 p1 b0 b1 η0 T).oneWord=true := by
  intro T
  induction T with
  | leaf => intro _;rfl
  | node m d C ih =>
    intro l
    rcases l with ⟨i,l⟩
    exact ih i l

theorem evaluated_pair_factors {p b η : ℝ} (p0 : 0 ≤ p) (p1 : p ≤ 1)
    (b0 : 0 < b) (b1 : b < 1) (η0 : 0 ≤ η) (T : PacketTree p) (u v : Bool → ℝ) :
    ∀ l k : LeafPath T,l≠k → 
      let A := evaluate p0 p1 b0 b1 η0 T
      @ex A.Word A.finite A.lawFun (fun w=>u (readLeaf p0 p1 b0 b1 η0 T l w)*
        v (readLeaf p0 p1 b0 b1 η0 T k w))=bmean p u*bmean p v := by
  induction T with
  | leaf =>
    intro l k h
    have e : l=k := by change PUnit at l k;exact Subsingleton.elim l k
    exact (h e).elim
  | node m d C ih =>
    intro l k h
    rcases l with ⟨i,l⟩
    rcases k with ⟨j,k⟩
    let V := fun z=>evaluate p0 p1 b0 b1 η0 (C z)
    let _ : Field d.K := d.field
    let _ : Fintype d.K := d.finite
    let _ (a : Fin (m+1)) : Fintype (V a).Word := (V a).finite
    let t := chosenWeight b η d V
    let lo := fun a=>(V a).zeroWord
    let hi := fun a=>(V a).oneWord
    let P := fun a=>(V a).lawFun
    have tp := (chosenWeight_range b0 b1 η0 d V).2
    have hl (a : Fin (m+1)) : protectedBy (flagRate d.selection) t (P a) (lo a) (hi a) := by
      refine transfer_protection (rate_unit d.selection).1 (rate_unit d.selection).2
        (chosenWeight_child b η d V a) ?_
      rw [d.ratio]
      exact (V a).protected_mass
    let f := fun w=>readLeaf p0 p1 b0 b1 η0 (C i) l w
    let g := fun w=>readLeaf p0 p1 b0 b1 η0 (C j) k w
    by_cases ij : i=j
    · subst j
      have e : l≠k := fun E=>h (congrArg (Sigma.mk i) E)
      exact (merge_child d.selection d.sites tp (fun a=>(V a).goodLaw) hl i
        (fun z=>u (readLeaf p0 p1 b0 b1 η0 (C i) l z)*v (readLeaf p0 p1 b0 b1 η0 (C i) k z))).trans
        (ih i l k e)
    · have A : ex (P i) (fun w=>u (f w))=bmean (flagRate d.selection) u := by
        rw [d.ratio]
        exact (evaluated_leaf_marginal p0 p1 b0 b1 η0 (C i) u l).trans (bernoulli_read _ _)
      have B : ex (P j) (fun w=>v (g w))=bmean (flagRate d.selection) v := by
        rw [d.ratio]
        exact (evaluated_leaf_marginal p0 p1 b0 b1 η0 (C j) v k).trans (bernoulli_read _ _)
      change ex (merge d.selection d.sites t P lo hi) (fun w=>u (f (w i))*v (g (w j)))=_
      exact (merge_two_reads d.selection d.sites tp P lo hi (fun a=>(V a).goodLaw) hl ij f g
        (zero_flag p0 p1 b0 b1 η0 (C i) l) (one_flag p0 p1 b0 b1 η0 (C i) l)
        (zero_flag p0 p1 b0 b1 η0 (C j) k) (one_flag p0 p1 b0 b1 η0 (C j) k) u v A B).trans
        (congrArg (fun q=>bmean q u*bmean q v) d.ratio)

theorem rootRegister_pair_means (C : Config D) (c : Shape D) {i j : ℕ}
    (hi : i < c.1) (hj : j < c.1) (h : shapeRoute C.s C.s0 c i hi≠shapeRoute C.s C.s0 c j hj)
    (u v : Bool → ℝ) :
    (∫ w,u (readRegister C c i w)*v (readRegister C c j w) ∂rootRegisterLaw C c)=
      bmean (flagP C.s) u*bmean (flagP C.s) v := by
  rw [integral_fintype Integrable.of_finite]
  simp_rw [rootRegisterLaw,finiteWeight_singleton,smul_eq_mul,readRegister,dite_eq_left hi,dite_eq_left hj]
  exact evaluated_pair_factors (flagP_nonneg _) (flagP_lt_one C.s0).le C.b0 C.b1 C.eta0
    (shapeTree C.s C.s0 c) u v _ _ h

end
end C186AT
