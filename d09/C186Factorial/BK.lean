module
public import C186AL.FiniteLaw
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Linarith

@[expose] public section

/-! Classical monotone disjoint occurrence on the exact finite product.
This supports the native spectral certificate and is not a new result. -/
noncomputable section
namespace C186Factorial
open Classical Finset C186AL
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

abbrev Word (n : ℕ) := Fin n → Bool

def below {n : ℕ} (x y : Word n) : Prop := ∀ i, x i = true → y i = true

def separated {n : ℕ} (x y : Word n) : Prop := ∀ i, x i = true → y i ≠ true

def increasing {n : ℕ} (A : Word n → Prop) : Prop :=
  ∀ ⦃x y⦄, below x y → A x → A y

def disOcc {n : ℕ} (A B : Word n → Prop) (x : Word n) : Prop :=
  ∃ u v, below u x ∧ below v x ∧ separated u v ∧ A u ∧ B v

theorem below_refl {n : ℕ} (x : Word n) : below x x := fun _ h=>h

theorem below_trans {n : ℕ} {x y z : Word n} (h : below x y) (k : below y z) :
    below x z := fun i hi=>k i (h i hi)

theorem disOcc_increasing {n : ℕ} (A B : Word n → Prop) : increasing (disOcc A B) := by
  intro x y xy h
  obtain ⟨u,v,ux,vx,uv,au,bv⟩ := h
  exact ⟨u,v,below_trans ux xy,below_trans vx xy,uv,au,bv⟩

private def slice {n : ℕ} (A : Word (n+1) → Prop) (a : Bool) (x : Word n) :=
  A (Fin.cons a x)

private theorem cons_below {n : ℕ} {a b : Bool} {x y : Word n}
    (h : a = true → b = true) (xy : below x y) : below (Fin.cons a x) (Fin.cons b y) := by
  intro i
  cases i using Fin.cases
  · simpa only [Fin.cons_zero] using h
  · simpa only [Fin.cons_succ] using xy _

private theorem cons_separated {n : ℕ} {a b : Bool} {x y : Word n}
    (h : a = true → b ≠ true) (xy : separated x y) :
    separated (Fin.cons a x) (Fin.cons b y) := by
  intro i
  cases i using Fin.cases
  · simpa only [Fin.cons_zero] using h
  · simpa only [Fin.cons_succ] using xy _

private theorem slice_inc {n : ℕ} {A : Word (n+1)→Prop} (hA : increasing A) (b : Bool) :
    increasing (slice A b) := fun _ _ xy h=>hA (cons_below id xy) h

private theorem slice_rise {n : ℕ} {A : Word (n+1)→Prop} (hA : increasing A) (x : Word n) :
    slice A false x → slice A true x := hA (cons_below (by simp) (below_refl x))

private theorem zero_slice {n : ℕ} (A B : Word (n+1)→Prop) (x : Word n) :
    slice (disOcc A B) false x ↔ disOcc (slice A false) (slice B false) x := by
  constructor
  · intro h
    obtain ⟨u,v,ux,vx,uv,hu,hv⟩ := h
    have u0 : u 0=false := by
      cases e : u 0
      · rfl
      · have z := ux 0 e
        simp at z
    have v0 : v 0=false := by
      cases e : v 0
      · rfl
      · have z := vx 0 e
        simp at z
    have U : Fin.cons false (Fin.tail u)=u := by rw [←u0,Fin.cons_self_tail]
    have V : Fin.cons false (Fin.tail v)=v := by rw [←v0,Fin.cons_self_tail]
    refine ⟨Fin.tail u,Fin.tail v,?_,?_,?_,?_ ,?_⟩
    · intro i; simpa only [Fin.cons_succ,Fin.tail] using ux i.succ
    · intro i; simpa only [Fin.cons_succ,Fin.tail] using vx i.succ
    · exact fun i=>uv i.succ
    · exact U.symm ▸ hu
    · exact V.symm ▸ hv
  · intro h
    obtain ⟨u,v,ux,vx,uv,hu,hv⟩ := h
    exact ⟨Fin.cons false u,Fin.cons false v,cons_below id ux,cons_below id vx,
      cons_separated (by simp) uv,hu,hv⟩

private theorem one_slice {n : ℕ} {A B : Word (n+1)→Prop}
    (hA : increasing A) (hB : increasing B) (x : Word n)
    (h : slice (disOcc A B) true x) :
    (disOcc (slice A true) (slice B false) x ∨ disOcc (slice A false) (slice B true) x) ∧
      disOcc (slice A true) (slice B true) x := by
  obtain ⟨u,v,ux,vx,uv,hu,hv⟩ := h
  have ut : below (Fin.tail u) x := by
    intro i; simpa only [Fin.cons_succ,Fin.tail] using ux i.succ
  have vt : below (Fin.tail v) x := by
    intro i; simpa only [Fin.cons_succ,Fin.tail] using vx i.succ
  have uvt : separated (Fin.tail u) (Fin.tail v) := fun i=>uv i.succ
  have a : slice A (u 0) (Fin.tail u) := by simpa only [slice,Fin.cons_self_tail] using hu
  have b : slice B (v 0) (Fin.tail v) := by simpa only [slice,Fin.cons_self_tail] using hv
  cases uu : u 0 <;> cases vv : v 0
  · rw [uu] at a
    rw [vv] at b
    let a' := slice_rise hA _ a
    let b' := slice_rise hB _ b
    exact ⟨Or.inl ⟨_,_,ut,vt,uvt,a',b⟩,⟨_,_,ut,vt,uvt,a',b'⟩⟩
  · rw [uu] at a
    rw [vv] at b
    exact ⟨Or.inr ⟨_,_,ut,vt,uvt,a,b⟩,⟨_,_,ut,vt,uvt,slice_rise hA _ a,b⟩⟩
  · rw [uu] at a
    rw [vv] at b
    exact ⟨Or.inl ⟨_,_,ut,vt,uvt,a,b⟩,⟨_,_,ut,vt,uvt,a,slice_rise hB _ b⟩⟩
  · exact (uv 0 uu vv).elim

/-- Reuse the existing finite independent product and exact expectations. -/
def bern {n : ℕ} (p : Fin n→ℝ) (i : Fin n) (b : Bool) : ℝ :=
  if b then p i else 1-p i

def prob {n : ℕ} (p : Fin n→ℝ) (A : Word n→Prop) : ℝ :=
  C186AL.event (independent (bern p)) {x | A x}

private def ind (P : Prop) : ℝ := if P then 1 else 0

private theorem prob_eq {n : ℕ} (p : Fin n→ℝ) (A : Word n→Prop) :
    prob p A = ∑ x : Word n,(∏ i,bern p i (x i))*ind (A x) := rfl

private theorem prob_pair_le {n : ℕ} (p : Fin n→ℝ)
    (p0 : ∀ i,0≤p i) (p1 : ∀ i,p i≤1) {A B C D : Word n→Prop}
    (point : ∀ x,ind (A x)+ind (B x) ≤ ind (C x)+ind (D x)) :
    prob p A+prob p B ≤ prob p C+prob p D := by
  simp only [prob_eq,←sum_add_distrib,←mul_add]
  exact sum_le_sum (fun x _=>mul_le_mul_of_nonneg_left (point x)
    (prod_nonneg (fun i _=>by unfold bern;split <;> linarith [p0 i,p1 i])))

theorem prob_le {n : ℕ} (p : Fin n→ℝ)
    (p0 : ∀ i,0≤p i) (p1 : ∀ i,p i≤1) {A B : Word n→Prop}
    (abe : ∀ x,A x→B x) : prob p A≤prob p B := by
  simp only [prob_eq]
  apply sum_le_sum
  intro x _
  apply mul_le_mul_of_nonneg_left
  · unfold ind
    by_cases ha : A x
    · simp [ha,abe x ha]
    · by_cases hb : B x <;> simp [ha,hb]
  · exact prod_nonneg (fun i _=>by unfold bern;split <;> linarith [p0 i,p1 i])

private theorem prob_slice {n : ℕ} (p : Fin (n+1)→ℝ) (A : Word (n+1)→Prop) :
    prob p A=(1-p 0)*prob (p∘Fin.succ) (slice A false)+
      p 0*prob (p∘Fin.succ) (slice A true) := by
  rw [prob_eq,←(Fin.consEquiv (fun _ : Fin (n+1)=>Bool)).sum_comp,Fintype.sum_prod_type]
  simp only [Fin.consEquiv_apply,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,mul_assoc,←mul_sum]
  rw [show (Finset.univ : Finset Bool)={false,true} by decide]
  simp [prob_eq,bern,slice]

/-- This is the classical finite-product monotone BK inequality. -/
theorem bk (n : ℕ) (p : Fin n→ℝ) (p0 : ∀ i,0≤p i) (p1 : ∀ i,p i≤1)
    (A B : Word n→Prop) (hA : increasing A) (hB : increasing B) :
    prob p (disOcc A B)≤prob p A*prob p B := by
  induction n with
  | zero =>
      let x : Word 0 := fun i=>Fin.elim0 i
      have fin : (Finset.univ : Finset (Word 0))={x} := by
        symm
        apply Finset.eq_univ_of_forall
        intro y
        exact mem_singleton.mpr (Subsingleton.elim _ _)
      have D : disOcc A B x ↔ A x ∧ B x := by
        constructor
        · rintro ⟨u,v,ux,vx,_,au,bv⟩
          exact ⟨hA ux au,hB vx bv⟩
        · rintro ⟨ax,bx⟩
          exact ⟨x,x,below_refl x,below_refl x,fun i=>Fin.elim0 i,ax,bx⟩
      simp only [prob_eq,fin,sum_singleton,Finset.univ_eq_empty,prod_empty,one_mul,ind,D]
      by_cases ha : A x <;> by_cases hb : B x <;> simp [ha,hb]
  | succ n ih =>
      let q := p∘Fin.succ
      have q0 (i) : 0≤q i := p0 _
      have q1 (i) : q i≤1 := p1 _
      let A0 := slice A false
      let A1 := slice A true
      let B0 := slice B false
      let B1 := slice B true
      let C0 := slice (disOcc A B) false
      let C1 := slice (disOcc A B) true
      have zer : C0 = disOcc A0 B0 := funext fun x=>propext (zero_slice A B x)
      have riseA : ∀ x,A0 x→A1 x := slice_rise hA
      have riseB : ∀ x,B0 x→B1 x := slice_rise hB
      have c0 : prob q C0≤prob q A0*prob q B0 := by
        rw [zer]
        exact ih q q0 q1 _ _ (slice_inc hA _) (slice_inc hB _)
      have c1 : prob q C1≤prob q A1*prob q B1 :=
        (prob_le q q0 q1 (fun x h=>(one_slice hA hB x h).2)).trans
          (ih q q0 q1 _ _ (slice_inc hA _) (slice_inc hB _))
      have pair : prob q C0+prob q C1≤prob q (disOcc A1 B0)+prob q (disOcc A0 B1) := by
        apply prob_pair_le q q0 q1
        intro x
        have zero (h : C0 x) : disOcc A1 B0 x ∧ disOcc A0 B1 x := by
          obtain ⟨u,v,ux,vx,uv,au,bv⟩ := (zero_slice A B x).mp h
          exact ⟨⟨u,v,ux,vx,uv,riseA _ au,bv⟩,⟨u,v,ux,vx,uv,au,riseB _ bv⟩⟩
        by_cases z : C0 x
        · obtain ⟨a,b⟩ := zero z
          by_cases h : C1 x <;> simp [ind,z,h,a,b]
        · by_cases h : C1 x
          · rcases (one_slice hA hB x h).1 with a|b
            · change disOcc A1 B0 x at a
              by_cases b : disOcc A0 B1 x <;> simp [ind,z,h,a,b]
            · change disOcc A0 B1 x at b
              by_cases a : disOcc A1 B0 x <;> simp [ind,z,h,a,b]
          · by_cases a : disOcc A1 B0 x <;> by_cases b : disOcc A0 B1 x <;>
              simp [ind,z,h,a,b]
      have pair' := pair.trans (add_le_add
        (ih q q0 q1 A1 B0 (slice_inc hA _) (slice_inc hB _))
        (ih q q0 q1 A0 B1 (slice_inc hA _) (slice_inc hB _)))
      have diff : 0≤(prob q A1-prob q A0)*(prob q B1-prob q B0) :=
        mul_nonneg (sub_nonneg.mpr (prob_le q q0 q1 riseA))
          (sub_nonneg.mpr (prob_le q q0 q1 riseB))
      rw [prob_slice,prob_slice p A,prob_slice p B]
      change (1-p 0)*prob q C0+p 0*prob q C1≤
        ((1-p 0)*prob q A0+p 0*prob q A1)*((1-p 0)*prob q B0+p 0*prob q B1)
      by_cases h : p 0≤1/2
      · have X := mul_le_mul_of_nonneg_left c0 (show 0≤1-2*p 0 by linarith)
        have Y := mul_le_mul_of_nonneg_left pair' (p0 0)
        nlinarith only [X,Y,mul_nonneg (sq_nonneg (p 0)) diff]
      · have Y := mul_le_mul_of_nonneg_left pair' (sub_nonneg.mpr (p1 0))
        have Z := mul_le_mul_of_nonneg_left c1 (show 0≤2*p 0-1 by linarith)
        nlinarith only [Y,Z,mul_nonneg (sq_nonneg (1-p 0)) diff]


private theorem bern_law {n : ℕ} (p : Fin n→ℝ)
    (p0 : ∀ i,0≤p i) (p1 : ∀ i,p i≤1) (i : Fin n) : C186F.law (bern p i) := by
  refine ⟨?_,?_⟩
  · intro b
    cases b
    · simpa [bern] using sub_nonneg.mpr (p1 i)
    · simpa [bern] using p0 i
  · rw [show (Finset.univ : Finset Bool)={false,true} by decide]
    simp [bern]

theorem prob_nonneg {n : ℕ} (p : Fin n→ℝ)
    (p0 : ∀ i,0≤p i) (p1 : ∀ i,p i≤1) (A : Word n→Prop) : 0≤prob p A := by
  unfold prob C186AL.event C186AL.ex
  exact sum_nonneg (fun x _=>mul_nonneg ((independent_law _ (bern_law p p0 p1)).1 x)
    (by simp only [Set.mem_ofPred_eq]; split <;> norm_num))

private theorem prob_true {n : ℕ} (p : Fin n→ℝ)
    (p0 : ∀ i,0≤p i) (p1 : ∀ i,p i≤1) : prob p (fun _=>True)=1 := by
  unfold prob C186AL.event
  simpa only [Set.mem_ofPred_eq,ite_true] using ex_const (independent_law _ (bern_law p p0 p1)) 1

/-- Simultaneous disjoint forcing for a finite set of distinct event labels. -/
def allOcc {n : ℕ} {ι : Type*} (A : ι→Word n→Prop) (S : Finset ι) (x : Word n) : Prop :=
  ∃ u : ι→Word n, (∀ a∈S, below (u a) x ∧ A a (u a)) ∧
    ∀ a∈S,∀ b∈S,a≠b→separated (u a) (u b)

theorem allOcc_inc {n : ℕ} {ι : Type*} (A : ι→Word n→Prop) (S : Finset ι) :
    increasing (allOcc A S) := by
  intro x y xy h
  obtain ⟨u,poss,dis⟩ := h
  exact ⟨u,fun a ha=>⟨below_trans (poss a ha).1 xy,(poss a ha).2⟩,dis⟩

theorem allOcc_subset {n : ℕ} {ι : Type*} {A : ι→Word n→Prop} {S T : Finset ι}
    (s : S⊆T) {x : Word n} (h : allOcc A T x) : allOcc A S x := by
  obtain ⟨u,poss,dis⟩ := h
  exact ⟨u,fun i hi=>poss i (s hi),fun i hi j hj=>dis i (s hi) j (s hj)⟩

private theorem allOcc_cons {n : ℕ} {ι : Type*} [DecidableEq ι]
    {A : ι→Word n→Prop} {S : Finset ι} {a : ι} {x : Word n} (an : a∉S)
    (h : allOcc A (insert a S) x) : disOcc (A a) (allOcc A S) x := by
  obtain ⟨u,poss,dis⟩ := h
  let v : Word n := fun j=>decide (∃ b∈S,u b j=true)
  have uv (b : ι) (hb : b∈S) : below (u b) v := by
    intro j hj
    exact decide_eq_true ⟨b,hb,hj⟩
  have vx : below v x := by
    intro j hj
    obtain ⟨b,hb,bj⟩ := of_decide_eq_true hj
    exact (poss b (mem_insert_of_mem hb)).1 j bj
  have apart : separated (u a) v := by
    intro j ja jb
    obtain ⟨b,hb,bj⟩ := of_decide_eq_true jb
    have ne : a≠b := fun e=>an (e ▸ hb)
    exact dis a (mem_insert_self _ _) b (mem_insert_of_mem hb) ne j ja bj
  exact ⟨u a,v,(poss a (mem_insert_self _ _)).1,vx,apart,
    (poss a (mem_insert_self _ _)).2,
    ⟨u,fun b hb=>⟨uv b hb,(poss b (mem_insert_of_mem hb)).2⟩,
      fun b hb d hd=>dis b (mem_insert_of_mem hb) d (mem_insert_of_mem hd)⟩⟩

/-- Repeated BK with disjoint realized coordinate witnesses, not
independence of the original events. -/
theorem allOcc_product {n : ℕ} {ι : Type*} (p : Fin n→ℝ)
    (p0 : ∀ i,0≤p i) (p1 : ∀ i,p i≤1) (A : ι→Word n→Prop)
    (hi : ∀ a,increasing (A a)) (S : Finset ι) :
    prob p (allOcc A S)≤∏ a∈S,prob p (A a) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      have e : allOcc A ∅ = (fun _=>True) := by
        funext x
        apply propext
        constructor
        · exact fun _=>trivial
        · intro _
          exact ⟨fun _=>x,by simp,by simp⟩
      rw [e,prob_true p p0 p1,prod_empty]
  | @insert a S an ih =>
      rw [prod_insert an]
      calc
        _ ≤ prob p (disOcc (A a) (allOcc A S)) :=
          prob_le p p0 p1 (fun _=>allOcc_cons an)
        _ ≤ prob p (A a)*prob p (allOcc A S) :=
          bk n p p0 p1 _ _ (hi a) (allOcc_inc A S)
        _ ≤ _ := mul_le_mul_of_nonneg_left ih (prob_nonneg p p0 p1 _)

end C186Factorial
