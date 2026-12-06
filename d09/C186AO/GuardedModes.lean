module
public import C186L.Count
public import C186AJ.Noise
public import C186AL.GridContrast

@[expose] public section


/-! The actual finite chiral-chain count. A counted trial is a completed
interior fall and recovery, with both vector and residual supports in a
disjoint guarded box. It is not an inverse-entry void test. -/
noncomputable section
open Classical Finset C186B C186AJ
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option backward.isDefEq.respectTransparency false
namespace C186AO

variable {I : Type*} {N B : ℕ}

structure GuardedBoxes (I : Type*) (N B : ℕ) where
  start : I→ℕ
  fit : ∀ i,start i+B≤N
  apart : ∀ i j,i≠j→start i+B≤start j ∨ start j+B≤start i

def boxSite (Q : GuardedBoxes I N B) (i : I) (k : Fin B) : Fin N :=
  ⟨Q.start i+k.val,by have p:=Q.fit i;have q:=k.isLt;omega⟩

def boxEmbedding (Q : GuardedBoxes I N B) : I×Fin B ↪ Fin N :=
  ⟨fun x=>boxSite Q x.1 x.2,by
    rintro ⟨i,k⟩ ⟨j,l⟩ e
    have v := congrArg Fin.val e
    change Q.start i+k.val=Q.start j+l.val at v
    have kl := k.isLt
    have ll := l.isLt
    by_cases h:i=j
    · subst j
      have kk : k.val=l.val := by exact Nat.add_left_cancel v
      exact Prod.ext rfl (Fin.ext kk)
    · rcases Q.apart i j h with h|h <;> omega⟩

def localWord (Q : GuardedBoxes I N B) (x : Fin N→Bool) (i : I) : Fin B→Bool :=
  fun k=>x (boxSite Q i k)

def gainWord (a b : ℝ) {n : ℕ} (x : Fin n→Bool) : List ℝ :=
  List.ofFn (fun i=>gain a b (x i))

theorem local_gain_slice (Q : GuardedBoxes I N B) (x : Fin N→Bool) (i : I)
    (a b : ℝ) (l m : ℕ) (fit : l+m≤B) :
    (((gainWord a b x).drop (Q.start i+l)).take m)=
      (((gainWord a b (localWord Q x i)).drop l).take m) := by
  have fb := Q.fit i
  have hN : Q.start i+l+m≤N := by omega
  apply List.ext_getElem
  · simp [gainWord,Nat.min_eq_left (show m≤N-(Q.start i+l) by omega),
      Nat.min_eq_left (show m≤B-l by omega)]
  · intro n h₁ h₂
    simp only [List.getElem_take,List.getElem_drop,gainWord,List.getElem_ofFn,localWord,boxSite]
    congr 2
    simp only [Fin.mk.injEq]
    omega

def Completed (a b s : ℝ) (x : Fin B→Bool) : Prop :=
  ∃ l j r : ℕ,0<l ∧ l≤j ∧ j<r ∧ r+1<B ∧
    s≤(((gainWord a b x).drop l).take (j+1-l)).sum ∧
    (((gainWord a b x).drop (j+1)).take (r-j)).sum≤-s

def countLow (a b E : ℝ) (x : Fin N→Bool) : ℕ :=
  U8V.svCount (boxD (hop (gainWord a b x)) N) E

def goodBoxes [Fintype I] [DecidableEq I] (Q : GuardedBoxes I N B) (a b s : ℝ) (x : Fin N→Bool) :
    Finset I := univ.filter (fun i=>Completed a b s (localWord Q x i))

theorem completed_physical_count [Fintype I] [DecidableEq I] (Q : GuardedBoxes I N B)
    (a b : ℝ) {s E : ℝ} (hE : 0≤E) (level : 2*Real.exp (-s)^2≤E^2) (x : Fin N→Bool) :
    (goodBoxes Q a b s x).card≤countLow a b E x := by
  let F := goodBoxes Q a b s x
  have win (i : ↥F) : Completed a b s (localWord Q x i.val) :=
    (mem_filter.mp i.property).2
  choose l j r hₗ hₗⱼ hⱼᵣ hᵣ aleft aright using win
  let L (i : ↥F) := Q.start i.val+l i
  let J (i : ↥F) := Q.start i.val+j i
  let R (i : ↥F) := Q.start i.val+r i
  have p : Fintype.card ↥F≤
      U8V.svCount (boxD (hop (gainWord a b x)) N) E := by
    apply C186L.site_count (gainWord a b x) (by simp [gainWord]) L J R
      (s:=s) (fun i=>by have q:=hₗⱼ i;dsimp [L,J];omega) (fun i=>by have q:=hⱼᵣ i;dsimp [J,R];omega)
    · intro i
      have f := Q.fit i.val
      have e := hᵣ i
      dsimp [R];omega
    · intro i k ik
      have d : i.val≠k.val := fun eq=>ik (Subtype.ext eq)
      have hri := hᵣ i
      have hrk := hᵣ k
      rcases Q.apart i.val k.val d with sep|sep <;>
        dsimp [R,L] <;> omega
    · intro i
      dsimp [L,J]
      rw [show Q.start i.val+j i+1-(Q.start i.val+l i)=j i+1-l i by omega,
        local_gain_slice Q x i.val a b (l i) (j i+1-l i) (by
          have d := hᵣ i;have e:=hⱼᵣ i;have f:=hₗⱼ i;omega)]
      exact aleft i
    · intro i
      dsimp [J,R]
      rw [show Q.start i.val+r i-(Q.start i.val+j i)=r i-j i by omega,
        show Q.start i.val+j i+1=Q.start i.val+(j i+1) by omega,
        local_gain_slice Q x i.val a b (j i+1) (r i-j i) (by
          have d := hᵣ i;have e:=hⱼᵣ i;have f:=hₗⱼ i;omega)]
      exact aright i
    · exact hE
    · exact level
  simpa [F,countLow] using p

theorem threshold_margin (t : ℝ) :
    2*Real.exp (-(t+1))^2≤Real.exp (-t)^2 := by
  rw [show -(t+1)=-t-1 by ring,Real.exp_sub,div_pow]
  have e := Real.add_one_le_exp (1:ℝ)
  have u : (0:ℝ)<(Real.exp 1)^2 := by positivity
  have hh : (2:ℝ)≤(Real.exp 1)^2 := by nlinarith only [e,sq_nonneg (Real.exp 1-2)]
  rw [←mul_div_assoc]
  exact (div_le_iff₀ u).mpr (by nlinarith only [mul_le_mul_of_nonneg_right hh (sq_nonneg (Real.exp (-t)))])

end C186AO
