module
public import C186AO.GuardedModes
public import C186AK.FiniteReadout

@[expose] public section


/-! Conditional on the complete latent word, the physical refresh at
disjoint boxes is the exact product law. No such independence is
asserted before conditioning on the marked material. -/
noncomputable section
open Classical Finset C186AL C186AJ C186F
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option backward.isDefEq.respectTransparency false
namespace C186AO

variable {U I J : Type*} [Fintype U] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

theorem product_atom (x y : J→U) :
    atom x y=∏ j,atom (x j) (y j) := by
  by_cases q:y=x
  · subst y; simp [atom]
  · rw [atom,ite_eq_right q]
    have h:∃ j,y j≠x j := by
      by_contra nh
      push Not at nh
      exact q (funext nh)
    obtain ⟨j,h⟩:=h
    exact (prod_eq_zero (mem_univ j) (show atom (x j) (y j)=0 by simp [atom,h])).symm

theorem embedded_atoms (e : J↪I) (p : I→U→ℝ) (hp : ∀ i,law (p i)) (x : J→U) :
    ex (independent p) (fun z=>atom x (fun j=>z (e j)))=∏ j,p (e j) (x j) := by
  let A := (univ : Finset J).map e
  have hk (i : I) (h : i∈A) : ∃ j,e j=i := by simpa only [A,mem_map,mem_univ,true_and] using h
  let k (i : I) (h : i∈A) : J := (hk i h).choose
  have kr (i : I) (hi : i∈A) : e (k i hi)=i := (hk i hi).choose_spec
  have E (j : J) : e j∈A := mem_map.mpr ⟨j,mem_univ _,rfl⟩
  let g (i : I) (u : U) : ℝ := if h : i∈A then atom (x (k i h)) u else 1
  have gg (j : J) (u : U) : g (e j) u=atom (x j) u := by
    unfold g
    rw [dite_eq_left (E j),show k (e j) (E j)=j from e.injective (kr _ (E j))]
  have zz (z : I→U) : atom x (fun j=>z (e j))=∏ i,g i (z i) := by
    rw [product_atom,←prod_subset (subset_univ A) (fun i _ ni=>by simp [g,ni])]
    unfold A
    rw [prod_map]
    exact prod_congr rfl (fun j _=>(gg j _).symm)
  simp_rw [zz,independent_factor]
  rw [←prod_subset (subset_univ A) (fun i _ ni=>by
    have G : g i=(fun _=>1) := by funext u;simp [g,ni]
    rw [G,ex_const (hp i)])]
  unfold A
  rw [prod_map]
  apply prod_congr rfl
  intro j _
  rw [show g (e j)=atom (x j) from funext (gg j)]
  simp [ex,atom,mul_ite]

theorem physical_channel_law {γ : ℝ} (γ0:0≤γ) (γ1:γ≤1) (y : I→Bool) :
    law (C186AK.kernel γ y) :=
  independent_law (fun i=>weight γ (y i)) (fun i=>site_law γ0 γ1 (y i))

variable {N B : ℕ}

def boxLaw (γ : ℝ) (y : Fin N→Bool) (Q : GuardedBoxes J N B) (j : J) :=
  C186AK.kernel γ (localWord Q y j)

theorem true_boxes_push {γ : ℝ} (γ0:0≤γ) (γ1:γ≤1) (Q : GuardedBoxes J N B)
    (y : Fin N→Bool) :
    C186AL.push (fun z j=>localWord Q z j) (C186AK.kernel γ y)=
      independent (boxLaw γ y Q) := by
  funext x
  unfold C186AL.push
  have ee (z : Fin N→Bool) :
    atom (fun j=>localWord Q z j) x=
      atom (fun t : J×Fin B=>x t.1 t.2) (fun t=>z (boxEmbedding Q t)) := by
    have s : x=(fun j=>localWord Q z j) ↔
        (fun t : J×Fin B=>z (boxEmbedding Q t))=(fun t : J×Fin B=>x t.1 t.2) := by
      constructor
      · intro h;subst x;rfl
      · intro h;funext j k
        exact (congrFun h (j,k)).symm
    unfold atom
    by_cases h : x=(fun j=>localWord Q z j)
    · rw [ite_eq_left h,ite_eq_left (s.mp h)]
    · rw [ite_eq_right h,ite_eq_right (fun e=>h (s.mpr e))]
  simp_rw [ee]
  change ex (independent (fun i=>weight γ (y i)))
    (fun z=>atom (fun t : J×Fin B=>x t.1 t.2) (fun t=>z (boxEmbedding Q t)))=_
  rw [embedded_atoms (boxEmbedding Q) _ (fun i=>site_law γ0 γ1 (y i))]
  rw [Fintype.prod_prod_type]
  rfl

theorem true_boxes_expectation {γ : ℝ} (γ0:0≤γ) (γ1:γ≤1) (Q : GuardedBoxes J N B)
    (y : Fin N→Bool) (G : (J→Fin B→Bool)→ℝ) :
    ex (C186AK.kernel γ y) (fun z=>G (fun j=>localWord Q z j))=
      ex (independent (boxLaw γ y Q)) G := by
  have h := push_ex (fun z j=>localWord Q z j) (C186AK.kernel γ y) G
  rw [true_boxes_push γ0 γ1 Q y] at h
  exact h.symm

theorem pure_box_law {γ : ℝ} (Q : GuardedBoxes J N B) (y : Fin N→Bool) (j : J)
    (pure : ∀ k : Fin B,localWord Q y j k=false) :
    boxLaw γ y Q j=C186AK.kernel γ (fun _=>false) := by
  unfold boxLaw
  rw [funext pure]

end C186AO
