module
public import C186AO.RefreshRestriction

@[expose] public section


/-! Batch hits in the true physically refreshed boxes imply a lower
tail for the actual finite singular-value multiplicity. -/
noncomputable section
open Classical Finset C186AL C186AJ C186F
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option backward.isDefEq.respectTransparency false
namespace C186AO

variable {W U I J : Type*} [Fintype U] [Fintype I] [Fintype J]
  [DecidableEq I] [DecidableEq J] {N B : ℕ}

def packBatch (z : I×J→U) : I→J→U := fun i j=>z (i,j)

theorem exact_batch_push (p : I×J→U→ℝ) :
    C186AL.push packBatch (independent p)=
      independent (fun i=>independent (fun j=>p (i,j))) := by
  funext z
  let a : I×J→U := fun ij=>z ij.1 ij.2
  unfold C186AL.push
  rw [Finset.sum_eq_single a]
  · have Eq : packBatch a=z := rfl
    simp [atom,Eq,independent,Fintype.prod_prod_type,a]
  · intro b _ bn
    have go : z≠packBatch b := by
      intro h
      apply bn
      funext ij
      exact (congrFun (congrFun h ij.1) ij.2).symm
    simp [atom,go]
  · simp

theorem batch_factor (p : I×J→U→ℝ) (P : I×J→U→Prop)
    (lawP : ∀ ij,law (p ij)) :
    C186AL.event (independent p) {x | ∀ i,∃ j,P (i,j) (x (i,j))} =
      ∏ i,(1-∏ j,(1-C186AL.event (p (i,j)) {x | P (i,j) x})) := by
  let μ (i : I) := independent (fun j : J=>p (i,j))
  let E (i : I) (x : J→U) : Prop := ∃ j,P (i,j) (x j)
  let Eμ (i : I) := C186AL.event (μ i) {x | E i x}
  have hμ (i : I) : law (μ i) := independent_law _ (fun j=>lawP (i,j))
  have e (i : I) : Eμ i=1-∏ j,(1-C186AL.event (p (i,j)) {x | P (i,j) x}) := by
    have t := complement_event (hμ i) {x | E i x}
    let D (j : J) (u : U) : ℝ := if P (i,j) u then 0 else 1
    have aa (x : J→U) : (if x∈({x | E i x} : Set (J→U))ᶜ then (1:ℝ) else 0)=∏ j,D j (x j) := by
      by_cases q:E i x
      · obtain ⟨j,jq⟩:=q
        have h : ¬x∈({x | E i x} : Set (J→U))ᶜ := by simp [show E i x from ⟨j,jq⟩]
        rw [ite_eq_right h]
        exact (prod_eq_zero (mem_univ j) (show D j (x j)=0 by simp [D,jq])).symm
      · have h : x∈({x | E i x} : Set (J→U))ᶜ := by simp [q]
        rw [ite_eq_left h]
        symm
        apply prod_eq_one
        intro j _
        exact ite_eq_right (fun jg=>q ⟨j,jg⟩)
    have dd (j : J) : ex (p (i,j)) (D j)=1-C186AL.event (p (i,j)) {x | P (i,j) x} := by
      have c := complement_event (lawP (i,j)) {x | P (i,j) x}
      have f : ex (p (i,j)) (D j)=C186AL.event (p (i,j)) ({x | P (i,j) x}ᶜ) := by
        unfold C186AL.event
        congr 1
        funext x
        unfold D
        by_cases q:P (i,j) x
        · have a : x∉({x | P (i,j) x} : Set U)ᶜ := fun h=>h q
          rw [ite_eq_left q,ite_eq_right a]
        · have a : x∈({x | P (i,j) x} : Set U)ᶜ := q
          rw [ite_eq_right q,ite_eq_left a]
      linarith only [c,f]
    have cEq : C186AL.event (μ i) ({x | E i x}ᶜ) = ex (μ i) (fun x=>∏ j,D j (x j)) := by
      unfold C186AL.event
      apply congrArg (ex (μ i))
      funext x
      refine Eq.trans ?_ (aa x)
      by_cases h : x∈({x | E i x} : Set (J→U))ᶜ
      · rw [ite_eq_left h,ite_eq_left h]
      · rw [ite_eq_right h,ite_eq_right h]
    rw [cEq] at t
    have fac := independent_factor (fun j=>p (i,j)) D
    change ex (μ i) (fun x=>∏ j,D j (x j))=∏ j,ex (p (i,j)) (D j) at fac
    rw [fac] at t
    simp_rw [dd] at t
    exact eq_sub_of_add_eq' t
  rw [←show (∏ i,Eμ i)=_ from prod_congr rfl (fun i _=>e i)]
  have ff (x : I→J→U) : (if ∀ i,E i (x i) then (1:ℝ) else 0)=∏ i,if E i (x i) then 1 else 0 := by
    by_cases f:∀ i,E i (x i)
    · simp [f]
    · rw [ite_eq_right f]
      push Not at f
      obtain ⟨i,fi⟩:=f
      exact (prod_eq_zero (mem_univ i) (show (if E i (x i) then (1:ℝ) else 0)=0 by simp [fi])).symm
  unfold C186AL.event
  have ee := push_ex packBatch (independent p)
      (fun x=>if ∀ i,E i (x i) then (1:ℝ) else 0)
  rw [exact_batch_push] at ee
  calc
    _ = ex (independent p) ((fun x=>if ∀ i,E i (x i) then (1:ℝ) else 0) ∘ packBatch) := by
      congr 1
      funext x
      by_cases h:∀ i,∃ j,P (i,j) (x (i,j))
      · have g : x∈{x | ∀ i,∃ j,P (i,j) (x (i,j))} := h
        rw [ite_eq_left g]
        have o : ∀ i,E i (packBatch x i) := h
        exact (ite_eq_left o).symm
      · have g : x∉{x | ∀ i,∃ j,P (i,j) (x (i,j))} := h
        rw [ite_eq_right g]
        have o : ¬∀ i,E i (packBatch x i) := h
        exact (ite_eq_right o).symm
    _ = ex (independent (fun i=>μ i)) (fun x=>if ∀ i,E i (x i) then 1 else 0) := ee.symm
    _ = _ := by
      rw [show (fun x : I→J→U=>if ∀ i,E i (x i) then (1:ℝ) else 0)=
        (fun x=>∏ i,if E i (x i) then 1 else 0) from funext ff]
      rw [independent_factor μ (fun i (x : J→U)=>if E i x then (1:ℝ) else 0)]
      apply prod_congr rfl
      intro i _
      unfold Eμ C186AL.event
      apply congrArg (ex (μ i))
      funext x
      by_cases h : E i x
      · have p : x∈{y | E i y} := h
        rw [ite_eq_left h,ite_eq_left p]
      · have p : x∉{y | E i y} := h
        rw [ite_eq_right h,ite_eq_right p]

def trialProb (γ a b s : ℝ) (n : ℕ) : ℝ :=
  C186AL.event (C186AK.kernel γ (fun _ : Fin n=>false)) {x | Completed a b s x}

def allHit (Q : GuardedBoxes (I×J) N B) (a b s : ℝ) (x : Fin N→Bool) : Prop :=
  ∀ i,∃ j,Completed a b s (localWord Q x (i,j))

theorem batches_force_actual_rank (Q : GuardedBoxes (I×J) N B) (a b : ℝ) {s E : ℝ}
    (hE : 0≤E) (level : 2*Real.exp (-s)^2≤E^2) {x : Fin N→Bool}
    (hh : allHit Q a b s x) :
    Fintype.card I≤countLow a b E x := by
  let f (i : I) := Classical.choose (hh i)
  let e : I ↪ I×J := ⟨fun i=>(i,f i),fun _ _ h=>congrArg Prod.fst h⟩
  have sub : (univ.map e : Finset (I×J))⊆goodBoxes Q a b s x := by
    intro j hj
    obtain ⟨i,_,rfl⟩:=mem_map.mp hj
    exact mem_filter.mpr ⟨mem_univ _,Classical.choose_spec (hh i)⟩
  have v := (card_le_card sub).trans (completed_physical_count Q a b hE level x)
  simpa only [card_map,card_univ] using v

theorem event_mono {S T : Set U} {p : U→ℝ} (h : law p) (sub:S⊆T) : C186AL.event p S≤C186AL.event p T := by
  unfold C186AL.event
  apply ex_mono h
  intro u
  by_cases q:u∈S
  · simp [q,sub q]
  · by_cases z:u∈T <;> simp [q,z]

theorem pure_rank_lower {γ a b s E : ℝ} (γ0:0≤γ) (γ1:γ≤1)
    (hE:0≤E) (level:2*Real.exp (-s)^2≤E^2) (Q : GuardedBoxes (I×J) N B)
    (y : Fin N→Bool) (pure : ∀ j k,localWord Q y j k=false) :
    (1-(1-trialProb γ a b s B)^(Fintype.card J))^(Fintype.card I)≤
      C186AL.event (C186AK.kernel γ y) {x | Fintype.card I≤countLow a b E x} := by
  have lp := physical_channel_law γ0 γ1 y
  refine le_trans ?_ (event_mono (S:={z | allHit Q a b s z}) lp
    (fun z hz=>batches_force_actual_rank Q a b hE level hz))
  let S : Set ((I×J)→Fin B→Bool) := {z | ∀ i,∃ j,Completed a b s (z (i,j))}
  have hEq : C186AL.event (C186AK.kernel γ y) {x | allHit Q a b s x}=
      C186AL.event (independent (boxLaw γ y Q)) S := by
    let G : ((I×J)→Fin B→Bool)→ℝ := fun z=>if z∈S then 1 else 0
    calc
      _ = ex (C186AK.kernel γ y) (fun z=>G (fun j=>localWord Q z j)) := by
        unfold C186AL.event
        apply congrArg (ex (C186AK.kernel γ y))
        funext z
        unfold G
        by_cases v : allHit Q a b s z
        · have a : z∈{x | allHit Q a b s x} := v
          have b : (fun j=>localWord Q z j)∈S := v
          rw [ite_eq_left a,ite_eq_left b]
        · have a : z∉{x | allHit Q a b s x} := v
          have b : (fun j=>localWord Q z j)∉S := v
          rw [ite_eq_right a,ite_eq_right b]
      _ = ex (independent (boxLaw γ y Q)) G := true_boxes_expectation γ0 γ1 Q y G
      _ = _ := by
        unfold C186AL.event
        apply congrArg (ex (independent (boxLaw γ y Q)))
        funext z
        unfold G
        by_cases v:z∈S
        · rw [ite_eq_left v,ite_eq_left v]
        · rw [ite_eq_right v,ite_eq_right v]
  rw [hEq]
  unfold S
  rw [batch_factor (boxLaw γ y Q) (fun _ z=>Completed a b s z)
    (fun ij=>physical_channel_law γ0 γ1 (localWord Q y ij))]
  simp only [show ∀ ij,boxLaw γ y Q ij=C186AK.kernel γ (fun _=>false) from
    fun ij=>pure_box_law Q y ij (pure ij),trialProb,prod_const,card_univ,le_refl]

end C186AO
