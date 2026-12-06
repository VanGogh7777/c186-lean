module
public import C186AQ.Stack
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions

@[expose] public section


/-! True half-open last-start rendering on the bi-infinite line, with
exact agreement with the accepted finite physical picture. -/
namespace C186AR
open Finset Set MeasureTheory C186AQ
open scoped Classical
noncomputable section
scoped instance optionMeasurable : MeasurableSpace (Option Bool) := ⊤
scoped instance optionSingleton : MeasurableSingletonClass (Option Bool) := ⟨fun _=>by trivial⟩
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2200000

def shift {Y : Type*} (a : ℤ) (z : ℤ → Y) : ℤ → Y := fun x=>z (x+a)

def sleeve (L : ℕ) (x : ℤ) : Finset ℤ := Finset.Ico (x+1-(L:ℤ)) (x+1)

theorem mem_sleeve {L : ℕ} {x p : ℤ} :
    p∈sleeve L x ↔ p ≤ x ∧ x < p+(L:ℤ) := by
  rw [sleeve,Finset.mem_Ico]
  omega

def liveStarts (L : ℕ) (z : ℤ → Bool) (x : ℤ) : Finset ℤ :=
  (sleeve L x).filter (fun k=>z k=true)

def latest (L : ℕ) (z : ℤ → Bool) (x : ℤ) : Option ℤ :=
  if h : (liveStarts L z x).Nonempty then some ((liveStarts L z x).max' h) else none

theorem latest_spec {L : ℕ} {z : ℤ → Bool} {x k : ℤ} (h : latest L z x=some k) :
    k∈sleeve L x ∧ z k=true ∧ ∀ j∈sleeve L x,z j=true → j ≤ k := by
  unfold latest at h
  split at h
  · rename_i n
    have a := Option.some.inj h
    have kM : k∈liveStarts L z x := a ▸ Finset.max'_mem _ n
    obtain ⟨v,w⟩:=Finset.mem_filter.mp kM
    exact ⟨v,w,fun j jM jz=>a ▸ Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨jM,jz⟩)⟩
  · contradiction

theorem latest_of_max {L : ℕ} {z : ℤ → Bool} {x k : ℤ} (h : k∈sleeve L x)
    (kz : z k=true) (top : ∀ j∈sleeve L x,z j=true → j ≤ k) :
    latest L z x=some k := by
  have m : k ∈ liveStarts L z x := Finset.mem_filter.mpr ⟨h,kz⟩
  have me : (liveStarts L z x).Nonempty := ⟨k,m⟩
  rw [latest,dite_eq_left me]
  congr 1
  apply le_antisymm _ (Finset.le_max' _ _ m)
  have v := Finset.mem_filter.mp (Finset.max'_mem _ me)
  exact top _ v.1 v.2

theorem latest_none_iff {L : ℕ} {z : ℤ → Bool} {x : ℤ} :
    latest L z x=none ↔ ∀ j∈sleeve L x,z j ≠ true := by
  unfold latest
  by_cases m : (liveStarts L z x).Nonempty
  · rw [dite_eq_left m]
    obtain ⟨k,hk⟩:=m
    obtain ⟨h,v⟩:=Finset.mem_filter.mp hk
    exact ⟨fun bad=>by contradiction,fun H=>(H k h v).elim⟩
  · rw [dite_eq_right m]
    exact ⟨fun _ k h kZ=>m ⟨k,Finset.mem_filter.mpr ⟨h,kZ⟩⟩,fun _=>rfl⟩

theorem latest_shift (L : ℕ) (z : ℤ → Bool) (x a : ℤ) :
    latest L z (x+a)=(latest L (shift a z) x).map (fun k=>k+a) := by
  cases h : latest L (shift a z) x with
  | none =>
    change latest L z (x+a)=none
    apply latest_none_iff.mpr
    intro j js
    have H : j-a∈sleeve L x := by
      have v:=mem_sleeve.mpr (show j-a ≤ x ∧ x < (j-a)+(L:ℤ) from by
        have k:=mem_sleeve.mp js; omega)
      exact v
    simpa [shift] using (latest_none_iff.mp h) (j-a) H
  | some k =>
    change latest L z (x+a)=some (k+a)
    obtain ⟨kl,kz,max⟩:=latest_spec h
    refine latest_of_max (mem_sleeve.mpr (by have h:=mem_sleeve.mp kl;omega)) kz ?_
    intro j js jz
    have J : j-a∈sleeve L x := mem_sleeve.mpr (by have h:=mem_sleeve.mp js;omega)
    have eq : shift a z (j-a)=true := by simpa [shift] using jz
    have v:=max (j-a) J eq
    omega

def paintZ (L : ℕ) (z code : ℤ → Bool) (bits : ℤ→ℕ → Bool) (x : ℤ) : Option Bool :=
  match latest L z x with
  | none => none
  | some k => if code k then some (bits k (x-k).toNat) else none

theorem paintZ_shift (L : ℕ) (z code : ℤ → Bool) (bits : ℤ→ℕ → Bool) (x a : ℤ) :
    paintZ L z code bits (x+a)=paintZ L (shift a z) (shift a code) (shift a bits) x := by
  unfold paintZ
  rw [latest_shift]
  cases latest L (shift a z) x with
  | none => rfl
  | some k => simp [shift,show x+a-(k+a)=x-k by omega]

theorem paintZ_some {L : ℕ} {z code : ℤ → Bool} {bits : ℤ→ℕ → Bool} {x : ℤ} {b : Bool} :
    paintZ L z code bits x=some b ↔
      ∃ k∈sleeve L x, z k=true ∧ code k=true ∧ bits k (x-k).toNat=b ∧
        ∀ j∈sleeve L x,z j=true → j ≤ k := by
  constructor
  · intro E
    unfold paintZ at E
    cases H : latest L z x with
    | none => simp [H] at E
    | some k =>
      obtain ⟨m,h,top⟩:=latest_spec H
      by_cases c : code k=true
      · refine ⟨k,m,h,c,?_,top⟩
        simpa [H,c] using E
      · simp [H,c] at E
  · rintro ⟨k,h,c,d,w,t⟩
    simp [paintZ,latest_of_max h c t,d,w]

theorem paintZ_measurable {Ω : Type*} [MeasurableSpace Ω] {L : ℕ} (x : ℤ)
    {z code : Ω→ℤ → Bool} {bits : Ω→ℤ→ℕ → Bool}
    (zm : ∀ k,Measurable (fun w=>z w k)) (cm : ∀ k,Measurable (fun w=>code w k))
    (bm : ∀ k i,Measurable (fun w=>bits w k i)) :
    Measurable (fun w=>paintZ L (z w) (code w) (bits w) x) := by
  have m (b : Bool) : MeasurableSet {w | paintZ L (z w) (code w) (bits w) x=some b} := by
    have E : {w | paintZ L (z w) (code w) (bits w) x=some b} =
        ⋃ k : ℤ, ⋃ (_ : k∈sleeve L x),
          {w | z w k=true}∩{w | code w k=true}∩{w | bits w k (x-k).toNat=b}∩
            (⋂ j : ℤ, ⋂ (_ : j∈sleeve L x),{w | z w j=true → j ≤ k}) := by
      ext w
      simp only [Set.mem_ofPred_eq,Set.mem_iUnion,Set.mem_inter_iff,Set.mem_iInter]
      rw [paintZ_some]
      tauto
    rw [E]
    refine MeasurableSet.iUnion fun k=>MeasurableSet.iUnion fun _=>?_ 
    apply MeasurableSet.inter
    · exact (((zm k) (measurableSet_singleton true)).inter
        ((cm k) (measurableSet_singleton true))).inter ((bm k _) (measurableSet_singleton b))
    · refine MeasurableSet.iInter fun j=>MeasurableSet.iInter fun _=>?_
      by_cases h : j ≤ k
      · simp [h]
      · simp only [h,imp_false]
        exact ((zm j) (measurableSet_singleton true)).compl
  apply measurable_to_countable'
  intro y
  cases y with
  | some b => exact m b
  | none =>
    have E : {w | paintZ L (z w) (code w) (bits w) x=none}=
        (⋃ b : Bool,{w | paintZ L (z w) (code w) (bits w) x=some b})ᶜ := by
      ext w
      cases h : paintZ L (z w) (code w) (bits w) x with
      | none => simp [h]
      | some b => cases b <;> simp [h]
    change MeasurableSet {w | paintZ L (z w) (code w) (bits w) x=none}
    rw [E]
    exact (MeasurableSet.iUnion m).compl

theorem line_index (a : ℤ) {N : ℕ} : Function.Injective (fun i : Fin N=>a+(i.val:ℤ)) := by
  intro i j e
  change a+(i.val:ℤ)=a+(j.val:ℤ) at e
  apply Fin.ext
  omega

/-- Native finite source matching with a real integer translation and a
long enough actual left sleeve. Starts outside the finite crop are not
assigned artificial boundary owners. -/
theorem paintZ_finite_restriction {N L j : ℕ} (jN : j<N) (s : L ≤ j+1) (a : ℤ)
    (z code : ℤ → Bool) (bits : ℤ→ℕ → Bool) :
    paintZ L z code bits (a+(j:ℤ)) =
      paintPrefix L (fun k : Fin N=>z (a+k.val)) (fun k=>code (a+k.val)) (fun k=>bits (a+k.val)) j := by
  let u : Starts N:=fun k=>z (a+k.val)
  let c : Starts N:=fun k=>code (a+k.val)
  let b (k : Fin N) := bits (a+k.val)
  let x:=a+(j:ℤ)
  have locate (i : ℤ) (h : i∈sleeve L x) : ∃ k : Fin N,i=a+k.val := by
    have t:=mem_sleeve.mp h
    have a1 : a ≤ i := by unfold x at t; omega
    have j1 : (i-a).toNat<N := by unfold x at t; omega
    refine ⟨⟨(i-a).toNat,j1⟩,?_⟩
    change i=a+(↑(i-a).toNat:ℤ)
    omega
  have atInt {k : Fin N} (j1 : k.val ≤ j) (j2 : j < k.val+L) :
      a+(k.val:ℤ)∈sleeve L x := mem_sleeve.mpr (by unfold x; omega)
  have corr {k : Fin N} (m : latest L z x=some (a+k.val)) :
      owner u j=some k ∧ j < k.val+L := by
    obtain ⟨M,p,top⟩:=latest_spec m
    have v:=mem_sleeve.mp M
    have lt : j < k.val+L := by unfold x at v; omega
    refine ⟨owner_of_max (by unfold x at v;omega) p (fun i hi kk=>?_ ),lt⟩
    by_contra! n
    have h : a+(i.val:ℤ)∈sleeve L x := atInt hi (by omega)
    have t:=top (a+i.val) h kk
    omega
  have rev {k : Fin N} (m : owner u j=some k) (v : j < k.val+L) :
      latest L z x=some (a+k.val) := by
    obtain ⟨jk,h,top⟩:=owner_spec m
    refine latest_of_max (atInt jk v) h ?_
    intro i hi ii
    obtain ⟨p,rfl⟩:=locate i hi
    have le := (mem_sleeve.mp hi).1
    have kP := top p (by unfold x at le;omega) ii
    omega
  have off (k : Fin N) : (x-(a+(k.val:ℤ))).toNat=j-k.val := by unfold x;omega
  change paintZ L z code bits x=paintPrefix L u c b j
  cases h : latest L z x with
  | none =>
    by_contra! fail
    have B : paintPrefix L u c b j ≠ none := by simpa [paintZ,h,ne_comm] using fail
    obtain ⟨k,m,v,_⟩:=painted_owner B
    rw [rev m v] at h
    contradiction
  | some i =>
    obtain ⟨k,rfl⟩:=locate i (latest_spec h).1
    obtain ⟨m,v⟩:=corr h
    simp [paintZ,h,paintPrefix,m,v,off,u,c,b]

end
end C186AR
