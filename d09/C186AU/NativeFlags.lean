module
public import C186AU.FourCount

@[expose] public section


/-! Lift the positive count law through the exact uniform count slices. This
proves four-wise independence, not only a fourth moment, for the actual flags
accepted by the native unconditioned dense grain. -/
namespace C186AU
open Finset MeasureTheory ProbabilityTheory C186AR C186AT
open scoped Classical ENNReal
noncomputable section
set_option linter.unusedSimpArgs false

def trueSites {I : Type*} [Fintype I] (x : I→Bool) : Finset I :=
  univ.filter fun i=>x i=true

def assignment {I : Type*} (s : Finset I) : I→Bool := fun i=>decide (i∈s)

theorem trueSites_mem {I : Type*} [Fintype I] (x : I→Bool) (i : I) :
    i∈trueSites x ↔ x i=true := by simp [trueSites]

def flagSetEquiv (I : Type*) [Fintype I] : (I→Bool)≃Finset I where
  toFun := trueSites
  invFun := assignment
  left_inv x := by funext i;cases h : x i <;> simp [assignment,trueSites_mem,h]
  right_inv s := by ext i;simp [trueSites_mem,assignment]

def weightedSlice (n : ℕ) (w : ℕ→ℝ) (t : Finset (Fin n)) : ℝ :=
  w t.card/(n.choose t.card:ℝ)

theorem uniformSlice_cylinder (n : ℕ) (w : ℕ→ℝ) (s : Finset (Fin n)) :
    (∑ t∈(univ : Finset (Finset (Fin n))).filter (s⊆·),weightedSlice n w t) =
      ∑ k∈Iic n,w k*((k.choose s.card:ℝ)/(n.choose s.card:ℝ)) := by
  let U := (univ : Finset (Finset (Fin n))).filter (s⊆·)
  have domain (t : Finset (Fin n)) : t.card≤n := by simpa using card_le_univ t
  rw [←sum_fiberwise_of_maps_to (s:=U) (t:=Iic n) (g:=Finset.card)
    (fun t _=>mem_Iic.mpr (domain t))]
  apply sum_congr rfl
  intro k hk
  have kn := mem_Iic.mp hk
  have id : U.filter (fun t=>t.card=k)=((univ : Finset (Fin n)).powersetCard k).filter (s⊆·) := by
    ext t
    simp [U,mem_powersetCard,and_comm]
  by_cases sk : s.card≤k
  · have cc := card_filter_powersetCard_subset s (univ : Finset (Fin n)) k (subset_univ _) sk
    rw [card_univ,Fintype.card_fin] at cc
    have E : (∑ t ∈ U.filter (fun t=>t.card=k),weightedSlice n w t) =
        ∑ _t∈U.filter (fun t=>t.card=k), w k/(n.choose k:ℝ) := by
      apply sum_congr rfl
      intro t ht
      unfold weightedSlice
      rw [(mem_filter.mp ht).2]
    rw [E,sum_const,nsmul_eq_mul,id,cc]
    have C : (n.choose k:ℝ)*(k.choose s.card:ℝ) =
        (n.choose s.card:ℝ)*((n-s.card).choose (k-s.card):ℝ) := by
      exact_mod_cast (Nat.choose_mul (n:=n) sk)
    have hn1 : (n.choose k:ℝ)≠0 := by exact_mod_cast (Nat.choose_pos kn).ne'
    have hn2 : (n.choose s.card:ℝ)≠0 := by exact_mod_cast (Nat.choose_pos (sk.trans kn)).ne'
    field_simp
    linear_combination (-w k)*C
  · have E : U.filter (fun t=>t.card=k)=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro t h
      obtain ⟨H,ht⟩ := mem_filter.mp h
      have ss : s⊆t := (mem_filter.mp H).2
      exact sk (ht ▸ card_le_card ss)
    simp [E,Nat.choose_eq_zero_of_lt (lt_of_not_ge sk)]

def sliceWord (n : ℕ) (w : ℕ→ℝ) (x : Fin n→Bool) : ℝ :=
  weightedSlice n w (trueSites x)

theorem sliceWord_law (n : ℕ) (w : ℕ→ℝ) (w0 : ∀ k,0≤w k)
    (w1 : ∑ k∈Iic n,w k=1) : C186F.law (sliceWord n w) := by
  constructor
  · intro x;exact div_nonneg (w0 _) (by positivity)
  · have E : (∑ x : Fin n→Bool,sliceWord n w x) =
        ∑ t : Finset (Fin n),weightedSlice n w t :=
      Fintype.sum_equiv (flagSetEquiv (Fin n)) _ _ (fun _=>rfl)
    have U := uniformSlice_cylinder n w (∅ : Finset (Fin n))
    rw [E]
    simpa using U.trans (by simpa using w1)

def sliceMeasure (n : ℕ) (w : ℕ→ℝ) (w0 : ∀ k,0≤w k)
    (w1 : ∑ k∈Iic n,w k=1) : Measure (Fin n→Bool) :=
  finiteWeight (sliceWord n w) (sliceWord_law n w w0 w1)

instance sliceMeasure_prob (n : ℕ) (w : ℕ→ℝ) (w0 : ∀ k,0≤w k)
    (w1 : ∑ k∈Iic n,w k=1) : IsProbabilityMeasure (sliceMeasure n w w0 w1) := by
  unfold sliceMeasure
  infer_instance

def allFlag {I : Type*} (s : Finset I) : Set (I→Bool) := {x | ∀ i∈s,x i=true}

theorem finiteWeight_event {X : Type*} [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    (w : X→ℝ) (h : C186F.law w) (E : Set X) :
    (finiteWeight w h).real E = ∑ x∈(univ : Finset X).filter (·∈E),w x := by
  let F := (univ : Finset X).filter (·∈E)
  have EQ : (↑F : Set X)=E := by ext x;simp [F]
  calc
    (finiteWeight w h).real E=(finiteWeight w h).real (↑F : Set X) :=
      congrArg (finiteWeight w h).real EQ.symm
    _ = ∑ x∈F,(finiteWeight w h).real {x} := (sum_measureReal_singleton F).symm
    _ = _ := ?_
  apply sum_congr rfl
  intro x _
  exact finiteWeight_singleton w h x

theorem sliceMeasure_cylinder (n : ℕ) (w : ℕ→ℝ) (w0 : ∀ k,0≤w k)
    (w1 : ∑ k∈Iic n,w k=1) (s : Finset (Fin n)) :
    (sliceMeasure n w w0 w1).real (allFlag s) =
      ∑ k∈Iic n,w k*((k.choose s.card:ℝ)/(n.choose s.card:ℝ)) := by
  unfold sliceMeasure
  rw [finiteWeight_event,←uniformSlice_cylinder n w s]
  simp only [sum_filter]
  apply Fintype.sum_equiv (flagSetEquiv (Fin n))
  intro x
  have e : x∈allFlag s ↔ s⊆trueSites x :=
    ⟨fun h i hi=>(trueSites_mem x i).2 (h i hi),fun h i hi=>(trueSites_mem x i).1 (h hi)⟩
  change (if x∈allFlag s then sliceWord n w x else 0)=
    if s⊆trueSites x then weightedSlice n w (trueSites x) else 0
  by_cases h : s⊆trueSites x <;> simp [e,h,sliceWord]

theorem sliceMeasure_endpoint (n : ℕ) (w : ℕ→ℝ) (w0 : ∀ k,0≤w k)
    (w1 : ∑ k∈Iic n,w k=1) :
    (sliceMeasure n w w0 w1).real {fun _=>true}=w n := by
  have t : trueSites (fun _ : Fin n=>true)=univ := by ext i;simp [trueSites_mem]
  rw [sliceMeasure,finiteWeight_singleton,sliceWord,t,weightedSlice,card_univ,Fintype.card_fin,
    Nat.choose_self,Nat.cast_one,div_one]

theorem sliceMeasure_exchangeable (n : ℕ) (w : ℕ→ℝ) (w0 : ∀ k,0≤w k)
    (w1 : ∑ k∈Iic n,w k=1) (e : Equiv.Perm (Fin n)) :
    (sliceMeasure n w w0 w1).map (fun x i=>x (e i))=sliceMeasure n w w0 w1 := by
  apply Measure.ext_of_measureReal_singleton
  intro x
  rw [map_measureReal_apply (measurable_of_finite _) (measurableSet_singleton _)]
  have eq : (fun (z : Fin n→Bool) i=>z (e i)) ⁻¹' {x}={fun i=>x (e.symm i)} := by
    ext z
    simp only [Set.mem_preimage,Set.mem_singleton_iff]
    constructor
    · intro h;funext i;simpa using congrFun h (e.symm i)
    · intro h;funext i;simp [h]
  have es : (trueSites x).map e.toEmbedding=trueSites (fun i=>x (e.symm i)) := by
    ext i
    simp only [mem_map,Equiv.toEmbedding_apply,trueSites_mem]
    constructor
    · rintro ⟨j,hj,rfl⟩;simpa using hj
    · intro hi;exact ⟨e.symm i,hi,e.apply_symm_apply _⟩
  simp only [eq,sliceMeasure,finiteWeight_singleton,sliceWord,weightedSlice,←es,card_map]

theorem allFlag_pi_mass {I : Type*} [Fintype I] (r : UnitRate) (s : Finset I) :
    (Measure.pi (fun _ : I=>startCoin r)).real (allFlag s)=(r:ℝ)^s.card := by
  have e : allFlag s=Set.pi (↑s) (fun _ : I=>({true}:Set Bool)) := by ext x;simp [allFlag,Set.pi]
  rw [e,measureReal_def,Measure.pi_pi_finset,ENNReal.toReal_prod]
  simp only [←measureReal_def,startCoin_true,prod_const]

def mixedFlag {I : Type*} (s t : Finset I) : Set (I→Bool) :=
  {x | (∀ i∈s,x i=true) ∧ (∀ i∈t,x i=false)}

theorem allFlag_determine {I : Type*} [Fintype I] (μ ν : Measure (I→Bool))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (h : ∀ s,μ.real (allFlag s)=ν.real (allFlag s)) :
    μ=ν := by
  have next (s t : Finset I) (i : I) : mixedFlag s (insert i t)=
      mixedFlag s t \ mixedFlag (insert i s) t := by
    ext x
    simp only [mixedFlag,Set.mem_ofPred_eq,Set.mem_sdiff,Finset.forall_mem_insert]
    cases hx : x i <;> simp [hx]
  have C : ∀ t s,μ.real (mixedFlag s t)=ν.real (mixedFlag s t) := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      intro s
      simpa [mixedFlag,allFlag] using h s
    | insert i t _ ih =>
      intro s
      have sub : mixedFlag (insert i s) t⊆mixedFlag s t := by
        intro x hx
        exact ⟨fun j hj=>hx.1 j (mem_insert_of_mem hj),hx.2⟩
      have ms : MeasurableSet (mixedFlag (insert i s) t) := (Set.toFinite _).measurableSet
      rw [next,measureReal_sdiff sub ms,measureReal_sdiff sub ms,ih s,ih (insert i s)]
  apply Measure.ext_of_measureReal_singleton
  intro x
  have T : mixedFlag (trueSites x) (univ \ trueSites x)={x} := by
    ext z
    simp only [mixedFlag,Set.mem_ofPred_eq,Set.mem_singleton_iff]
    constructor
    · intro h
      funext i
      cases E : x i
      · exact h.2 i (by simp [trueSites_mem,E])
      · exact h.1 i ((trueSites_mem x i).2 E)
    · intro E
      subst z
      refine ⟨fun i hi=>(trueSites_mem x i).1 hi,fun i hi=>?_⟩
      have f := (mem_sdiff.mp hi).2
      rw [trueSites_mem] at f
      cases hz : x i <;> simp_all
  rw [←T,C]

theorem four_law_of_slice_test (n : ℕ) (w : ℕ→ℝ) (w0 : ∀ k,0≤w k)
    (w1 : ∑ k∈Iic n,w k=1) (p : UnitRate)
    (h : ∀ r≤4,r≤n → (∑ j∈Iic n,w j*(j.choose r:ℝ))=(n.choose r:ℝ)*(p:ℝ)^r) :
    FourFlagLaw (sliceMeasure n w w0 w1) p := by
  intro s hs
  apply allFlag_determine
  intro t
  rw [allFlag_pi_mass,map_measureReal_apply (measurable_of_finite _) (Set.toFinite _).measurableSet]
  let u := t.map ⟨Subtype.val,Subtype.val_injective⟩
  have eq : (fun (x : Fin n→Bool) (i : s)=>x i.val) ⁻¹' allFlag t=allFlag u := by
    ext x
    simp [u,allFlag]
  have c : u.card=t.card := card_map _
  have ub : u.card≤4 := by
    rw [c]
    exact (by simpa using card_le_univ t : t.card≤s.card).trans hs
  have un : u.card≤n := by simpa using card_le_univ u
  rw [eq,sliceMeasure_cylinder]
  simp_rw [←mul_div_assoc,←sum_div]
  rw [h u.card ub un]
  have z : (n.choose u.card:ℝ)≠0 := by exact_mod_cast (Nat.choose_pos un).ne'
  rw [mul_div_cancel_left₀ _ z,c]

theorem native_exchangeable_rare_flags (n : ℕ) (p : UnitRate)
    (ph : (p:ℝ)≤1/2) (size : (16:ℝ)^2≤(n:ℝ)*(p:ℝ)) :
    ∃ μ : Measure (Fin n→Bool), IsProbabilityMeasure μ ∧ FourFlagLaw μ p ∧
      (∀ e : Equiv.Perm (Fin n),μ.map (fun x i=>x (e i))=μ) ∧
      Real.exp (-128)/128*(p:ℝ)^2/(n:ℝ)^2 ≤ μ.real {fun _=>true} := by
  obtain ⟨L,hL,a,b⟩ := choose_actual_central_width size
  let w := raisedCounts n L (p:ℝ)
  have w0 := raisedCounts_nonneg hL p.2.1 ph a
  have w1 := raisedCounts_total hL p.2.1 ph a
  let μ := sliceMeasure n w w0 w1
  refine ⟨μ,inferInstance,four_law_of_slice_test _ _ _ _ _ (fun r hr hn=>raisedCounts_exact_test (r:=r) hL p.2.1 ph a hr hn),
    sliceMeasure_exchangeable n w w0 w1,?_⟩
  rw [sliceMeasure_endpoint]
  exact raisedCounts_endpoint hL p.2.1 ph a b

end
end C186AU
