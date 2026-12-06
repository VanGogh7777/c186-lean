module

public import C186AV.Grouping

@[expose] public section
namespace C186Mixed
open Set Finset MeasureTheory C186AR C186AV
open scoped Classical ENNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

/-- Complementary reuse of the same physical-site innovations. -/
def tapeSplice {X : Type*} (h : ℤ) (u v : ℤ→X) : ℤ→X :=
  fun x => if x≤h then u x else v x

def tapePair {X : Type*} (h : ℤ) (p : (ℤ→X)×(ℤ→X)) : (ℤ→X)×(ℤ→X) :=
  (tapeSplice h p.1 p.2, tapeSplice h p.2 p.1)

theorem tape_splice_measurable {X : Type*} [MeasurableSpace X] (h : ℤ) :
    Measurable (fun p : (ℤ→X)×(ℤ→X) => tapeSplice h p.1 p.2) := by
  apply Measurable.of_eval
  intro x
  by_cases hx : x≤h
  · simpa only [tapeSplice,ite_eq_left hx,Function.comp_def] using (measurable_pi_apply x).comp measurable_fst
  · simpa only [tapeSplice,ite_eq_right hx,Function.comp_def] using (measurable_pi_apply x).comp measurable_snd

/-- Exact copy law for dense- or fair-background site innovations, obtained
from the already checked independent layer zipper and measure-preserving
site swaps, not from independence of *rendered* coordinates. -/
theorem native_iid_completion {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (h : ℤ) :
    MeasurePreserving (tapePair h) ((iid ℤ μ).prod (iid ℤ μ)) ((iid ℤ μ).prod (iid ℤ μ)) := by
  let P := iid ℤ μ
  let Q := iid ℤ (μ.prod μ)
  let Z : ((ℤ→X)×(ℤ→X))→ℤ→X×X := rowZip
  let U (w : ℤ→X×X) : (ℤ→X)×(ℤ→X) := (fun x=>(w x).1, fun x=>(w x).2)
  have mZ : Measurable Z := rowZip_measurable
  have mU : Measurable U := (Measurable.of_eval fun x=>measurable_fst.comp (measurable_pi_apply x)).prodMk
    (Measurable.of_eval fun x=>measurable_snd.comp (measurable_pi_apply x))
  have bz : (P.prod P).map Z=Q := row_zip_law (fun _ : ℤ=>μ) (fun _ : ℤ=>μ)
  have bu : Q.map U=P.prod P := by
    rw [←bz,Measure.map_map mU mZ,show U ∘ Z = id by funext p; cases p; rfl,Measure.map_id]
  let swapAt (x : ℤ) (q : X×X) := if x≤h then q else q.swap
  have ms (x : ℤ) : Measurable (swapAt x) := by
    by_cases hx : x≤h
    · simpa only [swapAt,ite_eq_left hx] using (show Measurable (fun q : X×X=>q) from measurable_id)
    · simpa only [swapAt,ite_eq_right hx] using (measurable_swap : Measurable (Prod.swap : X×X→X×X))
  have ls (x : ℤ) : (μ.prod μ).map (swapAt x)=μ.prod μ := by
    by_cases hx : x≤h
    · simp [swapAt,hx,show (fun q : X×X=>q)=id from rfl,Measure.map_id]
    · simpa only [swapAt,ite_eq_right hx] using
        (Measure.measurePreserving_swap (μ:=μ) (ν:=μ)).map_eq
  let V (w : ℤ→X×X) := fun x=>swapAt x (w x)
  have mV : Measurable V := Measurable.of_eval fun x=>(ms x).comp (measurable_pi_apply x)
  have bV : Q.map V=Q := by
    unfold Q iid V
    rw [Measure.infinitePi_map_pi _ ms]
    simp_rw [ls]
  have mF : Measurable (tapePair h : ((ℤ→X)×(ℤ→X))→(ℤ→X)×(ℤ→X)) :=
    (tape_splice_measurable h).prodMk ((tape_splice_measurable h).comp measurable_swap)
  have e : tapePair h ∘ U = U ∘ V := by
    funext w
    apply Prod.ext <;> funext x <;> by_cases hx : x≤h <;> simp [tapePair,tapeSplice,U,V,swapAt,hx]
  refine ⟨mF,?_⟩
  change (P.prod P).map (tapePair h)=P.prod P
  rw [←bu,Measure.map_map mF mU,e,←Measure.map_map mU mV,bV]

/-- The actual original rightmost-start renderer needs only the start flags
on its finite sleeve and the word at its live winner. -/
private theorem mark_eq_of_live_fields {T : ℕ} {x : ℤ} {u v : ℤ→GrainSite T}
    (flags : ∀ s∈sleeve T x,(u s).1=(v s).1)
    (words : ∀ s∈sleeve T x,(u s).1=true → (u s).2=(v s).2) :
    markDense T u x=markDense T v x := by
  cases q : latest T (fun s=>(u s).1) x with
  | none =>
    have vnone : latest T (fun s=>(v s).1) x=none :=
      latest_none_iff.mpr (fun s hs hh =>
        (latest_none_iff.mp q) s hs ((flags s hs).trans hh))
    simp [markDense,paintZ,q,vnone]
  | some s =>
    obtain ⟨hs,on,last⟩ := latest_spec q
    have qv : latest T (fun s=>(v s).1) x=some s :=
      latest_of_max hs ((flags s hs).symm.trans on)
        (fun k hk hv => last k hk ((flags k hk).trans hv))
    simp [markDense,paintZ,q,qv,words s hs on]

def mid (n : ℕ) : ℤ := ((n/2:ℕ):ℤ)

def denseCrossKeys (T n : ℕ) : Finset ℤ :=
  Finset.Ico ((n:ℤ)+1-(T:ℤ)) (mid n+1)

/-- A grain that is live in either original tape, starts on the wrong side and
can enter the actually inspected future. No event for entirely local grains. -/
def denseCrossBad (T n : ℕ) : Set ((ℤ→GrainSite T)×(ℤ→GrainSite T)) :=
  ⋃ s ∈ denseCrossKeys T n,{p | (p.1 s).1=true ∨ (p.2 s).1=true}

theorem dense_cross_bad_measurable (T n : ℕ) : MeasurableSet (denseCrossBad T n) := by
  unfold denseCrossBad
  apply Finset.measurableSet_biUnion
  intro s _
  exact ((measurable_fst.comp ((measurable_pi_apply s).comp measurable_fst))
    (measurableSet_singleton true)).union
    ((measurable_fst.comp ((measurable_pi_apply s).comp measurable_snd))
      (measurableSet_singleton true))

theorem dense_left_literal (T n : ℕ) (p : (ℤ→GrainSite T)×(ℤ→GrainSite T))
    {x : ℤ} (hx : x≤0) : markDense T p.1 x=markDense T (tapePair (mid n) p).1 x := by
  have mh : 0≤mid n := by unfold mid; positivity
  refine mark_eq_of_live_fields (fun s hs=>?_) (fun s hs _=>?_)
  all_goals
    have c : s≤mid n := (mem_sleeve.mp hs).1.trans (hx.trans mh)
    simp [tapePair,tapeSplice,c]

theorem dense_right_literal (T n : ℕ) (p : (ℤ→GrainSite T)×(ℤ→GrainSite T))
    {x : ℤ} (hx : (n:ℤ)≤x) (good : p∉denseCrossBad T n) :
    markDense T p.1 x=markDense T (tapePair (mid n) p).2 x := by
  have safe (s : ℤ) (hs : s∈sleeve T x) (sh : s≤mid n) :
      (p.1 s).1=false ∧ (p.2 s).1=false := by
    have keys : s∈denseCrossKeys T n := by
      unfold denseCrossKeys
      rw [Finset.mem_Ico]
      have t := (mem_sleeve.mp hs).2
      omega
    have e : ¬ ((p.1 s).1=true ∨ (p.2 s).1=true) :=
      fun z=>good (Set.mem_iUnion₂.mpr ⟨s,keys,z⟩)
    simpa only [not_or, Bool.not_eq_true] using e
  refine mark_eq_of_live_fields (fun s hs=>?_) (fun s hs hk=>?_)
  · by_cases sh : s≤mid n
    · obtain ⟨a,b⟩:=safe s hs sh
      simp [tapePair,tapeSplice,sh,a,b]
    · simp [tapePair,tapeSplice,sh]
  · by_cases sh : s≤mid n
    · rw [(safe s hs sh).1] at hk
      contradiction
    · simp [tapePair,tapeSplice,sh]

private theorem single_start_mass {T : ℕ} (θ : UnitRate) (Q : Measure (Grain T))
    [IsProbabilityMeasure Q] (s : ℤ) :
    (iid ℤ (grainPackage θ Q)) {w | (w s).1=true} = ENNReal.ofReal (θ:ℝ) := by
  let P := iid ℤ (grainPackage θ Q)
  let A : Set (GrainSite T) := ({true}:Set Bool) ×ˢ (univ : Set (Grain T))
  have mA : MeasurableSet A := (measurableSet_singleton true).prod MeasurableSet.univ
  have e : {w : ℤ→GrainSite T | (w s).1=true}=(fun w : ℤ→GrainSite T=>w s) ⁻¹' A := by
    ext w
    simp [A]
  rw [e,←Measure.map_apply (measurable_pi_apply s) mA,
    show P.map (fun w=>w s)=grainPackage θ Q from Measure.infinitePi_map_eval _ _]
  unfold A grainPackage
  rw [Measure.prod_prod,measure_univ,mul_one]
  rw [←startCoin_true θ,measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)]

private theorem dense_keys_size (T n : ℕ) : (denseCrossKeys T n).card≤T := by
  have hm : (mid n)≤(n:ℤ) := by unfold mid; omega
  rw [denseCrossKeys,Int.card_Ico]
  omega

/-- Literal dense crossing strip; intensity is the actual iid start lottery,
not a finite-window proxy or a bound on all potentially active sites. -/
theorem native_dense_cross_cost {T : ℕ} (θ : UnitRate) (Q : Measure (Grain T))
    [IsProbabilityMeasure Q] (n : ℕ) :
    let P := iid ℤ (grainPackage θ Q)
    (P.prod P) (denseCrossBad T n) ≤
      if (n:ℤ)<mid n+(T:ℤ) then ENNReal.ofReal (2*(T:ℝ)*(θ:ℝ)) else 0 := by
  dsimp only
  let P := iid ℤ (grainPackage θ Q)
  by_cases h : (n:ℤ)<mid n+(T:ℤ)
  · rw [ite_eq_left h]
    let E (s : ℤ) : Set ((ℤ→GrainSite T)×(ℤ→GrainSite T)) :=
      {p | (p.1 s).1=true ∨ (p.2 s).1=true}
    have one (s : ℤ) : (P.prod P) (E s) ≤ ENNReal.ofReal (2*(θ:ℝ)) := by
      let V : Set (ℤ→GrainSite T) := {w | (w s).1=true}
      have mv : MeasurableSet V := (measurable_fst.comp (measurable_pi_apply s)) (measurableSet_singleton true)
      have e : E s=Prod.fst ⁻¹' V ∪ Prod.snd ⁻¹' V := rfl
      have A : (P.prod P) (Prod.fst ⁻¹' V)=P V := by
        rw [←Measure.map_apply measurable_fst mv,Measure.map_fst_prod,measure_univ,one_smul]
      have B : (P.prod P) (Prod.snd ⁻¹' V)=P V := by
        rw [←Measure.map_apply measurable_snd mv,Measure.map_snd_prod,measure_univ,one_smul]
      rw [e]
      refine (measure_union_le _ _).trans_eq ?_
      rw [A,B,single_start_mass θ Q s,←ENNReal.ofReal_add θ.2.1 θ.2.1]
      congr 1
      ring
    change (P.prod P) (⋃ s ∈ denseCrossKeys T n,E s) ≤ _
    refine (measure_biUnion_finset_le _ _).trans ?_
    calc
      _ ≤ ∑ s ∈ denseCrossKeys T n,ENNReal.ofReal (2*(θ:ℝ)) :=
        Finset.sum_le_sum (fun s _=>one s)
      _ = ENNReal.ofReal (2*((denseCrossKeys T n).card:ℝ)*(θ:ℝ)) := by
        rw [Finset.sum_const,nsmul_eq_mul,←ENNReal.ofReal_natCast,
          ←ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        congr 1
        ring
      _ ≤ _ := ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by exact_mod_cast dense_keys_size T n) (by norm_num)) θ.2.1)
  · rw [ite_eq_right h]
    have e : denseCrossBad T n = ∅ := by
      ext p
      simp only [denseCrossBad,Set.mem_iUnion,Set.mem_ofPred_eq,Set.mem_empty_iff_false,iff_false]
      rintro ⟨s,hs,_⟩
      rw [denseCrossKeys,Finset.mem_Ico] at hs
      omega
    rw [e,measure_empty]

end
end C186Mixed
