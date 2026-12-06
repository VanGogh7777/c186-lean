module
public import C186FairCost.FairTilt
public import C186DenseCost.DensePhysical

@[expose] public section

/-! A typical native mixed word has enough fair-tilted mass in every
deterministically packed batch. Independent readout, not independent
material, produces actual completed-mode multiplicity. -/
noncomputable section
namespace C186FairCost
open Classical Finset MeasureTheory Set C186AJ C186AT C186AR C186AS C186AO C186AV C186BD C186DenseCost
open scoped ENNReal C186AR C186AS
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3300000

private theorem sign_sq (b : Bool) : sign b^2=1 := by cases b <;> norm_num [sign]

private theorem site_cov {P : Measure BinaryLine} [IsProbabilityMeasure P] (hP : FairK P 8)
    {N : ℕ} (a : ℤ) (i j : Fin N) :
    (∫ w,sign (w i)*sign (w j) ∂P.map (view a N))=if i=j then 1 else 0 := by
  rw [integral_map (view_measurable a N).aemeasurable
    (measurable_of_finite (fun w : Fin N→Bool=>sign (w i)*sign (w j))).aestronglyMeasurable]
  by_cases h : i=j
  · subst j
    rw [ite_eq_left rfl]
    have p (x : BinaryLine) : sign (view a N x i)*sign (view a N x i)=1 := by
      rw [←pow_two,sign_sq]
    simp_rw [p,integral_const,probReal_univ,one_smul]
  · rw [ite_eq_right h]
    have ne : a+(i.val:ℤ)≠a+(j.val:ℤ) := by
      intro eq
      apply h
      apply Fin.ext
      omega
    have A := fairK_walsh P hP ({a+(i.val:ℤ),a+(j.val:ℤ)} : Finset ℤ)
      (by simp) (by simp [ne])
    change ∫ x,sign (x (a+(i.val:ℤ)))*sign (x (a+(j.val:ℤ))) ∂P=0
    simpa [ws,Finset.prod_insert,ne] using A

private theorem linear_square {I : Type*} [Fintype I] {P : Measure BinaryLine} [IsProbabilityMeasure P]
    (hP : FairK P 8) {N : ℕ} (a : ℤ) (f : I ↪ Fin N) (c : I→ℝ) :
    (∫ x,(∑ k,c k*sign (x (f k)))^2 ∂P.map (view a N))=∑ k,c k^2 := by
  let μ := P.map (view a N)
  let u := fun k (x : Fin N→Bool)=>sign (x (f k))
  have develop (x : Fin N→Bool) : (∑ k,c k*u k x)^2=
      ∑ k,∑ l,(c k*c l)*(u k x*u l x) := by
    rw [pow_two,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _=>by ring
  change (∫ x,(∑ k,c k*u k x)^2 ∂μ)=_
  simp_rw [develop,integral_finsetSum _ (fun _ _=>Integrable.of_finite),integral_const_mul]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_eq_single k]
  · simp [u,μ,site_cov hP]
    ring
  · intro l _ ne
    have neq : f k≠f l := fun e=>ne (f.injective e).symm
    simp [u,μ,site_cov hP,neq]
  · simp

private def goodScores {N B r m : ℕ} (Q : GuardedBoxes (Fin r×Fin m) N B)
    (E : Set (Fin B→Bool)) : Set (Fin N→Bool) :=
  {x | (∑ i : Fin r,(groupSignal E (fun j=>localWord Q x (i,j)))^2)≤1}

private theorem scores_mass {P : Measure BinaryLine} [IsProbabilityMeasure P]
    (hP : FairK P 8) (a : ℤ) {N B r m : ℕ}
    (m0 : 0<m) (Q : GuardedBoxes (Fin r×Fin m) N B) {E : Set (Fin B→Bool)} (p : 0<baseEvent E) :
    1-(r:ℝ)*(B:ℝ)/(m:ℝ)≤(P.map (view a N)).real (goodScores Q E) := by
  let μ := P.map (view a N)
  have pr : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff (view_measurable a N).aemeasurable).mpr inferInstance
  let c : Fin m×Fin B→ℝ := fun k=>spinScore E k.2/(m:ℝ)
  have mp : (0:ℝ)<m := by exact_mod_cast m0
  let V := fun i : Fin r => fun x : Fin N→Bool=>groupSignal E (fun j=>localWord Q x (i,j))
  have Vmean (i : Fin r) : (∫ x,(V i x)^2 ∂μ)≤(B:ℝ)/(m:ℝ) := by
    let emb : Fin m×Fin B ↪ Fin N := ⟨
      fun k=>boxEmbedding Q ((i,k.1),k.2),
      fun k l eq=>by
        have p := (boxEmbedding Q).injective eq
        have a : k.1=l.1 := congrArg (fun z : (Fin r×Fin m)×Fin B=>z.1.2) p
        have b : k.2=l.2 := congrArg (fun z : (Fin r×Fin m)×Fin B=>z.2) p
        exact Prod.ext a b⟩
    have EQ (x : Fin N→Bool) : V i x=∑ k,c k*sign (x (emb k)) := by
      unfold V groupSignal boxSignal
      rw [Fintype.sum_prod_type,Finset.sum_div]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro k _
      change sign (x (emb (j,k)))*spinScore E k/(m:ℝ)=spinScore E k/(m:ℝ)*sign (x (emb (j,k)))
      ring
    simp_rw [EQ]
    rw [linear_square hP a emb c]
    have cc (k : Fin m×Fin B) : c k^2≤1/(m:ℝ)^2 := by
      unfold c
      rw [div_pow]
      apply div_le_div_of_nonneg_right _ (sq_nonneg (m:ℝ))
      have a := pow_le_pow_left₀ (abs_nonneg _) (spinScore_abs p k.2) 2
      simpa [sq_abs] using a
    apply (Finset.sum_le_sum (s:=Finset.univ) (fun k _=>cc k)).trans_eq
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,nsmul_eq_mul]
    push_cast
    field_simp
  let Y := fun x : Fin N→Bool=>∑ i,(V i x)^2
  let G := goodScores Q E
  have mG : MeasurableSet G := (Set.toFinite G).measurableSet
  have bad : μ.real Gᶜ ≤ ∫ x,Y x ∂μ := by
    rw [←integral_indicator_one mG.compl]
    apply integral_mono (Integrable.of_finite) (Integrable.of_finite)
    intro x
    by_cases h : x∈Gᶜ
    · rw [indicator_of_mem h]
      exact (lt_of_not_ge (show ¬Y x≤1 from h)).le
    · rw [indicator_of_notMem h]
      exact Finset.sum_nonneg fun _ _=>sq_nonneg _
  have mean : (∫ x,Y x ∂μ)≤(r:ℝ)*(B:ℝ)/(m:ℝ) := by
    unfold Y
    rw [integral_finsetSum _ (fun _ _=>Integrable.of_finite)]
    apply (Finset.sum_le_sum fun i _=>Vmean i).trans_eq
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    ring
  have fin := bad.trans mean
  rw [measureReal_compl mG,probReal_univ] at fin
  change 1-(r:ℝ)*(B:ℝ)/(m:ℝ)≤μ.real G
  linarith only [fin]

private theorem batch_rank {N B r m : ℕ} (m0 : 0<m) (Q : GuardedBoxes (Fin r×Fin m) N B)
    {γ u v t s : ℝ} (g0 : 0≤γ) (g1 : γ≤1/2) (small : 2*(B:ℝ)*γ^2≤1)
    (margin : 2*Real.exp (-s)^2≤Real.exp (-t)^2) (x : Fin N→Bool)
    {E : Set (Fin B→Bool)} (Es : E={y | Completed u v s y}) (p : 0<baseEvent E)
    (g : x∈goodScores Q E) :
    (1-Real.exp (-((m:ℝ)*baseEvent E*Real.exp (-2))))^r ≤
      observedTail γ u v t r x := by
  let z := fun i j=>localWord Q x (i,j)
  let q := (m:ℝ)*baseEvent E*Real.exp (-2)
  let f := fun i j=>probWord γ (z i j) E
  have γ1 : γ≤1 := g1.trans (by norm_num)
  have q0 : 0≤q := by unfold q; positivity
  have scores (i : Fin r) : |groupSignal E (z i)|≤1 := by
    have h : (groupSignal E (z i))^2≤1 := by
      apply (Finset.single_le_sum (s:=Finset.univ) (fun (j : Fin r) _=>sq_nonneg (groupSignal E (z j))) (Finset.mem_univ i)).trans
      exact g
    exact abs_le_of_sq_le_sq (by simpa only [one_pow] using h) (by norm_num)
  have groups (i : Fin r) : q≤∑ j,f i j := by
    apply le_trans _ (group_tilt m0 p g0 g1 (z i))
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.exp_le_exp.mpr
    have c := (abs_le.mp (scores i)).1
    have cc := mul_le_mul_of_nonneg_left c g0
    linarith only [cc,small,g1]
  have laws (i : Fin r) (j : Fin m) := physical_channel_law g0 γ1 (z i j)
  have unit (i : Fin r) (j : Fin m) : f i j∈Icc (0:ℝ) 1 := by
    have H := laws i j
    refine ⟨C186AL.event_nonneg H E,?_⟩
    have l := C186AL.complement_event H E
    have h := C186AL.event_nonneg H Eᶜ
    change C186AL.event (C186AK.kernel γ (z i j)) E≤1
    linarith only [l,h]
  have hit (i : Fin r) : 1-Real.exp (-q)≤1-(∏ j : Fin m,(1-f i j)) := by
    apply sub_le_sub_left _ _
    calc
      _≤∏ j,Real.exp (-f i j) :=
        Finset.prod_le_prod₀ (fun j _=>sub_nonneg.mpr (unit i j).2)
          (fun j _=>by linarith only [Real.add_one_le_exp (-f i j)])
      _=Real.exp (-(∑ j,f i j)) := by rw [←Real.exp_sum,Finset.sum_neg_distrib]
      _≤_ := Real.exp_le_exp.mpr (neg_le_neg (groups i))
  have hitAll : (1-Real.exp (-q))^r≤∏ i : Fin r,(1-(∏ j : Fin m,(1-f i j))) := by
    have F : (∏ _ : Fin r,(1-Real.exp (-q)))=(1-Real.exp (-q))^r := by simp
    rw [←F]
    exact Finset.prod_le_prod₀ (fun _ _=>sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr q0)))
      (fun i _=>hit i)
  let A : Set ((Fin r×Fin m)→Fin B→Bool) := {w | ∀ i,∃ j,Completed u v s (w (i,j))}
  let A₀ : Set (Fin N→Bool) := {w | allHit Q u v s w}
  have batchLaw : C186AL.event (C186AK.kernel γ x) A₀=∏ i : Fin r,(1-(∏ j : Fin m,(1-f i j))) := by
    have step := true_boxes_expectation g0 γ1 Q x (fun w=>if w∈A then (1:ℝ) else 0)
    have h (y : Fin N→Bool) : (if (fun j=>localWord Q y j)∈A then (1:ℝ) else 0)=
        (if y∈A₀ then 1 else 0) := by
      have e : (fun j=>localWord Q y j)∈A ↔ y∈A₀ := Iff.rfl
      by_cases a : y∈A₀
      · simp [a,e.mpr a]
      · have ne : (fun j=>localWord Q y j)∉A := fun he=>a (e.mp he)
        rw [ite_eq_right ne,ite_eq_right a]
    simp_rw [h] at step
    have law : C186AL.event (C186AK.kernel γ x) A₀=
        C186AL.event (C186AL.independent (boxLaw γ x Q)) A := by
      unfold C186AL.event
      convert step using 2
      funext y
      split_ifs <;> rfl
    rw [law]
    have eq := batch_factor (boxLaw γ x Q) (fun _ y=>Completed u v s y)
      (fun ij=>physical_channel_law g0 γ1 (localWord Q x ij))
    rw [←Es] at eq
    exact eq
  rw [←batchLaw] at hitAll
  exact hitAll.trans (event_mono (physical_channel_law g0 γ1 x)
    (fun y hy=>by
      have h := batches_force_actual_rank Q u v (Real.exp_pos (-t)).le margin (x:=y) hy
      change r≤countLow u v (Real.exp (-t)) y
      simpa only [Fintype.card_fin] using h))

/-- Actual near-erasure rank lower, with only pairwise native material
moments and true independent readout. Good scores are averaged without
letting the observer see or choose boxes after seeing the latent field. -/
theorem native_fair_finite_lower {P : Measure BinaryLine} [IsProbabilityMeasure P]
    (hP : FairK P 8) (a : ℤ) {N B r m : ℕ} (m0 : 0<m)
    (Q : GuardedBoxes (Fin r×Fin m) N B) (size : (r:ℝ)*(B:ℝ)/(m:ℝ)≤1/2)
    {γ u v t s : ℝ} (g0 : 0≤γ) (g1 : γ≤1/2) (small : 2*(B:ℝ)*γ^2≤1)
    (margin : 2*Real.exp (-s)^2≤Real.exp (-t)^2)
    (p : 0<trialProb 0 u v s B) :
    (1/2)*(1-Real.exp (-((m:ℝ)*trialProb 0 u v s B*Real.exp (-2))))^r≤
      (actualObservedWindow (P.map (view a N)) γ).real {x | r≤countLow u v (Real.exp (-t)) x} := by
  let μ := P.map (view a N)
  have Pmap : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff (view_measurable a N).aemeasurable).mpr inferInstance
  let E : Set (Fin B→Bool) := {x | Completed u v s x}
  let G := goodScores Q E
  let L := (1-Real.exp (-((m:ℝ)*baseEvent E*Real.exp (-2))))^r
  have Ln : 0≤L := by
    have pos : 0<baseEvent E := p
    unfold L
    apply pow_nonneg
    exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
  have b : (1/2:ℝ)≤μ.real G := (show (1/2:ℝ)≤1-(r:ℝ)*(B:ℝ)/(m:ℝ) by linarith only [size]).trans
    (scores_mass hP a m0 Q p)
  have γ1 : γ≤1 := g1.trans (by norm_num)
  have Eme : MeasurableSet G := (Set.toFinite G).measurableSet
  have integr : μ.real G*L≤∫ x,observedTail γ u v t r x ∂μ := by
    rw [←show (∫ x,G.indicator (fun _=>L) x ∂μ)=μ.real G*L from
      (integral_indicator_const _ Eme).trans (smul_eq_mul _ _)]
    apply integral_mono Integrable.of_finite Integrable.of_finite
    intro x
    by_cases h : x∈G
    · rw [indicator_of_mem h]
      exact batch_rank m0 Q g0 g1 small margin x rfl p h
    · rw [indicator_of_notMem h]
      exact (observedTail_unit g0 γ1 u v t r x).1
  exact ((mul_le_mul_of_nonneg_right b Ln).trans integr).trans_eq
    (actual_observed_event μ g0 γ1 _).symm

end C186FairCost
