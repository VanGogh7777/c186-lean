module
public import C186AU.DenseActivation

@[expose] public section


/-! Native two-sided start event for one undisturbed covering grain, with
its own independent payload. No restriction is placed on starts outside
the actual finite influence strip. -/
namespace C186AU
open Finset MeasureTheory ProbabilityTheory C186AR C186AT
open scoped Classical ENNReal C186AR
noncomputable section
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000

def coveringStarts (T N : ℕ) (a : ℤ) : Finset ℤ :=
  Finset.Ico (a+(N:ℤ)-T) (a+1)

def soleStart (T N : ℕ) (a k : ℤ) : Set BinaryLine :=
  Set.pi (↑(denseStrip T N a) : Set ℤ) (fun i=>{decide (i=k)})

theorem soleStart_measurable (T N : ℕ) (a k : ℤ) : MeasurableSet (soleStart T N a k) :=
  (measurableSet_pi (denseStrip T N a).countable_toSet).2 (.inl fun _ _=>measurableSet_singleton _)

theorem covering_starts_subset {T N : ℕ} {a : ℤ} (hn : 0<N) :
    coveringStarts T N a⊆denseStrip T N a := by
  intro k h
  simp only [coveringStarts,denseStrip,Finset.mem_Ico] at h ⊢
  omega

theorem covering_starts_card {T N : ℕ} (h : N≤T) (a : ℤ) :
    (coveringStarts T N a).card=T-N+1 := by
  rw [coveringStarts,Int.card_Ico]
  omega

theorem dense_strip_exact_card {T N : ℕ} (T0 : 0<T) (N0 : 0<N) (a : ℤ) :
    (denseStrip T N a).card=T+N-1 := by
  rw [denseStrip,Int.card_Ico]
  omega

theorem soleCover_latest {T N : ℕ} {a k x : ℤ} {z : BinaryLine}
    (h : k∈coveringStarts T N a) (e : z∈soleStart T N a k)
    (hx : a≤x ∧ x<a+(N:ℤ)) :
    latest T z x=some k := by
  have kH := Finset.mem_Ico.mp h
  have inS (j : ℤ) (hj : j∈sleeve T x) : j∈denseStrip T N a := by
    have d := mem_sleeve.mp hj
    apply Finset.mem_Ico.mpr
    omega
  have ks : k∈sleeve T x := mem_sleeve.mpr (by omega)
  refine latest_of_max ks ?_ ?_
  · have g := e k (inS k ks)
    simpa using g
  · intro j sj jz
    have g := e j (inS j sj)
    by_contra! E
    simp [show j≠k by omega,jz] at g

theorem soleCover_reads {T N : ℕ} {a k : ℤ} {z : BinaryLine} {w : ℤ→Grain T}
    (h : k∈coveringStarts T N a) (e : z∈soleStart T N a k) (x : ℤ)
    (hx : a≤x ∧ x<a+(N:ℤ)) :
    denseRead z w x=some (valueAt (w k) (x-k).toNat) := by
  simp [denseRead,paintZ,soleCover_latest h e hx]

theorem startCoin_false (θ : UnitRate) : (startCoin θ).real {false}=1-(θ:ℝ) := by
  have e : ({false}:Set Bool)=({true}:Set Bool)ᶜ := by ext b;cases b <;> simp
  rw [e,measureReal_compl (measurableSet_singleton _),probReal_univ,startCoin_true]

theorem soleStart_mass {T N : ℕ} (T0 : 0<T) (N0 : 0<N) (a k : ℤ)
    (kC : k∈coveringStarts T N a) (θ : UnitRate) :
    (iid ℤ (startCoin θ)).real (soleStart T N a k) =
      (θ:ℝ)*(1-(θ:ℝ))^(T+N-2) := by
  let R := denseStrip T N a
  have hs : k∈R := covering_starts_subset N0 kC
  unfold iid soleStart
  rw [measureReal_def,Measure.infinitePi_pi _ (fun i _=>measurableSet_singleton _),
    ENNReal.toReal_prod,←Finset.mul_prod_erase _ _ hs]
  simp only [decide_true,←measureReal_def,startCoin_true]
  have sub (i : ℤ) (hi : i∈R.erase k) : decide (i=k)=false :=
    decide_eq_false ((Finset.mem_erase.mp hi).1)
  rw [prod_congr rfl (fun i hi=>by rw [sub i hi,startCoin_false]),
    prod_const,card_erase_of_mem hs,dense_strip_exact_card T0 N0,show T+N-1-1=T+N-2 by omega]

theorem dense_cover_payload_bound {T N : ℕ} (hn : 0<N) (hfit : N≤T) (a : ℤ) (θ : UnitRate)
    (Q : Measure (Grain T)) [IsProbabilityMeasure Q] (E : ℤ→Set (Grain T))
    (A : Set MarkedLine) (mA : MeasurableSet A) (b : ℝ) (_b0 : 0≤b)
    (pay : ∀ k∈coveringStarts T N a,b≤Q.real (E k))
    (success : ∀ k∈coveringStarts T N a,∀ z∈soleStart T N a k,∀ w : ℤ→Grain T,
      w k∈E k → denseRead z w∈A) :
    ((T-N+1:ℕ):ℝ)*((θ:ℝ)*(1-(θ:ℝ))^(T+N-2))*b ≤ (denseLaw T θ Q).real A := by
  let W := (iid ℤ (startCoin θ)).prod (iid ℤ Q)
  let O := coveringStarts T N a
  let G (k : ℤ) := (soleStart T N a k) ×ˢ ((fun w : ℤ→Grain T=>w k) ⁻¹' E k)
  have ms (k : ℤ) : MeasurableSet (G k) :=
    (soleStart_measurable T N a k).prod ((measurable_pi_apply k) ((Set.toFinite _).measurableSet))
  have distinct : Set.PairwiseDisjoint (↑O) G := by
    intro k hk l hl neq
    refine Set.disjoint_left.mpr ?_
    intro x hx hy
    have hR : k∈denseStrip T N a := covering_starts_subset hn hk
    have s := hx.1 k hR
    have t := hy.1 k hR
    simp [G,soleStart,neq] at s t
    simp [s] at t
  have id : (denseLaw T θ Q) = W.map (fun x=>denseRead x.1 x.2) := by
    unfold denseLaw
    change (iid ℤ ((startCoin θ).prod Q)).map (markDense T)=_
    rw [←zipper_iid,Measure.map_map (markDense_measurable _) zipper_measurable]
    rfl
  have meas : Measurable (fun x : BinaryLine×(ℤ→Grain T)=>denseRead x.1 x.2) :=
    (markDense_measurable T).comp zipper_measurable
  have incl : (⋃ k∈O,G k)⊆(fun x=>denseRead x.1 x.2)⁻¹' A := by
    intro x hx
    obtain ⟨k,hk,xk⟩ := Set.mem_iUnion₂.mp hx
    exact success k hk x.1 xk.1 x.2 xk.2
  have single (k : ℤ) (hk : k∈O) :
      (θ:ℝ)*(1-(θ:ℝ))^(T+N-2)*b ≤ W.real (G k) := by
    unfold W G
    rw [measureReal_prod_prod,soleStart_mass (by omega) hn _ _ hk]
    rw [←map_measureReal_apply (measurable_pi_apply _) (Set.toFinite _).measurableSet,
      iid,Measure.infinitePi_map_eval]
    exact mul_le_mul_of_nonneg_left (pay k hk) (mul_nonneg θ.2.1 (pow_nonneg (by linarith [θ.2.2]) _))
  rw [id,map_measureReal_apply meas mA]
  have sumMeasure := measureReal_biUnion_finset distinct (fun _ _=>ms _) (fun _ _=>measure_ne_top W _)
  calc
    _ = ∑ k∈O, (θ:ℝ)*(1-(θ:ℝ))^(T+N-2)*b := by
      rw [sum_const,nsmul_eq_mul,covering_starts_card hfit]
      ring
    _ ≤ ∑ k∈O,W.real (G k) := sum_le_sum single
    _ = _ := sumMeasure.symm
    _ ≤ _ := measureReal_mono incl (measure_ne_top W _)

theorem single_cover_lower_scale {T N : ℕ} (hn : 0<N) (hT : 2*N≤T)
    (θ : UnitRate) (small : ((T+N:ℕ):ℝ)*(θ:ℝ)≤1/2) :
    (T:ℝ)*(θ:ℝ)/4 ≤
      ((T-N+1:ℕ):ℝ)*((θ:ℝ)*(1-(θ:ℝ))^(T+N-2)) := by
  have card : (T:ℝ)/2≤((T-N+1:ℕ):ℝ) := by
    rw [Nat.cast_add,Nat.cast_sub (by omega),Nat.cast_one]
    have ne : (2:ℝ)*(N:ℝ)≤T := by exact_mod_cast hT
    linarith
  have down : 1/2≤(1-(θ:ℝ))^(T+N-2) := by
    have Bern := one_add_mul_le_pow (a:=-(θ:ℝ)) (by linarith [θ.2.2]) (T+N-2)
    rw [←sub_eq_add_neg] at Bern
    have hl : ((T+N-2:ℕ):ℝ)≤((T+N:ℕ):ℝ) := by exact_mod_cast Nat.sub_le (T+N) 2
    nlinarith [mul_le_mul_of_nonneg_right hl θ.2.1]
  calc
    _ = ((T:ℝ)/2)*((θ:ℝ)*(1/2)) := by ring
    _ ≤ _ := mul_le_mul card (mul_le_mul_of_nonneg_left down θ.2.1)
      (mul_nonneg θ.2.1 (by norm_num)) (by positivity)

end
end C186AU
