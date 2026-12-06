module
public import C186AT.Dense

@[expose] public section


/-! The dense finite-grain proof keeps exactly the original four-wise
input flags. Their rare exchangeable endpoint mass is a separate result,
not needed for or inferred from preservation. -/
namespace C186AT
open Set Finset MeasureTheory ProbabilityTheory C186AR C186AS
open scoped Classical ENNReal C186AR C186AS
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 5200000

local instance grainPrimeTwo : Fact (Nat.Prime 2) := ⟨by decide⟩

abbrev Coeff (q : ℕ) := BinaryField q×HighWord q

def coeffLaw (q : ℕ) : Measure (Coeff q) := (uniformField q).prod (uniformAnyHigh q)
instance coeffLaw_prob (q : ℕ) : IsProbabilityMeasure (coeffLaw q) := by unfold coeffLaw;infer_instance

def coeffZero (q : ℕ) : Set (Coeff q) := {0}

theorem coeffZero_measurable (q : ℕ) : MeasurableSet (coeffZero q) := measurableSet_singleton _

def coeffFlagRate (q : ℕ) : UnitRate :=
  ⟨(coeffLaw q).real (coeffZero q),ENNReal.toReal_nonneg,by
    calc
      _ ≤ (coeffLaw q).real Set.univ := measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)
      _ = _ := probReal_univ⟩

theorem coeff_rate_exact {q S : ℕ} (hq : 0 < q) (hS : S=2^q) :
    (coeffFlagRate q:ℝ)=1/(S:ℝ)^4 := by
  have H (t : BinaryField q) : (uniformField q).real {t}=1/(S:ℝ) := by
    unfold uniformField
    rw [measureReal_def,Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ _),
      Finset.card_univ,show Fintype.card (BinaryField q)=S by
        rw [Fintype.card_eq_nat_card,hS,GaloisField.card 2 q hq.ne']]
    rw [ENNReal.toReal_inv,ENNReal.toReal_natCast,one_div]
  have ha : (uniformAnyHigh q).real {0}=1/(S:ℝ)^3 := by
    rw [measureReal_def,anyHigh_zero hq hS,ENNReal.toReal_inv,ENNReal.toReal_pow,
      ENNReal.toReal_natCast,one_div]
  change (coeffLaw q).real {0}=_
  unfold coeffLaw
  rw [show ({0}:Set (Coeff q))=({0}:Set (BinaryField q))×ˢ({0}:Set (HighWord q)) from by
    ext x
    simp [Prod.ext_iff]]
  rw [measureReal_prod_prod,H,ha]
  ring

theorem coeffComplement_mass_positive (q : ℕ) (hq : 0 < q) :
    (coeffLaw q) (coeffZero q)ᶜ≠0 := by
  have p := coeff_rate_exact hq (S:=2^q) rfl
  have k : (1:ℝ) < (↑(2^q:ℕ):ℝ)^4 := by
    have h : (1:ℝ) < (↑(2^q:ℕ):ℝ) := by
      exact_mod_cast (one_lt_pow₀ (show (1:ℕ) < 2 from by decide) hq.ne')
    exact one_lt_pow₀ h (by decide)
  have h1 : (coeffFlagRate q:ℝ) < 1 := by rw [p];exact (div_lt_one (by positivity)).2 k
  have H : (coeffLaw q).real (coeffZero q)ᶜ=1-(coeffFlagRate q:ℝ) := by
    rw [measureReal_compl (coeffZero_measurable q),probReal_univ];rfl
  intro E
  rw [measureReal_def,E,ENNReal.toReal_zero] at H
  linarith

def coeffNonzero (q : ℕ) : Measure (Coeff q) :=
  ((coeffLaw q) (coeffZero q)ᶜ)⁻¹ • (coeffLaw q).restrict (coeffZero q)ᶜ

theorem coeffNonzero_prob (q : ℕ) (hq : 0 < q) : IsProbabilityMeasure (coeffNonzero q) := by
  constructor
  unfold coeffNonzero
  rw [Measure.smul_apply,smul_eq_mul,Measure.restrict_apply_univ,mul_comm]
  exact ENNReal.mul_inv_cancel (coeffComplement_mass_positive q hq) (measure_ne_top _ _)

theorem coeff_decomp (q : ℕ) (hq : 0 < q) :
    coeffLaw q=(coeffLaw q) (coeffZero q) • Measure.dirac 0+
      (coeffLaw q) (coeffZero q)ᶜ • coeffNonzero q := by
  calc
    _ = (coeffLaw q).restrict (coeffZero q)+(coeffLaw q).restrict (coeffZero q)ᶜ :=
      (Measure.restrict_add_restrict_compl (μ:=coeffLaw q) (coeffZero_measurable q)).symm
    _ = _ := by
      congr 1
      · change (coeffLaw q).restrict ({0}:Set (Coeff q))=
          (coeffLaw q) ({0}:Set (Coeff q)) • Measure.dirac 0
        exact Measure.restrict_singleton (coeffLaw q) (0:Coeff q)
      · unfold coeffNonzero
        rw [smul_smul,ENNReal.mul_inv_cancel (coeffComplement_mass_positive q hq) (measure_ne_top _ _),one_smul]

def denseCodec {q S : ℕ} (a : Fin S≃BinaryField q) (bit : BinaryRead q)
    (ν : Measure (Coeff q)) : Measure (Grain S) :=
  (fairCoin.prod ν).map (fun x=>actualOddWord a bit x.1 x.2.1 x.2.2)

instance denseCodec_prob {q S : ℕ} (a : Fin S≃BinaryField q) (bit : BinaryRead q)
    (ν : Measure (Coeff q)) [IsProbabilityMeasure ν] : IsProbabilityMeasure (denseCodec a bit ν) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_of_finite _).aemeasurable).2 inferInstance

theorem denseCodec_odd {q S : ℕ} (a : Fin S≃BinaryField q) (bit : BinaryRead q)
    (ν : Measure (Coeff q)) (s : Finset (Fin S)) (h : Odd s.card) :
    moment (denseCodec a bit ν) s=0 := by
  unfold moment denseCodec
  rw [integral_map (measurable_of_finite _).aemeasurable (ws_measurable s).aestronglyMeasurable]
  apply cancel_integral (fairCoin_flip_preserving.prod (MeasurePreserving.id ν)) (measurable_of_finite _)
  intro w
  change ws s (actualOddWord a bit (!w.1) w.2.1 w.2.2)=-ws s (actualOddWord a bit w.1 w.2.1 w.2.2)
  have card : (s.card:ZMod 2)=1 := by
    obtain ⟨k,hk⟩:=h
    have E : s.card=2*k+1 := by omega
    rw [E,Nat.cast_add,Nat.cast_mul,show (↑(2:ℕ):ZMod 2)=0 from rfl,zero_mul,zero_add,Nat.cast_one]
  simp only [actual_word_walsh_phase,card,one_mul]
  cases b : w.1 <;> simp [b,boolParity,phase_add,phase_one]

theorem native_dense_leaf_eight {q S : ℕ} (a : Fin S≃BinaryField q) (bit : BinaryRead q) (hb : bit≠0)
    (hq : 0 < q) (s : Finset (Fin S)) (hn : s.Nonempty) (h8 : s.card ≤ 8) :
    bmean (coeffFlagRate q) (fun b=>moment
      (denseCodec a bit (if b then Measure.dirac 0 else coeffNonzero q)) s)=0 := by
  let _ := coeffNonzero_prob q hq
  let μ := coeffLaw q
  let test := fun c : Coeff q=>∫ A,ws s (actualOddWord a bit A c.1 c.2) ∂fairCoin
  have F (ν : Measure (Coeff q)) [IsProbabilityMeasure ν] :
      moment (denseCodec a bit ν) s=∫ c,test c ∂ν := by
    unfold moment denseCodec
    rw [integral_map (measurable_of_finite _).aemeasurable (ws_measurable s).aestronglyMeasurable,
      integral_prod_symm _ Integrable.of_finite]
  have nul : (∫ c,test c ∂μ)=0 := by
    rw [←F μ]
    exact literal_code_eight_walsh a bit hb s hn h8
  have H := integral_add_measure (f:=test)
    (μ:= μ (coeffZero q) • Measure.dirac 0) (ν:= μ (coeffZero q)ᶜ • coeffNonzero q)
    (Integrable.of_finite.smul_measure (measure_ne_top μ _))
    (Integrable.of_finite.smul_measure (measure_ne_top μ _))
  have C : (∫ c,test c ∂μ)=
      μ.real (coeffZero q)*(∫ c,test c ∂Measure.dirac 0)+
      μ.real (coeffZero q)ᶜ*(∫ c,test c ∂coeffNonzero q) := by
    have E : μ=μ (coeffZero q) • Measure.dirac 0+μ (coeffZero q)ᶜ • coeffNonzero q := coeff_decomp q hq
    calc
      _ = ∫ c,test c ∂(μ (coeffZero q) • Measure.dirac 0+μ (coeffZero q)ᶜ • coeffNonzero q) :=
        congrArg (fun m=>∫ c,test c ∂m) E
      _ = _ := by rw [H,integral_smul_measure,integral_smul_measure];rfl
  rw [nul,measureReal_compl (coeffZero_measurable _),probReal_univ,
    ←F (Measure.dirac (0:Coeff q)),←F (coeffNonzero q)] at C
  unfold bmean
  simp only [Bool.false_eq_true,Bool.true_eq,ite_false,ite_true]
  rw [add_comm]
  exact C.symm

def FourFlagLaw {I : Type*} (μ : Measure (I → Bool)) (p : UnitRate) : Prop :=
  ∀ s : Finset I,s.card ≤ 4 → 
    μ.map (fun (w : I → Bool) (i : s)=>w i.val)=Measure.pi (fun _ : s=>startCoin p)

theorem four_flags_factor {I : Type*} (μ : Measure (I → Bool)) (p : UnitRate) (h : FourFlagLaw μ p)
    (s : Finset I) (small : s.card ≤ 4) (f : I → Bool → ℝ) :
    (∫ x,∏ i∈s,f i (x i) ∂μ)=∏ i∈s,bmean p (f i) := by
  let r := fun (w : I → Bool) (i : s)=>w i.val
  let g := fun y : s → Bool=>∏ i : s,f i.val (y i)
  have mr : Measurable r := Measurable.of_eval (fun _=>measurable_pi_apply _)
  have H (x : I → Bool) : ∏ i∈s,f i (x i)=g (r x) := by
    unfold g r
    rw [Finset.univ_eq_attach]
    exact (Finset.prod_attach s (fun i=>f i (x i))).symm
  simp_rw [H]
  rw [←integral_map mr.aemeasurable (measurable_of_finite g).aestronglyMeasurable,h s small]
  unfold g
  rw [integral_fintype_prod_eq_prod]
  simp_rw [coin_bmean]
  rw [Finset.univ_eq_attach]
  exact Finset.prod_attach s (fun i=>bmean p (f i))

def denseLeafFlagWord {q S : ℕ} (a : Fin S≃BinaryField q) (bit : BinaryRead q)
    (b : Bool) : Measure (Grain S) :=
  denseCodec a bit (if b then Measure.dirac 0 else coeffNonzero q)

theorem denseLeafFlagWord_prob {q S : ℕ} (a : Fin S≃BinaryField q) (bit : BinaryRead q)
    (hq : 0 < q) (b : Bool) : IsProbabilityMeasure (denseLeafFlagWord a bit b) := by
  let _ := coeffNonzero_prob q hq
  cases b <;> unfold denseLeafFlagWord <;> simp only [Bool.false_eq_true,Bool.true_eq,ite_false,ite_true]
  all_goals infer_instance

def nativeGrainLaw {q S B T : ℕ} (a : Fin S≃BinaryField q) (bit : BinaryRead q) (hq : 0 < q)
    (tile : Fin T≃Fin B×Fin S) (μ : Measure (Fin B → Bool)) [IsProbabilityMeasure μ] :
    Measure (Grain T) := by
  let _ (b : Bool) := denseLeafFlagWord_prob a bit hq b
  refine (μ.prod (iid (Fin B) ((denseLeafFlagWord a bit true).prod (denseLeafFlagWord a bit false)))).map ?_
  exact fun w i=>let j:=tile i; (if w.1 j.1 then (w.2 j.1).1 else (w.2 j.1).2) j.2

instance nativeGrainLaw_prob {q S B T : ℕ} (a : Fin S≃BinaryField q) (bit : BinaryRead q) (hq : 0 < q)
    (tile : Fin T≃Fin B×Fin S) (μ : Measure (Fin B → Bool)) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (nativeGrainLaw a bit hq tile μ) := by
  let _ (b : Bool) := denseLeafFlagWord_prob a bit hq b
  unfold nativeGrainLaw
  exact (Measure.isProbabilityMeasure_map_iff (measurable_of_finite _).aemeasurable).2 inferInstance

theorem native_eight_dense_grain {q S B T : ℕ} (a : Fin S≃BinaryField q) (bit : BinaryRead q) (hb : bit≠0)
    (hq : 0 < q) (tile : Fin T≃Fin B×Fin S) (μ : Measure (Fin B → Bool)) [IsProbabilityMeasure μ]
    (flags : FourFlagLaw μ (coeffFlagRate q)) :
    FiniteWalsh8 (nativeGrainLaw a bit hq tile μ) := by
  intro s hn h8
  let own := fun x : Fin T=>(tile x).1
  let pos := fun x : Fin T=>(tile x).2
  let J := s.image own
  let fiber := fun j=>(s.filter fun x=>own x=j)
  let positions := fun j=>(fiber j).image pos
  have inj (j : Fin B) : Set.InjOn pos (fiber j:Set (Fin T)) := by
    intro x hx y hy e
    apply tile.injective
    apply Prod.ext
    · exact (Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm
    · exact e
  have ct (j : Fin B) : (positions j).card=(fiber j).card := Finset.card_image_of_injOn (inj j)
  have summ : ∑ j∈J,(positions j).card=s.card := by
    simp_rw [ct]
    exact (Finset.card_eq_sum_card_fiberwise (fun i hi=>Finset.mem_image_of_mem _ hi)).symm
  have ne (j : Fin B) (hj : j∈J) : (positions j).Nonempty := by
    obtain ⟨x,hm,ex⟩:=Finset.mem_image.mp hj
    exact ⟨pos x,Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hm,ex⟩)⟩
  let _ (b : Bool) := denseLeafFlagWord_prob a bit hq b
  let P:= (denseLeafFlagWord a bit true).prod (denseLeafFlagWord a bit false)
  let FF := fun (w : (Fin B → Bool)×(Fin B → Grain S×Grain S)) (i : Fin T)=>
    let j := tile i
    (if w.1 j.1 then (w.2 j.1).1 else (w.2 j.1).2) j.2
  have E (w : (Fin B → Bool)×(Fin B → Grain S×Grain S)) : ws s (FF w)=
      ∏ j∈J,ws (positions j) (if w.1 j then (w.2 j).1 else (w.2 j).2) := by
    unfold ws
    rw [←Finset.prod_fiberwise_of_maps_to (t:=J) (g:=own) (fun _ h=>Finset.mem_image_of_mem _ h)]
    apply Finset.prod_congr rfl
    intro j _
    unfold positions
    rw [Finset.prod_image (inj j)]
    apply Finset.prod_congr rfl
    intro i hi
    have h := (Finset.mem_filter.mp hi).2
    change (tile i).1=j at h
    dsimp [FF,pos]
    rw [h]
  let f := fun j b=>moment (denseLeafFlagWord a bit b) (positions j)
  have X (z : Fin B → Bool) : (∫ w,ws s (FF (z,w)) ∂iid (Fin B) P)=∏ j∈J,f j (z j) := by
    simp_rw [E]
    rw [iid_finite_coordinate_moments P J
      (fun j v=>ws (positions j) (if z j then v.1 else v.2))
      (fun _=>measurable_of_finite _)]
    apply Finset.prod_congr rfl
    intro j _
    cases e : z j
    · simp only [e,Bool.false_eq_true,ite_false]
      change _=∫ v,ws (positions j) v ∂denseLeafFlagWord a bit false
      unfold P
      rw [integral_prod _ Integrable.of_finite]
      simp
    · simp only [e,Bool.true_eq,ite_true]
      change _=∫ v,ws (positions j) v ∂denseLeafFlagWord a bit true
      unfold P
      rw [integral_prod_symm _ Integrable.of_finite]
      simp
  change (∫ y,ws s y ∂((μ.prod (iid (Fin B) P)).map FF))=0
  rw [integral_map (measurable_of_finite _).aemeasurable (ws_measurable s).aestronglyMeasurable,
    integral_prod _ Integrable.of_finite]
  simp_rw [X]
  by_cases od : ∃ j∈J,Odd (positions j).card
  · obtain ⟨j,hj,o⟩:=od
    have H (z : Fin B → Bool) : (∏ k∈J,f k (z k))=0 :=
      Finset.prod_eq_zero hj (denseCodec_odd a bit _ _ o)
    simp_rw [H,integral_zero]
  · have h2 (j : Fin B) (hj : j∈J) : 2 ≤ (positions j).card := by
      have z := Finset.card_pos.mpr (ne j hj)
      rcases Nat.even_or_odd (positions j).card with ⟨k,e⟩|e
      · omega
      · exact (od ⟨j,hj,e⟩).elim
    have bound : 2*J.card ≤ s.card := by
      have u := Finset.sum_le_sum (s:=J) h2
      rw [summ] at u
      simpa [Finset.sum_const,nsmul_eq_mul,Nat.mul_comm] using u
    rw [four_flags_factor μ _ flags J (by omega)]
    obtain ⟨i,hi⟩:=hn
    have hI : own i∈J := Finset.mem_image_of_mem _ hi
    have hJ : (positions (own i)).card ≤ 8 := (ct _).le.trans ((Finset.card_filter_le _ _).trans h8)
    exact Finset.prod_eq_zero hI (native_dense_leaf_eight a bit hb hq _ (ne _ hI) hJ)

end
end C186AT
