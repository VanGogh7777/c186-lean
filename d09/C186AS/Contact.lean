module
public import C186AS.Sparse

@[expose] public section


/-! Native visibility. The random predecessor is selected from geometry,
not from the root innovation; no independence of neighboring leaf flags. -/
namespace C186AS
open Set Finset MeasureTheory ProbabilityTheory C186AR C186AL C186AQ
open scoped Classical ENNReal C186AR C186AS
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4500000

theorem extra_projection (C : Config D) (Q₁ Q₀ : Measure (Grain C.width))
    [IsProbabilityMeasure Q₁] [IsProbabilityMeasure Q₀] (x : ℤ) :
    (leafFieldLaw C Q₁ Q₀).map (fun w=>(w x).1)=startCoin (extraRate C) := by
  change (leafFieldLaw C Q₁ Q₀).map (Prod.fst ∘ (fun w : LeafField C=>w x))=_
  rw [←Measure.map_map measurable_fst (measurable_pi_apply x)]
  unfold leafFieldLaw iid leafSampleLaw
  rw [Measure.infinitePi_map_eval,Measure.map_fst_prod,measure_univ,one_smul]

theorem startCoin_false (r : UnitRate) : (startCoin r).real {false}=1-(r:ℝ) := by
  unfold startCoin
  exact bernoulliMeasure_real_apply_of_notMem_of_mem _ (measurableSet_singleton _) (by simp) (by simp)

theorem code_pair_probability (C : Config D) :
    ((startCoin (flagRateUnit C)).prod (startCoin (extraRate C))) {v : Bool×Bool | v.1 || v.2}
        = ENNReal.ofReal (C.delta:ℝ) := by
  let μ:=(startCoin (flagRateUnit C)).prod (startCoin (extraRate C))
  let E : Set (Bool×Bool):={v | v.1 || v.2}
  have H : E=(({false}:Set Bool) ×ˢ ({false}:Set Bool))ᶜ := by
    ext v
    rcases v with ⟨a,b⟩
    cases a <;> cases b <;> decide
  have m : MeasurableSet (({false}:Set Bool) ×ˢ ({false}:Set Bool)) :=
    (measurableSet_singleton _).prod (measurableSet_singleton _)
  have hm : μ.real E=C.delta := by
    rw [H,measureReal_compl m,probReal_univ]
    unfold μ
    rw [measureReal_prod_prod,startCoin_false,startCoin_false]
    change 1-(1-flagP C.s)*(1-otherCode (C.delta:ℝ) (flagP C.s))=_
    unfold otherCode
    have e := (sub_pos.mpr (flagP_lt_one C.s0)).ne'
    field_simp
    ring
  change μ E=_
  rw [←ENNReal.ofReal_toReal (measure_ne_top μ E)]
  exact congrArg ENNReal.ofReal hm

theorem conditional_code_mass (C : Config D) (Q₁ Q₀ : Measure (Grain C.width))
    [IsProbabilityMeasure Q₁] [IsProbabilityMeasure Q₀] (u : Geometry) (x l r : ℤ)
    (h : rootAt C u x=some (l,r)) :
    innovationLaw C Q₁ Q₀ {v | codeAt C (u,v) x=true}=ENNReal.ofReal (C.delta:ℝ) := by
  let c:=shapeOf C.rates u l r
  let f := fun w : RootField C=>readTapeAt C w l c (offset x l)
  let g := fun w : LeafField C=>(w x).1
  let E : Set (Bool×Bool):={v | v.1 || v.2}
  have mf : Measurable f :=
    (measurable_of_finite _).comp ((measurable_pi_apply c).comp (measurable_pi_apply l))
  have mg : Measurable g := measurable_fst.comp (measurable_pi_apply x)
  have mE : MeasurableSet E := MeasurableSet.of_discrete
  rw [show {v : Innovations C | codeAt C (u,v) x=true}=(Prod.map f g)⁻¹' E by
    ext v
    simp [codeAt,anchoredFlag,h,f,g,E,c,Prod.map]]
  rw [←Measure.map_apply (mf.prodMap mg) mE]
  unfold innovationLaw
  have hf : (tapedRoots C).map f=startCoin (flagRateUnit C) :=
    register_flag_law C l c (offset x l) (offset_lt_cell h)
  have hg : (leafFieldLaw C Q₁ Q₀).map g=startCoin (extraRate C) :=
    extra_projection C Q₁ Q₀ x
  rw [←Measure.map_prod_map _ _ mf mg,hf,hg]
  exact code_pair_probability C

def selectedCode (C : Config D) (site : Geometry → ℤ) : Set (SparseWorld C) :=
  {w | codeAt C w (site w.1)=true}

theorem selectedCode_measurable (C : Config D) (site : Geometry → ℤ) (hsite : Measurable site) :
    MeasurableSet (selectedCode C site) := by
  have m (x : ℤ) : Measurable (fun w : SparseWorld C=>codeAt C w x) :=
    (measurable_of_finite (fun v : Bool×Bool=>v.1 || v.2)).comp
      (((anchoredFlag_measurable C x).comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).prodMk
      (measurable_fst.comp ((measurable_pi_apply x).comp (measurable_snd.comp measurable_snd))))
  exact (switch_measurable (hsite.comp measurable_fst) (fun x w=>codeAt C w x) m)
    (measurableSet_singleton _)

theorem selectedCode_and_geometry (C : Config D) (Q₁ Q₀ : Measure (Grain C.width))
    [IsProbabilityMeasure Q₁] [IsProbabilityMeasure Q₀] (site : Geometry → ℤ)
    (hsite : Measurable site) {F : Set Geometry} (hF : MeasurableSet F) :
    sparseWorldLaw C Q₁ Q₀ (selectedCode C site∩Prod.fst⁻¹' F) =
      ENNReal.ofReal (C.delta:ℝ)*uniformLine F := by
  unfold sparseWorldLaw
  rw [Measure.prod_apply ((selectedCode_measurable _ _ hsite).inter (measurable_fst hF)),
      ←lintegral_indicator_const hF]
  apply lintegral_congr_ae
  filter_upwards [native_all_cells_finite (fun _ : Unit=>C.rates (Fin.last D)) (fun _=>C.topPositive)] with u hu
  obtain ⟨l,r,B⟩:=hu () (site u)
  by_cases m : u∈F
  · rw [Set.indicator_of_mem m]
    have e : Prod.mk u ⁻¹' (selectedCode C site ∩ Prod.fst ⁻¹' F) =
        {v : Innovations C | codeAt C (u,v) (site u)=true} := by
      ext v
      simp [m,selectedCode]
    rw [e]
    exact conditional_code_mass C Q₁ Q₀ u _ _ _ (cellAt_some.mpr B)
  · rw [Set.indicator_of_notMem m]
    have e : Prod.mk u ⁻¹' (selectedCode C site ∩ Prod.fst ⁻¹' F)=∅ := by
      ext v
      simp [m]
    rw [e,measure_empty]

theorem uniform_marker_mass (ρ : UnitRate) (x : ℤ) :
    uniformLine {u | marker ρ u x=true}=ENNReal.ofReal (ρ:ℝ) := by
  have H : MeasurableSet (Iic (ρ:ℝ)) := measurableSet_Iic
  have E : {u | marker ρ u x=true}=((fun u : Geometry=>u x) ⁻¹' Iic (ρ:ℝ)) := by
    ext u
    simp [marker]
  rw [E]
  unfold uniformLine
  have mf : Measurable (fun u : Geometry=>u x) := measurable_pi_apply x
  rw [←Measure.map_apply (μ:=iid ℤ unitUniform) mf H,show (iid ℤ unitUniform).map
      (fun u : Geometry=>u x)=unitUniform from Measure.infinitePi_map_eval _ _]
  unfold unitUniform
  rw [Measure.restrict_apply H]
  have e : Iic (ρ:ℝ)∩Icc 0 1=Icc 0 (ρ:ℝ) := by
    ext z
    simp only [Set.mem_inter_iff,Set.mem_Iic,Set.mem_Icc]
    exact ⟨fun h=>⟨h.2.1,h.1⟩,fun h=>⟨h.2,h.1,h.2.trans ρ.property.2⟩⟩
  rw [e,Real.volume_Icc,sub_zero]

def geomLatest (C : Config D) (a : ℤ) (u : Geometry) :=
  latest C.width (bottomMark C u) a

theorem geomLatest_some_measurable (C : Config D) (a k : ℤ) :
    MeasurableSet {u | geomLatest C a u=some k} := by
  have f (j : ℤ) (b : Bool) : MeasurableSet {u | bottomMark C u j=b} :=
    ((measurable_pi_apply j).comp (marker_measurable (C.rates 0))) (measurableSet_singleton b)
  have e : {u | geomLatest C a u=some k} =
      if k∈sleeve C.width a then {u | bottomMark C u k=true}∩
        (⋂ j : ℤ,⋂ (_ : j∈sleeve C.width a),⋂ (_ : k < j),{u | bottomMark C u j=false}) else ∅ := by
    ext u
    by_cases h : k∈sleeve C.width a
    · simp only [ite_eq_left h,Set.mem_inter_iff,Set.mem_iInter,Set.mem_ofPred_eq]
      constructor
      · intro e
        obtain ⟨_,hs,top⟩:=latest_spec e
        refine ⟨hs,fun j js jk=>?_⟩
        cases e' : bottomMark C u j with
        | false => rfl
        | true => exact (not_le.mpr jk (top j js e')).elim
      · rintro ⟨hs,top⟩
        apply latest_of_max h hs
        intro j js e'
        by_contra! q
        have f:=top j js q
        rw [e'] at f
        contradiction
    · simp only [ite_eq_right h,Set.mem_empty_iff_false,iff_false,Set.mem_ofPred_eq]
      exact fun a=>h (latest_spec a).1
  rw [e]
  split
  · exact (f k true).inter (MeasurableSet.iInter fun j=>MeasurableSet.iInter fun _=>MeasurableSet.iInter fun _=>f j false)
  · exact MeasurableSet.empty

def firstCandidate (C : Config D) (a : ℤ) (u : Geometry) : ℤ := (geomLatest C a u).getD a

theorem firstCandidate_measurable (C : Config D) (a : ℤ) : Measurable (firstCandidate C a) := by
  have A : MeasurableSet {u | geomLatest C a u=none} := by
    have h : {u | geomLatest C a u=none} =
        (⋃ k : ℤ,{u | geomLatest C a u=some k})ᶜ := by
      ext u
      cases z : geomLatest C a u <;> simp [z]
    rw [h]
    exact (MeasurableSet.iUnion (geomLatest_some_measurable C a)).compl
  apply measurable_to_countable'
  intro b
  have e : (firstCandidate C a)⁻¹' {b} =
      {u | geomLatest C a u=some b} ∪ (if a=b then {u | geomLatest C a u=none} else ∅) := by
    ext u
    by_cases h : a=b
    · subst b
      cases z : geomLatest C a u <;> simp [firstCandidate,z]
    · cases z : geomLatest C a u <;> simp [firstCandidate,z,h]
  rw [e]
  apply (geomLatest_some_measurable C a b).union
  split
  · exact A
  · exact MeasurableSet.empty

def interiorContact (C : Config D) (k : ℤ) : Set (SparseWorld C) :=
  selectedCode C (fun _=>k) ∩ Prod.fst ⁻¹' {u | bottomMark C u k=true}

theorem actual_cover_subset (C : Config D) (a : ℤ) (M : ℕ) :
    renderSparse C ⁻¹' windowHit a M ⊆
      selectedCode C (firstCandidate C a)∪⋃ k∈Finset.Ioo a (a+M),interiorContact C k := by
  intro w hw
  obtain ⟨i,hi⟩:=hw
  let x := a+(i.val:ℤ)
  cases e : renderSparse C w x with
  | none => exact (hi e).elim
  | some b =>
    obtain ⟨k,ks,km,kc,_,kmax⟩:=paintZ_some.mp e
    have H:=mem_sleeve.mp ks
    have ii:=i.isLt
    by_cases ka : k ≤ a
    · have ha : geomLatest C a w.1=some k := by
        apply latest_of_max (mem_sleeve.mpr ⟨ka,by omega⟩) km
        intro j js jm
        by_contra! nj
        have jL := mem_sleeve.mp js
        exact (not_le_of_gt nj) (kmax j (mem_sleeve.mpr ⟨by omega,by omega⟩) jm)
      exact Or.inl (by simp [selectedCode,firstCandidate,ha,kc])
    · exact Or.inr (Set.mem_iUnion₂.mpr ⟨k,Finset.mem_Ioo.mpr ⟨by omega,by omega⟩,⟨kc,km⟩⟩)

theorem native_sparse_contact_exact_bound (C : Config D) (Q₁ Q₀ : Measure (Grain C.width))
    [IsProbabilityMeasure Q₁] [IsProbabilityMeasure Q₀] (a : ℤ) (M : ℕ) :
    (sparseLaw C Q₁ Q₀).real (windowHit a M) ≤ 
      (C.delta:ℝ)*(1+((M-1:ℕ):ℝ)/(C.width:ℝ)) := by
  let μ:=sparseWorldLaw C Q₁ Q₀
  have f : μ.real (selectedCode C (firstCandidate C a))=(C.delta:ℝ) := by
    rw [measureReal_def,←show selectedCode C (firstCandidate C a)∩Prod.fst⁻¹' Set.univ=
        selectedCode C (firstCandidate C a) from by simp]
    rw [selectedCode_and_geometry C Q₁ Q₀ _ (firstCandidate_measurable _ _) MeasurableSet.univ,
      measure_univ,mul_one,ENNReal.toReal_ofReal C.delta.property.1]
  have g (k : ℤ) : μ.real (interiorContact C k)=(C.delta:ℝ)*(1/(C.width:ℝ)) := by
    have mF : MeasurableSet {u | bottomMark C u k=true} :=
      ((measurable_pi_apply k).comp (marker_measurable (C.rates 0))) (measurableSet_singleton true)
    have e := selectedCode_and_geometry C Q₁ Q₀ (fun _=>k) measurable_const mF
    change (sparseWorldLaw C Q₁ Q₀ (interiorContact C k)).toReal=_
    unfold interiorContact
    rw [e]
    unfold bottomMark
    rw [uniform_marker_mass,ENNReal.toReal_mul,ENNReal.toReal_ofReal C.delta.property.1,
      ENNReal.toReal_ofReal (C.rates 0).property.1,C.bottom]
  unfold sparseLaw
  rw [measureReal_def,Measure.map_apply (renderSparse_measurable C) (windowHit_measurable _ _)]
  change μ.real (renderSparse C ⁻¹' windowHit a M) ≤ _
  refine (measureReal_mono (actual_cover_subset C a M) (measure_ne_top _ _)).trans
    ((measureReal_union_le _ _).trans ?_)
  rw [f]
  refine (add_le_add le_rfl (measureReal_biUnion_finset_le _ _)).trans ?_
  simp only [g,Finset.sum_const,nsmul_eq_mul]
  have hN : (Finset.Ioo a (a+M)).card ≤ M-1 := by
    rw [Int.card_Ioo]
    omega
  have hr : ((Finset.Ioo a (a+M)).card:ℝ) ≤ ((M-1:ℕ):ℝ) := by exact_mod_cast hN
  calc
    _ ≤ (C.delta:ℝ)+((M-1:ℕ):ℝ)*((C.delta:ℝ)*(1/(C.width:ℝ))) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_right hr (by have := C.delta.property.1; positivity))
    _ = _ := by ring

def sparseMarked (C : Config D) (Q₁ Q₀ : Measure (Grain C.width))
    [IsProbabilityMeasure Q₁] [IsProbabilityMeasure Q₀] : MarkLayer where
  law:=sparseLaw C Q₁ Q₀
  prob:=inferInstance
  shiftInvariant:=sparseLaw_stationary C Q₁ Q₀
  risk:=fun M=>ENNReal.ofReal ((C.delta:ℝ)*(1+(M:ℝ)/(C.width:ℝ)))
  touch:=fun a M=>by
    rw [←ENNReal.ofReal_toReal (measure_ne_top _ _)]
    apply ENNReal.ofReal_le_ofReal
    refine (native_sparse_contact_exact_bound C Q₁ Q₀ a M).trans ?_
    have H : ((M-1:ℕ):ℝ) ≤ M := by exact_mod_cast Nat.sub_le M 1
    have hδ:=C.delta.property.1
    gcongr

end
end C186AS
