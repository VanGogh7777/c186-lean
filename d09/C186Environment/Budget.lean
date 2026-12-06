module
public import C186Environment.Paint

@[expose] public section

/-! Charge a mask-preserving replacement only for an active leaf whose
old and new branches differ. The geometry selects the candidate, not
the flag process or the payload. -/
noncomputable section
namespace C186Environment
open Set Finset MeasureTheory ProbabilityTheory C186AR C186AS C186AT C186AQ
open scoped Classical ENNReal C186AR C186AS
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3800000

abbrev Branches := (Bool×Bool)×Bool

def activeFlip : Set Branches :=
  {b | (b.1.1 || b.1.2) = true ∧ b.2 ≠ b.1.1}

private theorem branch_box :
    activeFlip = ((({true}:Set Bool) ×ˢ Set.univ) ×ˢ ({false}:Set Bool)) ∪
      ((({false}:Set Bool) ×ˢ ({true}:Set Bool)) ×ˢ ({true}:Set Bool)) := by
  ext b
  rcases b with ⟨⟨x,y⟩,z⟩
  cases x <;> cases y <;> cases z <;> simp [activeFlip]

theorem active_flip_mass (C : Config D) (r : UnitRate)
    (cal : flagP C.s = (C.delta:ℝ)*(r:ℝ)) :
    (((startCoin (flagRateUnit C)).prod (startCoin (extraRate C))).prod (startCoin r)).real activeFlip
      = 2*(C.delta:ℝ)*(r:ℝ)*(1-(r:ℝ)) := by
  rw [branch_box, measureReal_union, measureReal_prod_prod, measureReal_prod_prod,
    measureReal_prod_prod, measureReal_prod_prod, probReal_univ, startCoin_true,
    startCoin_false,startCoin_false,startCoin_true,startCoin_true]
  · change flagP C.s*1*(1-(r:ℝ)) +
      (1-flagP C.s)*otherCode (C.delta:ℝ) (flagP C.s)*(r:ℝ)=_
    have h := (sub_pos.mpr (flagP_lt_one C.s0)).ne'
    have eq : (1-flagP C.s)*otherCode (C.delta:ℝ) (flagP C.s)=(C.delta:ℝ)-flagP C.s := by
      unfold otherCode
      field_simp
    rw [eq,cal]
    ring
  · rw [Set.disjoint_left]
    intro x hx hy
    exact Bool.noConfusion ((hx.1.1 : x.1.1=true).symm.trans (hy.1.1 : x.1.1=false))
  · exact ((measurableSet_singleton _).prod (measurableSet_singleton _)).prod
      (measurableSet_singleton _)

def fixedBranches (C : Config D) (u : Geometry) (x : ℤ)
    (w : Innovations C×BinaryLine) : Branches :=
  ((anchoredFlag C u w.1.1 x,(w.1.2 x).1),w.2 x)

private theorem fixed_branches_measurable (C : Config D) (u : Geometry) (x : ℤ) :
    Measurable (fixedBranches C u x) := by
  have a : Measurable (anchoredFlag C u · x) :=
    (anchoredFlag_measurable C x).comp (measurable_const.prodMk measurable_id)
  have b : Measurable (fun l : LeafField C=>(l x).1) :=
    measurable_fst.comp (measurable_pi_apply x)
  exact (a.prodMap b).prodMap (measurable_pi_apply x)

theorem fixed_branches_law (C : Config D) (r : UnitRate) (Q₁ Q₀ : Measure (Grain C.width))
    [IsProbabilityMeasure Q₁] [IsProbabilityMeasure Q₀] (u : Geometry) (x l z : ℤ)
    (h : rootAt C u x=some (l,z)) :
    ((innovationLaw C Q₁ Q₀).prod (iid ℤ (startCoin r))).map (fixedBranches C u x)
      = ((startCoin (flagRateUnit C)).prod (startCoin (extraRate C))).prod (startCoin r) := by
  let c := shapeOf C.rates u l z
  let f := fun t : RootField C=>readTapeAt C t l c (offset x l)
  let g := fun w : LeafField C=>(w x).1
  let e := fun w : BinaryLine=>w x
  have mf : Measurable f := (measurable_of_finite _).comp
    ((measurable_pi_apply c).comp (measurable_pi_apply l))
  have mg : Measurable g := measurable_fst.comp (measurable_pi_apply x)
  have me : Measurable e := measurable_pi_apply x
  have ff : (tapedRoots C).map f=startCoin (flagRateUnit C) :=
    register_flag_law C l c (offset x l) (offset_lt_cell h)
  have gg : (leafFieldLaw C Q₁ Q₀).map g=startCoin (extraRate C) :=
    extra_projection C Q₁ Q₀ x
  have ee : (iid ℤ (startCoin r)).map e=startCoin r := Measure.infinitePi_map_eval _ _
  have t : fixedBranches C u x = Prod.map (Prod.map f g) e := by
    funext w
    simp [fixedBranches,anchoredFlag,h,Prod.map,e,g,f,c]
  rw [t,←Measure.map_prod_map _ _ (mf.prodMap mg) me]
  unfold innovationLaw
  rw [←Measure.map_prod_map _ _ mf mg,ff,gg,ee]

private theorem bad_selected_measurable (C : Config D) (site : Geometry→ℤ)
    (hs : Measurable site) : MeasurableSet (badSelectedBranch C site) := by
  have a : Measurable (fun w : SparseCutWorld C=>site w.1.1) :=
    hs.comp (measurable_fst.comp measurable_fst)
  have F (k : ℤ) : Measurable (fun w : SparseCutWorld C=>anchoredFlag C w.1.1 w.1.2.1 k) :=
    (anchoredFlag_measurable C k).comp ((measurable_fst.comp measurable_fst).prodMk
      (measurable_fst.comp (measurable_snd.comp measurable_fst)))
  have G (k : ℤ) : Measurable (fun w : SparseCutWorld C=>w.2 k) :=
    (measurable_pi_apply k).comp measurable_snd
  exact ((selectedCode_measurable C site hs).preimage measurable_fst).inter
    (measurableSet_eq_fun (switch_measurable a _ G) (switch_measurable a _ F)).compl

/-- Exact active branch disagreement against every measurable selector of
the actual geometry, including the boundary predecessor. -/
theorem selected_flip_and_geometry (C : Config D) (r : UnitRate)
    (Q₁ Q₀ : Measure (Grain C.width)) [IsProbabilityMeasure Q₁] [IsProbabilityMeasure Q₀]
    (cal : flagP C.s = (C.delta:ℝ)*(r:ℝ)) (site : Geometry→ℤ) (hs : Measurable site)
    {F : Set Geometry} (hF : MeasurableSet F) :
    (sparseCutLaw C r Q₁ Q₀)
        (badSelectedBranch C site ∩ {p | p.1.1∈F}) =
      ENNReal.ofReal (2*(C.delta:ℝ)*(r:ℝ)*(1-(r:ℝ))) * uniformLine F := by
  let ν := innovationLaw C Q₁ Q₀
  let ρ := iid ℤ (startCoin r)
  let bad := badSelectedBranch C site ∩ {p : SparseCutWorld C | p.1.1∈F}
  let a : SparseCutWorld C ≃ᵐ Geometry×(Innovations C×BinaryLine) := MeasurableEquiv.prodAssoc
  let B := a.symm ⁻¹' bad
  have b : MeasurableSet bad := (bad_selected_measurable C site hs).inter
    ((measurable_fst.comp measurable_fst) hF)
  have bB : MeasurableSet B := b.preimage a.symm.measurable
  have p : MeasurePreserving a ((uniformLine.prod ν).prod ρ) (uniformLine.prod (ν.prod ρ)) :=
    measurePreserving_prodAssoc uniformLine ν ρ
  change ((uniformLine.prod ν).prod ρ) bad = _
  have t : a ⁻¹' B = bad := by ext x; simp [B]
  rw [←t,←Measure.map_apply p.measurable bB,p.map_eq,Measure.prod_apply bB,
    ←lintegral_indicator_const hF]
  apply lintegral_congr_ae
  filter_upwards [native_all_cells_finite (fun _ : Unit=>C.rates (Fin.last D))
    (fun _=>C.topPositive)] with u uroot
  by_cases m : u∈F
  · rw [Set.indicator_of_mem m]
    obtain ⟨l,z,H⟩:=uroot () (site u)
    have e : Prod.mk u ⁻¹' B=(fixedBranches C u (site u)) ⁻¹' activeFlip := by
      ext v
      change (((fixedBranches C u (site u) v)∈activeFlip) ∧ u∈F) ↔
        (fixedBranches C u (site u) v)∈activeFlip
      exact and_iff_left m
    rw [e,←Measure.map_apply (fixed_branches_measurable C u (site u)) MeasurableSet.of_discrete]
    change (((innovationLaw C Q₁ Q₀).prod (iid ℤ (startCoin r))).map
      (fixedBranches C u (site u))) activeFlip=_
    rw [fixed_branches_law C r Q₁ Q₀ u _ l z (cellAt_some.mpr H),
      ←active_flip_mass C r cal,measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)]
  · rw [Set.indicator_of_notMem m,show Prod.mk u ⁻¹' B=∅ by
      ext v
      change (((fixedBranches C u (site u) v)∈activeFlip) ∧ u∈F) ↔ False
      simp only [m,and_false],measure_empty]

theorem native_sparse_prefix_mismatch_bound (C : Config D) (r : UnitRate)
    (Q₁ Q₀ : Measure (Grain C.width)) [IsProbabilityMeasure Q₁] [IsProbabilityMeasure Q₀]
    (cal : flagP C.s = (C.delta:ℝ)*(r:ℝ)) (a : ℤ) (M : ℕ) :
    (sparseCutLaw C r Q₁ Q₀).real (prefixMismatch C a M) ≤
      2*(C.delta:ℝ)*(r:ℝ)*(1+((M-1:ℕ):ℝ)/(C.width:ℝ)) := by
  let μ := sparseCutLaw C r Q₁ Q₀
  let β := 2*(C.delta:ℝ)*(r:ℝ)*(1-(r:ℝ))
  have p : 0≤β := by
    have i := C.delta.property.1
    have j := r.property.1
    have k := r.property.2
    dsimp only [β]
    positivity
  have f : μ.real (badSelectedBranch C (firstCandidate C a))=β := by
    rw [measureReal_def,←show badSelectedBranch C (firstCandidate C a)∩
      {p : SparseCutWorld C | p.1.1∈(Set.univ : Set Geometry)} =
      badSelectedBranch C (firstCandidate C a) from by simp]
    rw [selected_flip_and_geometry C r Q₁ Q₀ cal _ (firstCandidate_measurable _ _)
      MeasurableSet.univ,measure_univ,mul_one,ENNReal.toReal_ofReal p]
  have g (k : ℤ) : μ.real (badSelectedBranch C (fun _=>k) ∩
      {w : SparseCutWorld C | bottomMark C w.1.1 k=true})=β*(1/(C.width:ℝ)) := by
    have mF : MeasurableSet {u | bottomMark C u k=true} :=
      ((measurable_pi_apply k).comp (marker_measurable (C.rates 0))) (measurableSet_singleton true)
    have e := selected_flip_and_geometry C r Q₁ Q₀ cal (fun _=>k) measurable_const mF
    change μ (badSelectedBranch C (fun _=>k) ∩
      {w : SparseCutWorld C | bottomMark C w.1.1 k=true}) = _ at e
    change (μ (badSelectedBranch C (fun _=>k) ∩
      {w : SparseCutWorld C | bottomMark C w.1.1 k=true})).toReal=_
    rw [e]
    unfold bottomMark
    rw [uniform_marker_mass,ENNReal.toReal_mul,ENNReal.toReal_ofReal p,
      ENNReal.toReal_ofReal (C.rates 0).property.1,C.bottom]
  change μ.real (prefixMismatch C a M) ≤ _
  refine (measureReal_mono (prefix_mismatch_actual_candidates C a M) (measure_ne_top _ _)).trans
    ((measureReal_union_le _ _).trans ?_)
  rw [f]
  let J := Finset.Ioo a (a+M)
  let T (k : ℤ) := badSelectedBranch C (fun _=>k) ∩
    {w : SparseCutWorld C | bottomMark C w.1.1 k=true}
  refine (add_le_add le_rfl (measureReal_biUnion_finset_le (μ:=μ) J T)).trans ?_
  have gj (k : ℤ) : μ.real (T k)=β*(1/(C.width:ℝ)) := g k
  simp only [gj,Finset.sum_const,nsmul_eq_mul,J]
  have hn : ((Finset.Ioo a (a+M)).card:ℝ)≤((M-1:ℕ):ℝ) := by rw [Int.card_Ioo]; exact_mod_cast (show (a+(M:ℤ)-a-1).toNat≤M-1 by omega)
  have w0 : 0≤(C.width:ℝ) := by positivity
  have hβ : β≤2*(C.delta:ℝ)*(r:ℝ) := by
    apply mul_le_of_le_one_right (by have := C.delta.property.1; have := r.property.1; positivity)
    linarith [r.property.1]
  calc
    β+((Finset.Ioo a (a+M)).card:ℝ)*(β*(1/(C.width:ℝ))) ≤
        β+((M-1:ℕ):ℝ)*(β*(1/(C.width:ℝ))) := by gcongr
    _ = β*(1+((M-1:ℕ):ℝ)/(C.width:ℝ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hβ (by positivity)

end C186Environment
