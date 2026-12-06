module
public import C186BJ.WholeLaw

@[expose] public section


/-! Regroup the actual common physical field, then perform genuine
independent complementary completions at the physical split. -/
namespace C186BK
open Set MeasureTheory ProbabilityTheory C186AR C186AS C186BE C186BH C186BI C186BJ
open scoped Classical ENNReal C186AR C186AS C186BF C186BG C186BH
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

abbrev LevelBlock (C : Config D) := ∀ k : Fin (D+1),PhysicalSeed C (k,0)

def nativeLevelLaw (C : Config D) (k : Fin (D+1)) : Measure (PhysicalSeed C (k,0)) :=
  (physicalUpdateLaw C).map (fun w=>w (k,0))

private instance nativeLevelLaw_prob (C : Config D) (k : Fin (D+1)) :
    IsProbabilityMeasure (nativeLevelLaw C k) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply (k,0)).aemeasurable).2 inferInstance

def levelBlockLaw (C : Config D) : Measure (LevelBlock C) :=
  Measure.infinitePi (nativeLevelLaw C)

instance levelBlockLaw_prob (C : Config D) : IsProbabilityMeasure (levelBlockLaw C) := by
  unfold levelBlockLaw
  infer_instance

def regroup (C : Config D) :
    PhysicalUpdateField C ≃ᵐ (ℤ→LevelBlock C) where
  toFun w i k:=w (k,i)
  invFun v a:=v a.2 a.1
  left_inv _:=rfl
  right_inv _:=rfl
  measurable_toFun:=Measurable.of_eval fun _=>Measurable.of_eval fun _=>measurable_pi_apply _
  measurable_invFun:=by
    change Measurable (fun (v : ℤ→LevelBlock C) (a : PhysicalNode D)=>v a.2 a.1)
    exact Measurable.of_eval fun a=>(measurable_pi_apply a.1).comp (measurable_pi_apply a.2)

theorem physical_level_blocks_exact (C : Config D) :
    (physicalUpdateLaw C).map (fun w (i : ℤ) (k : Fin (D+1))=>w (k,i))=iid ℤ (levelBlockLaw C) := by
  let μ := physicalUpdateLaw C
  let g (w : PhysicalUpdateField C) (p : Σ _ : ℤ,Fin (D+1)) := w (p.2,p.1)
  let A (i : ℤ) (k : Fin (D+1)) := PhysicalSeed C (k,i)
  let S := MeasurableEquiv.piCurry A
  have mg : Measurable g := Measurable.of_eval fun _=>measurable_pi_apply _
  have m : Function.Injective (fun p : Σ _ : ℤ,Fin (D+1)=>(p.2,p.1)) := by
    intro a b h
    exact Sigma.ext (congrArg Prod.snd h) (heq_of_eq (congrArg Prod.fst h))
  have restrict : μ.map g=Measure.infinitePi (fun p : Σ _ : ℤ,Fin (D+1)=>nativeLevelLaw C p.2) := by
    unfold μ physicalUpdateLaw
    rw [show (Measure.infinitePi _).map g=Measure.infinitePi _ from
      Measure.map_infinitePi_infinitePi_of_inj m]
    unfold nativeLevelLaw physicalUpdateLaw
    simp_rw [Measure.infinitePi_map_eval]
    rfl
  change μ.map (S ∘ g)=Measure.infinitePi (fun _ : ℤ=>levelBlockLaw C)
  rw [←Measure.map_map S.measurable mg,restrict]
  exact Measure.infinitePi_map_piCurry (fun _ k=>nativeLevelLaw C k)

private theorem zip_iid {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    ((iid ℤ μ).prod (iid ℤ ν)).map (MeasurableEquiv.arrowProdEquivProdArrow X Y ℤ).symm =
      iid ℤ (μ.prod ν) := by
  let P := (iid ℤ μ).prod (iid ℤ ν)
  let f := (MeasurableEquiv.arrowProdEquivProdArrow X Y ℤ).symm
  change P.map f=Measure.infinitePi (fun _=>μ.prod ν)
  apply Measure.eq_infinitePi
  intro s t ht
  let R (p : ℤ→X×Y) (i : s) := p i
  let U := Set.univ.pi (fun i : s=>t i)
  have mR : Measurable R := Measurable.of_eval fun _=>measurable_pi_apply _
  have mU : MeasurableSet U := MeasurableSet.pi Set.countable_univ (fun i _=>ht i)
  have eq : (s:Set ℤ).pi t=R ⁻¹' U := by ext p;simp [R,U,Set.mem_pi]
  have mx : Measurable (fun (p : ℤ→X) (i : s)=>p i) := Measurable.of_eval fun _=>measurable_pi_apply _
  have my : Measurable (fun (p : ℤ→Y) (i : s)=>p i) := Measurable.of_eval fun _=>measurable_pi_apply _
  have r : P.map (R ∘ f)=Measure.pi (fun _ : s=>μ.prod ν) := by
    have qr := Measure.map_prod_map (iid ℤ μ) (iid ℤ ν) mx my
    rw [iid_read μ Subtype.val_injective,iid_read ν Subtype.val_injective] at qr
    change P.map ((MeasurableEquiv.arrowProdEquivProdArrow X Y s).symm ∘ Prod.map
      (fun p : ℤ→X=>fun i : s=>p i) (fun p : ℤ→Y=>fun i : s=>p i))=_
    rw [←Measure.map_map (MeasurableEquiv.measurable _) (mx.prodMap my),←qr]
    unfold iid
    rw [Measure.infinitePi_eq_pi,Measure.infinitePi_eq_pi]
    exact (measurePreserving_arrowProdEquivProdArrow X Y s (fun _=>μ) (fun _=>ν)).symm.map_eq
  rw [eq,←Measure.map_apply mR mU,Measure.map_map mR f.measurable,r,Measure.pi_pi]
  exact Finset.prod_coe_sort s (fun i=>(μ.prod ν) (t i))

abbrev CommonSite (C : Config D) := ℝ×(LevelBlock C×LeafSample C.width)

def commonSiteLaw (C : Config D) (Q₁ Q₀ : Measure (Grain C.width)) : Measure (CommonSite C) :=
  unitUniform.prod ((levelBlockLaw C).prod (leafSampleLaw C Q₁ Q₀))

instance commonSiteLaw_prob (C : Config D) (Q₁ Q₀ : Measure (Grain C.width))
    [IsProbabilityMeasure Q₁] [IsProbabilityMeasure Q₀] :
    IsProbabilityMeasure (commonSiteLaw C Q₁ Q₀) := by unfold commonSiteLaw;infer_instance

def unpackSites (C : Config D) : (ℤ→CommonSite C) ≃ᵐ CommonWorld C :=
  (MeasurableEquiv.arrowProdEquivProdArrow ℝ _ ℤ).trans
    ((MeasurableEquiv.refl _).prodCongr
      ((MeasurableEquiv.arrowProdEquivProdArrow (LevelBlock C) _ ℤ).trans
        ((regroup C).symm.prodCongr (MeasurableEquiv.refl _))))

theorem exact_native_common_sites (C : Config D) (Q₁ Q₀ : Measure (Grain C.width))
    [IsProbabilityMeasure Q₁] [IsProbabilityMeasure Q₀] :
    MeasurePreserving (unpackSites C) (iid ℤ (commonSiteLaw C Q₁ Q₀)) (commonWorldLaw C Q₁ Q₀) := by
  let L := leafSampleLaw C Q₁ Q₀
  let B := levelBlockLaw C
  let G := MeasurableEquiv.arrowProdEquivProdArrow (LevelBlock C) (LeafSample C.width) ℤ
  let F := MeasurableEquiv.arrowProdEquivProdArrow ℝ (LevelBlock C×LeafSample C.width) ℤ
  have p : MeasurePreserving (regroup C) (physicalUpdateLaw C) (iid ℤ B) :=
    ⟨(regroup C).measurable,by exact physical_level_blocks_exact C⟩
  have q : MeasurePreserving G.symm ((iid ℤ B).prod (iid ℤ L)) (iid ℤ (B.prod L)) :=
    ⟨G.symm.measurable,zip_iid B L⟩
  have r : MeasurePreserving F.symm (uniformLine.prod (iid ℤ (B.prod L)))
      (iid ℤ (commonSiteLaw C Q₁ Q₀)) := ⟨F.symm.measurable,zip_iid unitUniform _⟩
  exact (r.comp ((MeasurePreserving.id uniformLine).prod
    (q.comp (p.prod (MeasurePreserving.id (iid ℤ L)))))).symm (unpackSites C).symm

def commonSplice (C : Config D) (h : ℤ) (w v : CommonWorld C) : CommonWorld C :=
  (fun i=>if i≤h then w.1 i else v.1 i,
    (fun p=>if p.2≤h then w.2.1 p else v.2.1 p,
     fun i=>if i≤h then w.2.2 i else v.2.2 i))

theorem common_splice_measurable (C : Config D) (h : ℤ) :
    Measurable (fun p : CommonWorld C×CommonWorld C=>commonSplice C h p.1 p.2) := by
  refine (Measurable.of_eval fun i=>?_).prodMk ((Measurable.of_eval fun v=>?_).prodMk (Measurable.of_eval fun i=>?_))
  all_goals split <;> fun_prop

theorem common_splice_product (C : Config D) (Q₁ Q₀ : Measure (Grain C.width))
    [IsProbabilityMeasure Q₁] [IsProbabilityMeasure Q₀] (h : ℤ) :
    let P := commonWorldLaw C Q₁ Q₀
    (P.prod P).map (fun p=>(commonSplice C h p.1 p.2,commonSplice C h p.2 p.1))=P.prod P := by
  dsimp only
  let P := commonWorldLaw C Q₁ Q₀
  let μ := commonSiteLaw C Q₁ Q₀
  let F := unpackSites C
  let G := MeasurableEquiv.arrowProdEquivProdArrow (CommonSite C) (CommonSite C) ℤ
  let K := (F.prodCongr F) ∘ G
  have S : MeasurePreserving G.symm ((iid ℤ μ).prod (iid ℤ μ)) (iid ℤ (μ.prod μ)) :=
    ⟨G.symm.measurable,zip_iid μ μ⟩
  have T : MeasurePreserving K (iid ℤ (μ.prod μ)) (P.prod P) :=
    ((exact_native_common_sites C Q₁ Q₀).prod (exact_native_common_sites C Q₁ Q₀)).comp (S.symm G.symm)
  let flip (i : ℤ) (p : CommonSite C×CommonSite C) := if i≤h then p else p.swap
  have mf (i : ℤ) : Measurable (flip i) := by unfold flip;split <;> fun_prop
  have law (i : ℤ) : (μ.prod μ).map (flip i)=μ.prod μ := by
    unfold flip
    split
    · exact Measure.map_id
    · exact (Measure.measurePreserving_swap (μ:=μ) (ν:=μ)).map_eq
  let V (w : ℤ→CommonSite C×CommonSite C) i := flip i (w i)
  have mV : Measurable V := Measurable.of_eval fun i=>(mf i).comp (measurable_pi_apply i)
  have ev : (iid ℤ (μ.prod μ)).map V=iid ℤ (μ.prod μ) := by
    unfold iid
    rw [Measure.infinitePi_map_pi _ mf]
    simp_rw [law]
  let p (w : CommonWorld C×CommonWorld C) := (commonSplice C h w.1 w.2,commonSplice C h w.2 w.1)
  have mp : Measurable p := (common_splice_measurable C h).prodMk ((common_splice_measurable C h).comp measurable_swap)
  have eq : p ∘ K=K ∘ V := by
    funext w
    change (commonSplice C h (K w).1 (K w).2,commonSplice C h (K w).2 (K w).1)=K (V w)
    have l (w : ℤ→CommonSite C×CommonSite C) :
        (K w).1=((fun i=>(w i).1.1),(fun (v : PhysicalNode D)=>(w v.2).1.2.1 v.1),(fun i=>(w i).1.2.2)) := rfl
    have r (w : ℤ→CommonSite C×CommonSite C) :
        (K w).2=((fun i=>(w i).2.1),(fun (v : PhysicalNode D)=>(w v.2).2.2.1 v.1),(fun i=>(w i).2.2.2)) := rfl
    apply Prod.ext <;> simp only [l,r]
    all_goals
      apply Prod.ext
      · funext i;by_cases hi : i≤h <;> simp [commonSplice,V,flip,hi]
      · apply Prod.ext
        · funext v;by_cases hi : v.2≤h <;> simp [commonSplice,V,flip,hi]
        · funext i;by_cases hi : i≤h <;> simp [commonSplice,V,flip,hi]
  calc
    (P.prod P).map p=((iid ℤ (μ.prod μ)).map K).map p := by rw [T.map_eq]
    _=((iid ℤ (μ.prod μ)).map V).map K := by rw [Measure.map_map mp T.measurable,eq,←Measure.map_map T.measurable mV]
    _=P.prod P := by rw [ev,T.map_eq]

/-- The two completed observations, in their full native marked
spaces, are independent copies of the actual sparse law. -/
theorem common_completed_lines_product (C : Config D) (Q₁ Q₀ : Measure (Grain C.width))
    [IsProbabilityMeasure Q₁] [IsProbabilityMeasure Q₀] (h : ℤ) :
    let P := commonWorldLaw C Q₁ Q₀
    (P.prod P).map (fun p=>(renderCommon C (commonSplice C h p.1 p.2),
      renderCommon C (commonSplice C h p.2 p.1)))=
      (sparseLaw C Q₁ Q₀).prod (sparseLaw C Q₁ Q₀) := by
  let : IsProbabilityMeasure (commonWorldLaw C Q₁ Q₀) := by unfold commonWorldLaw;infer_instance
  let f (p : CommonWorld C×CommonWorld C) := (commonSplice C h p.1 p.2,commonSplice C h p.2 p.1)
  have mf : Measurable f := (common_splice_measurable C h).prodMk ((common_splice_measurable C h).comp measurable_swap)
  have m := render_common_measurable C
  change ((commonWorldLaw C Q₁ Q₀).prod (commonWorldLaw C Q₁ Q₀)).map
      (Prod.map (renderCommon C) (renderCommon C) ∘ f)=_
  rw [←Measure.map_map (m.prodMap m) mf,common_splice_product,←Measure.map_prod_map _ _ m m,
    common_marked_line_exact]

end
end C186BK
