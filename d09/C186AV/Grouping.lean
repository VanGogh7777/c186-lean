module
public import C186AU.RetainedTiles
public import C186AT.Mixed

@[expose] public section


/-! The split native dense and sparse world pushes forward exactly to
the previously defined chronological grouped stationary world. -/
namespace C186AV
open MeasureTheory MeasurableSpace Set Finset C186AR C186AS C186AT
open scoped Classical ENNReal C186AR C186AS
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2900000

def rowZip {I X Y : Type*} (w : (I→X)×(I→Y)) : I→X×Y :=
  fun j=>(w.1 j,w.2 j)

theorem rowZip_measurable {I X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] :
    Measurable (rowZip : (I→X)×(I→Y)→I→X×Y) :=
  Measurable.of_eval (fun j=>((measurable_pi_apply j).comp measurable_fst).prodMk
    ((measurable_pi_apply j).comp measurable_snd))

theorem row_zip_law {I X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (A : I→Measure X) (B : I→Measure Y)
    [∀ j,IsProbabilityMeasure (A j)] [∀ j,IsProbabilityMeasure (B j)] :
    ((Measure.infinitePi A).prod (Measure.infinitePi B)).map rowZip=
      Measure.infinitePi (fun j=>(A j).prod (B j)) := by
  let ν := (Measure.infinitePi A).prod (Measure.infinitePi B)
  let Λ := Measure.infinitePi (fun j=>(A j).prod (B j))
  let f := rowZip (I:=I) (X:=X) (Y:=Y)
  have mf : Measurable f := rowZip_measurable
  -- Cylinders with rectangular coordinate tests form a generating pi-system.
  -- Convenient equivalent proof via the ordinary product-measure rows.
  let g (x : I→X×Y) : (I→X)×(I→Y) :=
    (fun j=>(x j).1,fun j=>(x j).2)
  have mg : Measurable g := (Measurable.of_eval fun j=>measurable_fst.comp (measurable_pi_apply j)).prodMk
    (Measurable.of_eval fun j=>measurable_snd.comp (measurable_pi_apply j))
  have G : Λ.map g=ν := by
    symm
    have uX : (Set.univ : Set (I→X)) ∈ squareCylinders (fun _=>{s : Set X | MeasurableSet s}) :=
      ⟨∅, fun _=>Set.univ, by simp, by simp⟩
    have uY : (Set.univ : Set (I→Y)) ∈ squareCylinders (fun _=>{s : Set Y | MeasurableSet s}) :=
      ⟨∅, fun _=>Set.univ, by simp, by simp⟩
    apply Measure.prod_eq_generateFrom generateFrom_squareCylinders generateFrom_squareCylinders
      (isPiSystem_squareCylinders (fun _=>isPiSystem_measurableSet) (by simp))
      (isPiSystem_squareCylinders (fun _=>isPiSystem_measurableSet) (by simp))
      (show (Measure.infinitePi A).FiniteSpanningSetsIn _ from ⟨fun _=>Set.univ,fun _=>uX,
        fun _=>measure_lt_top _ _,(Set.iUnion_const _)⟩)
      (show (Measure.infinitePi B).FiniteSpanningSetsIn _ from ⟨fun _=>Set.univ,fun _=>uY,
        fun _=>measure_lt_top _ _,(Set.iUnion_const _)⟩)
    rintro _ ⟨s,U,mU,rfl⟩ _ ⟨t,V,mV,rfl⟩
    have hU (i : I) : MeasurableSet (U i) := mU i (Set.mem_univ i)
    have hV (i : I) : MeasurableSet (V i) := mV i (Set.mem_univ i)
    let U' (i : I) := if i∈s then U i else Set.univ
    let V' (i : I) := if i∈t then V i else Set.univ
    have m (i : I) : MeasurableSet (U' i) ∧ MeasurableSet (V' i) := by
      constructor
      · unfold U';split_ifs <;> simp [hU]
      · unfold V';split_ifs <;> simp [hV]
    have e : g ⁻¹' (((s : Set I).pi U) ×ˢ ((t : Set I).pi V)) =
        ((s∪t : Finset I) : Set I).pi (fun i=>U' i ×ˢ V' i) := by
      ext z
      simp only [Set.mem_preimage,Set.mem_prod,Set.mem_pi,g,Finset.mem_coe,Finset.mem_union]
      constructor
      · rintro ⟨h,k⟩ i hi
        constructor
        · by_cases q : i∈s
          · simpa [U',q] using h i q
          · simp [U',q]
        · by_cases q : i∈t
          · simpa [V',q] using k i q
          · simp [V',q]
      · intro h
        exact ⟨fun i hi=>by simpa [U',hi] using (h i (.inl hi)).1,
          fun i hi=>by simpa [V',hi] using (h i (.inr hi)).2⟩
    rw [Measure.map_apply mg ((MeasurableSet.pi s.countable_toSet (fun i _=>hU i)).prod
      (MeasurableSet.pi t.countable_toSet (fun i _=>hV i))),e]
    unfold Λ
    rw [Measure.infinitePi_pi _ (fun i _=>(m i).1.prod (m i).2),
      Measure.infinitePi_pi _ (fun i _=>hU i),Measure.infinitePi_pi _ (fun i _=>hV i)]
    simp only [Measure.prod_prod,Finset.prod_mul_distrib]
    have left : (∏ j∈s∪t,A j (U' j))=∏ j∈s,A j (U j) := by
      calc
        _ = ∏ j∈s,A j (U' j) := (Finset.prod_subset Finset.subset_union_left (by
          intro i _ hi; simp [U',hi])).symm
        _ = _ := Finset.prod_congr rfl (fun i hi=>by simp [U',hi])
    have right : (∏ j∈s∪t,B j (V' j))=∏ j∈t,B j (V j) := by
      calc
        _ = ∏ j∈t,B j (V' j) := (Finset.prod_subset Finset.subset_union_right (by
          intro i _ hi; simp [V',hi])).symm
        _ = _ := Finset.prod_congr rfl (fun i hi=>by simp [V',hi])
    rw [left,right]
  have e : f ∘ g=id := rfl
  change ν.map f=Λ
  rw [←G,Measure.map_map mf mg,e,Measure.map_id]

theorem independent_update_pi {I X : Type*} [DecidableEq I] [MeasurableSpace X] (A : I→Measure X)
    [∀ i,IsProbabilityMeasure (A i)] (j : I) (P : Measure X) [IsProbabilityMeasure P] :
    (P.prod (Measure.infinitePi A)).map (fun w : X×(I→X)=>Function.update w.2 j w.1)=
      Measure.infinitePi (Function.update A j P) := by
  classical
  let B := Function.update A j P
  let _ (i : I) : IsProbabilityMeasure (B i) := by
    by_cases h : i=j
    · subst i;simpa [B] using (inferInstance : IsProbabilityMeasure P)
    · simpa [B,Function.update_of_ne h] using (inferInstance : IsProbabilityMeasure (A i))
  let f (w : X×(I→X)) := Function.update w.2 j w.1
  have mf : Measurable f := measurable_update'.comp (measurable_snd.prodMk measurable_fst)
  change (P.prod (Measure.infinitePi A)).map f=Measure.infinitePi B
  refine Measure.eq_infinitePi B fun s U mU=> ?_
  rw [Measure.map_apply mf (MeasurableSet.pi s.countable_toSet fun i _=>mU i)]
  by_cases jS : j∈s
  · have E : f ⁻¹' ((s : Set I).pi U)=(U j) ×ˢ (((s.erase j : Finset I) : Set I).pi U) := by
      ext w
      simp only [Set.mem_preimage,Set.mem_pi,Set.mem_prod,Finset.mem_coe,Finset.mem_erase]
      constructor
      · intro h
        refine ⟨?_,fun i hi=>?_⟩
        · simpa [f] using h j jS
        · simpa [f,Function.update_of_ne hi.1] using h i hi.2
      · rintro ⟨h,k⟩ i hi
        by_cases e : i=j
        · subst i;simpa [f] using h
        · simpa [f,Function.update_of_ne e] using k i ⟨e,hi⟩
    rw [E,Measure.prod_prod,Measure.infinitePi_pi _ (fun i _=>mU i),←Finset.mul_prod_erase s _ jS]
    congr 1
    · simp [B]
    · apply Finset.prod_congr rfl
      intro i hi
      simp [B,Function.update_of_ne (Finset.mem_erase.mp hi).1]
  · have E : f ⁻¹' ((s : Set I).pi U)=(Set.univ : Set X) ×ˢ ((s : Set I).pi U) := by
      ext w
      simp only [Set.mem_preimage,Set.mem_pi,Set.mem_prod,Set.mem_univ,Finset.mem_coe,true_and]
      apply forall₂_congr
      intro i hi
      have n : i≠j := by rintro rfl; contradiction
      simp [f,Function.update_of_ne n]
    rw [E,Measure.prod_prod,measure_univ,one_mul,Measure.infinitePi_pi _ (fun i _=>mU i)]
    apply Finset.prod_congr rfl
    intro i hi
    have n : i≠j := by rintro rfl; contradiction
    simp [B,Function.update_of_ne n]

def sparseRowLaw (S : ℕ→ℕ→MarkLayer) (j : ℕ) : Measure (ℕ→MarkedLine) :=
  Measure.infinitePi (fun R=>(S j R).law)

instance sparseRowProb (S : ℕ→ℕ→MarkLayer) (j : ℕ) :
    IsProbabilityMeasure (sparseRowLaw S j) := by unfold sparseRowLaw;infer_instance

def scaleMerge : ℕ→(MarkedLine×(ℕ→MarkedLine))→MarkedLine
  | 0,w=>w.1
  | n+1,w=>mergeMark (scaleMerge n w,w.2 (n+1))

theorem scaleMerge_measurable (n : ℕ) : Measurable (scaleMerge n) := by
  induction n with
  | zero => exact measurable_fst
  | succ n ih =>
    exact mergeMark_measurable.comp (ih.prodMk ((measurable_pi_apply (n+1)).comp measurable_snd))

theorem scaleMerge_congr_past (n : ℕ) (a : MarkedLine) (u v : ℕ→MarkedLine)
    (eq : ∀ k≤n,u k=v k) : scaleMerge n (a,u)=scaleMerge n (a,v) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [scaleMerge]
    rw [eq _ le_rfl,ih (fun k hk=>eq k (hk.trans (Nat.le_succ _)))]

theorem assoc_swap_inner {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    (P : Measure A) (Q : Measure B) (V : Measure C)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure V] :
    MeasurePreserving (fun w : (A×B)×C=>(w.1.1,(w.2,w.1.2)))
      ((P.prod Q).prod V) (P.prod (V.prod Q)) :=
  ((MeasurePreserving.id P).prod Measure.measurePreserving_swap).comp
    (measurePreserving_prodAssoc P Q V)

theorem scale_merge_actual_law (D : MarkLayer) (S : ℕ→MarkLayer) (n : ℕ) :
    ((D.law).prod (Measure.infinitePi fun R=>(S R).law)).map (scaleMerge n)=
      (scaleBlock D S n).law := by
  let _ := D.prob
  let P := D.law
  let μ (i : ℕ) := (S i).law
  let Q := Measure.infinitePi μ
  induction n with
  | zero =>
    change (P.prod Q).map Prod.fst = P
    rw [Measure.map_fst_prod,measure_univ,one_smul]
  | succ n ih =>
    let V := μ (n+1)
    let h (w : (MarkedLine×(ℕ→MarkedLine))×MarkedLine) :=
      (w.1.1,Function.update w.1.2 (n+1) w.2)
    let upd (w : MarkedLine×(ℕ→MarkedLine)) := Function.update w.2 (n+1) w.1
    have mu : Measurable upd :=
      measurable_update'.comp (measurable_snd.prodMk measurable_fst)
    have hpres : MeasurePreserving h ((P.prod Q).prod V) (P.prod Q) := by
      have np : (V.prod Q).map upd=Q := by simpa [upd,V,Q] using independent_update_pi μ (n+1) V
      have mp : MeasurePreserving (Prod.map id upd) (P.prod (V.prod Q)) (P.prod Q) :=
        (MeasurePreserving.id P).prod ⟨mu,np⟩
      exact mp.comp (assoc_swap_inner P Q V)
    have lit : scaleMerge (n+1) ∘ h = mergeMark ∘ Prod.map (scaleMerge n) id := by
      funext w
      unfold Function.comp h scaleMerge Prod.map
      simp only [Function.update_self,id_eq]
      rw [scaleMerge_congr_past n w.1.1 _ w.1.2
        (fun k hk=>Function.update_of_ne (by omega) _ _)]
    change (P.prod Q).map (scaleMerge (n+1))=
      (((scaleBlock D S n).law).prod V).map mergeMark
    rw [←hpres.map_eq,Measure.map_map (scaleMerge_measurable _) hpres.measurable,lit,
      ←Measure.map_map mergeMark_measurable ((scaleMerge_measurable _).prodMap measurable_id),
      ←Measure.map_prod_map _ _ (scaleMerge_measurable _) measurable_id,Measure.map_id,ih]

def splitGroup (depth : ℕ→ℕ) (w : StackWorld×SparseSequence) : StackWorld :=
  (w.1.1,fun j=>scaleMerge (depth j) (w.1.2 j,fun R=>w.2 (j,R)))

theorem splitGroup_measurable (depth : ℕ→ℕ) : Measurable (splitGroup depth) :=
  (measurable_fst.comp measurable_fst).prodMk (Measurable.of_eval fun j=>
    (scaleMerge_measurable _).comp
      (((measurable_pi_apply j).comp (measurable_snd.comp measurable_fst)).prodMk
        (Measurable.of_eval fun R=>(measurable_pi_apply (j,R)).comp measurable_snd)))

theorem split_group_law (depth : ℕ→ℕ) (D : ℕ→MarkLayer) (S : ℕ→ℕ→MarkLayer) :
    ((stackLaw D).prod (sparseGridLaw S)).map (splitGroup depth)=
      stackLaw (mixedSchedule depth D S) := by
  let P := iid ℤ fairCoin
  let Q := Measure.infinitePi fun j=>(D j).law
  let V := sparseGridLaw S
  let B := Measure.infinitePi (sparseRowLaw S)
  let curry := MeasurableEquiv.curry ℕ ℕ MarkedLine
  have c : V.map curry=B := by
    exact Measure.infinitePi_map_curry (fun j R=>(S j R).law)
  let G := fun w : (ℕ→MarkedLine)×SparseSequence =>
    rowZip (w.1,curry w.2)
  have mG : Measurable G := rowZip_measurable.comp (measurable_id.prodMap curry.measurable)
  have z : (Q.prod V).map G=Measure.infinitePi (fun j=>(D j).law.prod (sparseRowLaw S j)) := by
    change (Q.prod V).map (rowZip ∘ Prod.map id curry)=_
    rw [←Measure.map_map rowZip_measurable (measurable_id.prodMap curry.measurable),
      ←Measure.map_prod_map _ _ measurable_id curry.measurable,Measure.map_id,c]
    exact row_zip_law (fun j=>(D j).law) (sparseRowLaw S)
  let F := fun y : ℕ→MarkedLine×(ℕ→MarkedLine)=>fun j=>scaleMerge (depth j) (y j)
  have mF : Measurable F := Measurable.of_eval fun j=>
    (scaleMerge_measurable (depth j)).comp (measurable_pi_apply j)
  let e := (MeasurableEquiv.prodAssoc :
    ((BinaryLine×(ℕ→MarkedLine))×SparseSequence) ≃ᵐ _)
  have w : splitGroup depth=(Prod.map id F) ∘ (Prod.map id G) ∘ e := rfl
  change ((P.prod Q).prod V).map (splitGroup depth)=P.prod (Measure.infinitePi fun i=>(mixedSchedule depth D S i).law)
  rw [w,←Measure.map_map (measurable_id.prodMap mF) ((measurable_id.prodMap mG).comp e.measurable),
    ←Measure.map_map (measurable_id.prodMap mG) e.measurable,
    (measurePreserving_prodAssoc P Q V).map_eq,
    ←Measure.map_prod_map _ _ measurable_id mG,Measure.map_id,z,
    ←Measure.map_prod_map _ _ measurable_id mF,Measure.map_id]
  congr 1
  unfold F
  rw [Measure.infinitePi_map_pi _ (fun j=>scaleMerge_measurable (depth j))]
  congr 1
  funext j
  exact scale_merge_actual_law (D j) (S j) (depth j)

end
end C186AV
