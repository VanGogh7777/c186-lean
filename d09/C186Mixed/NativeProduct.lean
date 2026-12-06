module

public import C186Mixed.NativeDense
public import C186Uniform.HalfLine

@[expose] public section
namespace C186Mixed
open Set Finset MeasureTheory C186AR C186AS C186AT C186AV C186BD C186BH C186BJ C186BK
open scoped Classical ENNReal C186AR C186AS C186BF C186BG C186BH
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

abbrev mixEta (ξ : ℝ) := max 1 ξ
theorem mixEta_nonneg (ξ : ℝ) : 0≤mixEta ξ := zero_le_one.trans (le_max_left _ _)

abbrev sparseC {b₀ : ℝ} (b0 : 0<b₀) (b1 : b₀<1) (ξ : ℝ) (k : ℕ×ℕ) : Config k.2 :=
  nativeConfigs b0 b1 (mixEta_nonneg ξ) k.1 k.2

abbrev leafFields {b₀ : ℝ} (b0 : 0<b₀) (b1 : b₀<1) (ξ : ℝ) (k : ℕ×ℕ) :=
  actualFields (nativeDegree k.1) (native_degree_pos k.1) (sparseC b0 b1 ξ k).width
    (native_configs_width b0 b1 (mixEta_nonneg ξ) k.1 k.2)

abbrev sparseUpper {b₀ : ℝ} (b0 : 0<b₀) (b1 : b₀<1) (ξ : ℝ) (k : ℕ×ℕ) :
    Measure (Grain (sparseC b0 b1 ξ k).width) :=
  flaggedWordLaw (leafFields b0 b1 ξ k) (nativeBinaryRead _ (native_degree_pos k.1))

abbrev sparseLower {b₀ : ℝ} (b0 : 0<b₀) (b1 : b₀<1) (ξ : ℝ) (k : ℕ×ℕ) :
    Measure (Grain (sparseC b0 b1 ξ k).width) :=
  unflaggedCodeLaw (leafFields b0 b1 ξ k) (nativeBinaryRead _ (native_degree_pos k.1))

abbrev literalSparse {b₀ : ℝ} (b0 : 0<b₀) (b1 : b₀<1) (ξ : ℝ) : ℕ→ℕ→MarkLayer :=
  originalSparseFamily (nativeConfigs b0 b1 (mixEta_nonneg ξ)) nativeDegree native_degree_pos
    (native_configs_width b0 b1 (mixEta_nonneg ξ)) (fun j=>nativeBinaryRead _ (native_degree_pos j))

abbrev DenseTape (j : ℕ) := ℤ→GrainSite (denseWidth j)
abbrev SparseTape {b₀ : ℝ} (b0 : 0<b₀) (b1 : b₀<1) (ξ : ℝ) (k : ℕ×ℕ) :=
  CommonWorld (sparseC b0 b1 ξ k)

abbrev dTapeLaw {bstar ξ : ℝ} (bs : bstar∈Icc (0:ℝ) 1) (hξ : 0≤ξ)
    (Q : (j : ℕ)→Measure (Grain (denseWidth j))) [∀ j,IsProbabilityMeasure (Q j)] (j : ℕ) :
    Measure (DenseTape j) := iid ℤ (grainPackage (denseTheta bs hξ j) (Q j))

abbrev sTapeLaw {b₀ : ℝ} (b0 : 0<b₀) (b1 : b₀<1) (ξ : ℝ) (k : ℕ×ℕ) :
    Measure (SparseTape b0 b1 ξ k) :=
  commonWorldLaw (sparseC b0 b1 ξ k) (sparseUpper b0 b1 ξ k) (sparseLower b0 b1 ξ k)

instance sTapeLaw_prob {b₀ : ℝ} (b0 : 0<b₀) (b1 : b₀<1) (ξ : ℝ) (k : ℕ×ℕ) :
    IsProbabilityMeasure (sTapeLaw b0 b1 ξ k) := by
  unfold sTapeLaw commonWorldLaw
  infer_instance

abbrev RawPair {b₀ : ℝ} (b0 : 0<b₀) (b1 : b₀<1) (ξ : ℝ) :=
  (BinaryLine×BinaryLine) × ((∀ j : ℕ,DenseTape j×DenseTape j) ×
    (∀ k : ℕ×ℕ,SparseTape b0 b1 ξ k×SparseTape b0 b1 ξ k))

/-- Two independent choices at each literal original source, independently
over the dense scales and the different sparse depths. -/
def rawPairLaw {b₀ bstar ξ : ℝ} (b0 : 0<b₀) (b1 : b₀<1)
    (bs : bstar∈Icc (0:ℝ) 1) (hξ : 0≤ξ)
    (Q : (j : ℕ)→Measure (Grain (denseWidth j))) [∀ j,IsProbabilityMeasure (Q j)] :
    Measure (RawPair b0 b1 ξ) :=
  ((iid ℤ fairCoin).prod (iid ℤ fairCoin)).prod
    ((Measure.infinitePi (fun j=>(dTapeLaw bs hξ Q j).prod (dTapeLaw bs hξ Q j))).prod
     (Measure.infinitePi (fun k=>(sTapeLaw b0 b1 ξ k).prod (sTapeLaw b0 b1 ξ k))))

instance rawPairLaw_prob {b₀ bstar ξ : ℝ} (b0 : 0<b₀) (b1 : b₀<1)
    (bs : bstar∈Icc (0:ℝ) 1) (hξ : 0≤ξ)
    (Q : (j : ℕ)→Measure (Grain (denseWidth j))) [∀ j,IsProbabilityMeasure (Q j)] :
    IsProbabilityMeasure (rawPairLaw b0 b1 bs hξ Q) := by
  unfold rawPairLaw
  infer_instance

abbrev LayerCharts :=
  (BinaryLine×BinaryLine) × ((ℕ→MarkedLine×MarkedLine) × ((ℕ×ℕ)→MarkedLine×MarkedLine))

abbrev GroupInput := StackWorld×SparseSequence

def pairedTape {X : Type*} (h : ℤ) (complete : Bool) (p : (ℤ→X)×(ℤ→X)) :=
  if complete then tapePair h p else p

theorem paired_tape_measurable {X : Type*} [MeasurableSpace X] (h : ℤ) (complete : Bool) :
    Measurable (pairedTape h complete : ((ℤ→X)×(ℤ→X))→_) := by
  cases complete
  · exact measurable_id
  · exact (tape_splice_measurable h).prodMk ((tape_splice_measurable h).comp measurable_swap)

theorem paired_tape_exact {X : Type*} [MeasurableSpace X] (h : ℤ) (complete : Bool)
    (μ : Measure X) [IsProbabilityMeasure μ] :
    ((iid ℤ μ).prod (iid ℤ μ)).map (pairedTape h complete)=((iid ℤ μ).prod (iid ℤ μ)) := by
  cases complete
  · exact Measure.map_id
  · exact (native_iid_completion μ h).map_eq

def readDense (h : ℤ) (complete : Bool) (j : ℕ) (p : DenseTape j×DenseTape j) :
    MarkedLine×MarkedLine :=
  Prod.map (markDense (denseWidth j)) (markDense (denseWidth j)) (pairedTape h complete p)

theorem read_dense_measurable (h : ℤ) (complete : Bool) (j : ℕ) :
    Measurable (readDense h complete j) :=
  ((markDense_measurable _).prodMap (markDense_measurable _)).comp (paired_tape_measurable h complete)

theorem read_dense_exact {bstar ξ : ℝ} (bs : bstar∈Icc (0:ℝ) 1) (hξ : 0≤ξ)
    (Q : (j : ℕ)→Measure (Grain (denseWidth j))) [∀ j,IsProbabilityMeasure (Q j)]
    (h : ℤ) (complete : Bool) (j : ℕ) :
    ((dTapeLaw bs hξ Q j).prod (dTapeLaw bs hξ Q j)).map (readDense h complete j)=
      ((denseSchedule bs hξ Q j).law).prod ((denseSchedule bs hξ Q j).law) := by
  let μ := grainPackage (denseTheta bs hξ j) (Q j)
  let f := markDense (denseWidth j)
  have mf := markDense_measurable (denseWidth j)
  change ((iid ℤ μ).prod (iid ℤ μ)).map (Prod.map f f ∘ pairedTape h complete)=_
  rw [←Measure.map_map (mf.prodMap mf) (paired_tape_measurable h complete),
    paired_tape_exact h complete μ,←Measure.map_prod_map _ _ mf mf]
  rfl

def pairedSparse {R : ℕ} (C : Config R) (h : ℤ) (complete : Bool)
    (p : CommonWorld C×CommonWorld C) : CommonWorld C×CommonWorld C :=
  if complete then (commonSplice C h p.1 p.2,commonSplice C h p.2 p.1) else p

theorem paired_sparse_measurable {R : ℕ} (C : Config R) (h : ℤ) (complete : Bool) :
    Measurable (pairedSparse C h complete) := by
  cases complete
  · exact measurable_id
  · exact (common_splice_measurable C h).prodMk ((common_splice_measurable C h).comp measurable_swap)

theorem paired_sparse_exact {R : ℕ} (C : Config R) (h : ℤ) (complete : Bool)
    (q₁ q₀ : Measure (Grain C.width)) [IsProbabilityMeasure q₁] [IsProbabilityMeasure q₀] :
    let P := commonWorldLaw C q₁ q₀
    (P.prod P).map (pairedSparse C h complete)=P.prod P := by
  cases complete
  · exact Measure.map_id
  · exact common_splice_product C q₁ q₀ h

def readSparse {b₀ : ℝ} (b0 : 0<b₀) (b1 : b₀<1) (ξ : ℝ) (h : ℤ) (complete : Bool)
    (k : ℕ×ℕ) (p : SparseTape b0 b1 ξ k×SparseTape b0 b1 ξ k) : MarkedLine×MarkedLine :=
  let C := sparseC b0 b1 ξ k
  Prod.map (renderCommon C) (renderCommon C) (pairedSparse C h complete p)

theorem read_sparse_measurable {b₀ : ℝ} (b0 : 0<b₀) (b1 : b₀<1) (ξ : ℝ)
    (h : ℤ) (complete : Bool) (k : ℕ×ℕ) :
    Measurable (readSparse b0 b1 ξ h complete k) := by
  let C := sparseC b0 b1 ξ k
  have m := render_common_measurable C
  exact (m.prodMap m).comp (paired_sparse_measurable C h complete)

theorem read_sparse_exact {b₀ : ℝ} (b0 : 0<b₀) (b1 : b₀<1) (ξ : ℝ)
    (h : ℤ) (complete : Bool) (k : ℕ×ℕ) :
    ((sTapeLaw b0 b1 ξ k).prod (sTapeLaw b0 b1 ξ k)).map (readSparse b0 b1 ξ h complete k)=
      ((literalSparse b0 b1 ξ k.1 k.2).law).prod ((literalSparse b0 b1 ξ k.1 k.2).law) := by
  let C := sparseC b0 b1 ξ k
  let q₁ := sparseUpper b0 b1 ξ k
  let q₀ := sparseLower b0 b1 ξ k
  let P := commonWorldLaw C q₁ q₀
  have m := render_common_measurable C
  change (P.prod P).map (Prod.map (renderCommon C) (renderCommon C) ∘ pairedSparse C h complete)=_
  rw [←Measure.map_map (m.prodMap m) (paired_sparse_measurable C h complete),
    paired_sparse_exact C h complete q₁ q₀,←Measure.map_prod_map _ _ m m,
    common_marked_line_exact]
  rfl

def readCharts {b₀ : ℝ} (b0 : 0<b₀) (b1 : b₀<1) (ξ : ℝ) (h : ℤ) (complete : Bool)
    (w : RawPair b0 b1 ξ) : LayerCharts :=
  (pairedTape h complete w.1,
    (fun j=>readDense h complete j (w.2.1 j),
     fun k=>readSparse b0 b1 ξ h complete k (w.2.2 k)))

theorem read_charts_measurable {b₀ : ℝ} (b0 : 0<b₀) (b1 : b₀<1) (ξ : ℝ)
    (h : ℤ) (complete : Bool) : Measurable (readCharts b0 b1 ξ h complete) :=
  ((paired_tape_measurable h complete).comp measurable_fst).prodMk
    ((Measurable.of_eval fun j=>(read_dense_measurable h complete j).comp
       ((measurable_pi_apply j).comp (measurable_fst.comp measurable_snd))).prodMk
     (Measurable.of_eval fun k=>(read_sparse_measurable b0 b1 ξ h complete k).comp
       ((measurable_pi_apply k).comp (measurable_snd.comp measurable_snd))))

abbrev denseMarks (D : ℕ→MarkLayer) : Measure (ℕ→MarkedLine) :=
  Measure.infinitePi (fun j=>(D j).law)

abbrev chartLaw (D : ℕ→MarkLayer) (S : ℕ→ℕ→MarkLayer) : Measure LayerCharts :=
  ((iid ℤ fairCoin).prod (iid ℤ fairCoin)).prod
    ((Measure.infinitePi (fun j=>((D j).law).prod ((D j).law))).prod
     (Measure.infinitePi (fun k : ℕ×ℕ=>((S k.1 k.2).law).prod ((S k.1 k.2).law))))

theorem read_charts_exact {b₀ bstar ξ : ℝ} (b0 : 0<b₀) (b1 : b₀<1)
    (bs : bstar∈Icc (0:ℝ) 1) (hξ : 0≤ξ)
    (Q : (j : ℕ)→Measure (Grain (denseWidth j))) [∀ j,IsProbabilityMeasure (Q j)]
    (h : ℤ) (complete : Bool) :
    (rawPairLaw b0 b1 bs hξ Q).map (readCharts b0 b1 ξ h complete)=
      chartLaw (denseSchedule bs hξ Q) (literalSparse b0 b1 ξ) := by
  let d := fun (x : ∀ j : ℕ,DenseTape j×DenseTape j) j=>readDense h complete j (x j)
  let s := fun (x : ∀ k : ℕ×ℕ,SparseTape b0 b1 ξ k×SparseTape b0 b1 ξ k) k=>
    readSparse b0 b1 ξ h complete k (x k)
  have md : Measurable d := Measurable.of_eval fun j=>(read_dense_measurable h complete j).comp (measurable_pi_apply _)
  have ms : Measurable s := Measurable.of_eval fun k=>(read_sparse_measurable b0 b1 ξ h complete k).comp (measurable_pi_apply _)
  unfold rawPairLaw
  change (Measure.prod _ (Measure.prod _ _)).map (Prod.map (pairedTape h complete) (Prod.map d s))=_
  rw [←Measure.map_prod_map _ _ (paired_tape_measurable h complete) (md.prodMap ms),
    paired_tape_exact h complete fairCoin,←Measure.map_prod_map _ _ md ms,
    Measure.infinitePi_map_pi _ (read_dense_measurable h complete),
    Measure.infinitePi_map_pi _ (read_sparse_measurable b0 b1 ξ h complete)]
  simp_rw [read_dense_exact bs hξ Q h complete,read_sparse_exact b0 b1 ξ h complete]

private def unrow {I X : Type*} (w : I→X×X) : (I→X)×(I→X) :=
  (fun i=>(w i).1,fun i=>(w i).2)

private theorem unrow_measurable {I X : Type*} [MeasurableSpace X] :
    Measurable (unrow : (I→X×X)→(I→X)×(I→X)) :=
  (Measurable.of_eval fun i=>measurable_fst.comp (measurable_pi_apply i)).prodMk
    (Measurable.of_eval fun i=>measurable_snd.comp (measurable_pi_apply i))

private theorem unrow_law {I X : Type*} [MeasurableSpace X] (μ : I→Measure X)
    [∀ i,IsProbabilityMeasure (μ i)] :
    (Measure.infinitePi (fun i=>(μ i).prod (μ i))).map unrow=
      (Measure.infinitePi μ).prod (Measure.infinitePi μ) := by
  rw [←row_zip_law μ μ,Measure.map_map unrow_measurable rowZip_measurable]
  rw [show unrow ∘ rowZip = (id : (I→X)×(I→X)→_) by funext x; cases x; rfl,Measure.map_id]

private theorem pair_shuffle {A B C D : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] [MeasurableSpace D]
    (a : Measure A) (b : Measure B) (c : Measure C) (d : Measure D)
    [IsProbabilityMeasure a] [IsProbabilityMeasure b] [IsProbabilityMeasure c] [IsProbabilityMeasure d] :
    MeasurePreserving (fun w : (A×B)×(C×D)=>((w.1.1,w.2.1),(w.1.2,w.2.2)))
      ((a.prod b).prod (c.prod d)) ((a.prod c).prod (b.prod d)) := by
  have x : MeasurePreserving (fun w : B×(C×D)=>(w.2.1,w.1,w.2.2))
      (b.prod (c.prod d)) (c.prod (b.prod d)) :=
    (measurePreserving_prodAssoc c b d).comp
      ((Measure.measurePreserving_swap (μ:=b) (ν:=c)).prod (MeasurePreserving.id d) |>.comp
        ((measurePreserving_prodAssoc b c d).symm MeasurableEquiv.prodAssoc))
  exact ((measurePreserving_prodAssoc a c (b.prod d)).symm MeasurableEquiv.prodAssoc).comp
    (((MeasurePreserving.id a).prod x).comp (measurePreserving_prodAssoc a b (c.prod d)))

def unzipGrouped (w : LayerCharts) : GroupInput×GroupInput :=
  (((w.1.1,fun j=>(w.2.1 j).1),fun k=>(w.2.2 k).1),
   ((w.1.2,fun j=>(w.2.1 j).2),fun k=>(w.2.2 k).2))

theorem unzip_grouped_exact (D : ℕ→MarkLayer) (S : ℕ→ℕ→MarkLayer) :
    MeasurePreserving unzipGrouped (chartLaw D S)
      (((stackLaw D).prod (sparseGridLaw S)).prod ((stackLaw D).prod (sparseGridLaw S))) := by
  let B := iid ℤ fairCoin
  let L := denseMarks D
  let M := sparseGridLaw S
  let U := Prod.map (id : BinaryLine×BinaryLine→BinaryLine×BinaryLine) (Prod.map (unrow (I:=ℕ) (X:=MarkedLine)) (unrow (I:=ℕ×ℕ) (X:=MarkedLine)))
  have mu := (measurable_id : Measurable (id : BinaryLine×BinaryLine→BinaryLine×BinaryLine)).prodMap
    ((unrow_measurable (I:=ℕ) (X:=MarkedLine)).prodMap (unrow_measurable (I:=ℕ×ℕ) (X:=MarkedLine)))
  have lu : MeasurePreserving U (chartLaw D S) ((B.prod B).prod ((L.prod L).prod (M.prod M))) := by
    refine ⟨mu,?_⟩
    unfold chartLaw U
    rw [←Measure.map_prod_map _ _ measurable_id (unrow_measurable.prodMap unrow_measurable),
      Measure.map_id,←Measure.map_prod_map _ _ unrow_measurable unrow_measurable,
      unrow_law (fun j=>(D j).law),unrow_law (fun k : ℕ×ℕ=>(S k.1 k.2).law)]
    rfl
  have ls := (MeasurePreserving.id (B.prod B)).prod (pair_shuffle L L M M)
  have lg := pair_shuffle B B (L.prod M) (L.prod M)
  have e := (measurePreserving_prodAssoc B L M).symm MeasurableEquiv.prodAssoc
  exact (e.prod e).comp (lg.comp (ls.comp lu))

def renderedPair {b₀ : ℝ} (b0 : 0<b₀) (b1 : b₀<1) (ξ : ℝ) (h : ℤ) (complete : Bool)
    (w : RawPair b0 b1 ξ) : BinaryLine×BinaryLine :=
  let u := unzipGrouped (readCharts b0 b1 ξ h complete w)
  (settled (splitGroup originalDepth u.1),settled (splitGroup originalDepth u.2))

/-- Both full binary completions have the exact independent product of the
original B342 native material law; this also covers the two raw originals. -/
theorem native_rendered_pair_law {b₀ bstar ξ : ℝ} (b0 : 0<b₀) (b1 : b₀<1)
    (bs : bstar∈Icc (0:ℝ) 1) (hξ : 0≤ξ)
    (Q : (j : ℕ)→Measure (Grain (denseWidth j))) [∀ j,IsProbabilityMeasure (Q j)]
    (h : ℤ) (complete : Bool) :
    MeasurePreserving (renderedPair b0 b1 ξ h complete) (rawPairLaw b0 b1 bs hξ Q)
      ((nativeMaterial b0 b1 (mixEta_nonneg ξ) bs hξ Q).prod
       (nativeMaterial b0 b1 (mixEta_nonneg ξ) bs hξ Q)) := by
  let D := denseSchedule bs hξ Q
  let S := literalSparse b0 b1 ξ
  have A : MeasurePreserving (readCharts b0 b1 ξ h complete) (rawPairLaw b0 b1 bs hξ Q)
      (chartLaw D S) := ⟨read_charts_measurable b0 b1 ξ h complete,read_charts_exact b0 b1 bs hξ Q h complete⟩
  have B := unzip_grouped_exact D S
  have C : MeasurePreserving (splitGroup originalDepth) ((stackLaw D).prod (sparseGridLaw S))
      (stackLaw (mixedSchedule originalDepth D S)) :=
    ⟨splitGroup_measurable originalDepth,split_group_law originalDepth D S⟩
  have E : MeasurePreserving settled (stackLaw (mixedSchedule originalDepth D S))
      (nativeMaterial b0 b1 (mixEta_nonneg ξ) bs hξ Q) :=
    ⟨settled_measurable,rfl⟩
  exact ((E.comp C).prod (E.comp C)).comp (B.comp A)

end
end C186Mixed
