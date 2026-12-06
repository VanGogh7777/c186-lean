module
public import C186BA.PureCount

@[expose] public section


/-! The literal B329 selected starts, the B331 good shared geometry,
and the B333 actual root register law are pasted on one measured
world. Independent leaf tapes are used only after fixing the geometry. -/
namespace C186BA
open Set Filter MeasureTheory C186AR C186AS C186AT C186AW C186AX C186AY C186AZ
open scoped Classical ENNReal BigOperators C186AS C186AR Topology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 50000

def goodFrame {J : Type*} (C : Config R) (H : ℕ) (a : ℤ) (w : J→ℤ) (N : J→ℕ) : Set Geometry :=
  (topCover C H a \ ⋃ j,windowFailure C (w j) (N j)) \ descendantBad C.rates H a

theorem good_frame_meas {J : Type*} [Fintype J] (C : Config R) (H : ℕ) (a : ℤ)
    (w : J→ℤ) (N : J→ℕ) : MeasurableSet (goodFrame C H a w N) :=
  ((top_cover_meas C H a).diff (MeasurableSet.iUnion fun j=>window_failure_meas C (w j) (N j))).diff
    (descendant_bad_meas C.rates H a)

def readyFloor (C : Config R) (N : ℕ) : ℝ :=
  prefixFraction*((N/(3*C.width):ℕ):ℝ)/(8*(C.width:ℝ))

def pureWindowLoss (C : Config R) (N : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (16*(C.width:ℝ)/(prefixFraction*((N/(3*C.width):ℕ):ℝ)))

def physicallyReadyWorld {J : Type*} (C : Config R) (H : ℕ) (a : ℤ)
    (w : J→ℤ) (N : J→ℕ) : Set (SparseWorld C) :=
  { v | v.1∈goodFrame C H a w N ∧ actualRootOn C a (v.1,v.2.1)=true ∧
    ∀ j,readyFloor C (N j) ≤
      (physicalReadyCount C (w j) (N j/(3*C.width)) v.1 (renderSparse C v):ℝ) }

theorem physically_ready_world_meas {J : Type*} [Fintype J] (C : Config R) (H : ℕ) (a : ℤ)
    (w : J→ℤ) (N : J→ℕ) : MeasurableSet (physicallyReadyWorld C H a w N) := by
  let G (v : SparseWorld C) := v.1
  let T (v : SparseWorld C) := v.2.1
  let Rf (v : SparseWorld C) := (G v,T v)
  let Z (v : SparseWorld C) := (G v,renderSparse C v)
  have mG : Measurable G := measurable_fst
  have mT : Measurable T := measurable_fst.comp measurable_snd
  have mRf : Measurable Rf := mG.prodMk mT
  have mZ : Measurable Z := mG.prodMk (renderSparse_measurable C)
  let U : Set (SparseWorld C) := G ⁻¹' goodFrame C H a w N
  let V : Set (SparseWorld C) := (actualRootOn C a ∘ Rf) ⁻¹' {true}
  let X (j : J) : Set (SparseWorld C) :=
    (fun (v : SparseWorld C) =>
      (physicalReadyCount C (w j) (N j/(3*C.width)) (Z v).1 (Z v).2:ℝ)) ⁻¹' Ici (readyFloor C (N j))
  have mU : MeasurableSet U := mG (good_frame_meas C H a w N)
  have mV : MeasurableSet V := ((actual_root_on_meas C a).comp mRf) (measurableSet_singleton true)
  have mX (j : J) : MeasurableSet (X j) := by
    let f (v : Geometry×MarkedLine) := physicalReadyCount C (w j) (N j/(3*C.width)) v.1 v.2
    let cast (n : ℕ) := (n:ℝ)
    have mf : Measurable f := physical_ready_count_meas C (w j) (N j/(3*C.width))
    have mc : Measurable cast := measurable_of_countable _
    change MeasurableSet ((cast ∘ f ∘ Z) ⁻¹' Ici (readyFloor C (N j)))
    exact (mc.comp (mf.comp mZ)) measurableSet_Ici
  have e : physicallyReadyWorld C H a w N=U∩(V∩⋂ j,X j) := by
    ext v
    simp only [physicallyReadyWorld,U,V,X,Set.mem_ofPred_eq,Set.mem_inter_iff,Set.mem_preimage,
      Set.mem_singleton_iff,Set.mem_iUnion,Set.mem_iInter,Set.mem_Ici,Function.comp_apply,G,T,Rf,Z]
  rw [e]
  exact mU.inter (mV.inter (MeasurableSet.iInter mX))

private theorem leaf_ready_meas (C : Config R) (a : ℤ) (n : ℕ) (u : Geometry) :
    Measurable (leafReadyCount C a n u) := by
  let f (v : LeafField C) (i : Fin n) :=
    quietWord (v (bottomChosen C a i.val u)).2.1
  let g (v : Fin n→Bool) := ((bottomRuns C a n u).filter fun i=>v i=true).card
  change Measurable (g ∘ f)
  exact (measurable_of_finite g).comp (Measurable.of_eval fun _=>
    (measurable_of_finite (fun z : LeafSample C.width=>quietWord z.2.1)).comp (measurable_pi_apply _))

private theorem window_leaf_fails (C : Config R) {q : ℕ} (hq : 0<q)
    (hS : C.width=2^q) (bit : BinaryRead q) (nonzero : bit≠0)
    (a : ℤ) (N : ℕ) (u : Geometry) (ok : u∉windowFailure C a N)
    (hn : 0<N/(3*C.width)) :
    let F := actualFields q hq C.width hS
    (leafFieldLaw C (flaggedWordLaw F bit) (unflaggedCodeLaw F bit))
      {v | (leafReadyCount C a (N/(3*C.width)) u v:ℝ)<readyFloor C N} ≤ pureWindowLoss C N := by
  dsimp only
  let n := N/(3*C.width)
  let m := (bottomRuns C a n u).card
  have n0 : (0:ℝ)<n := by exact_mod_cast hn
  have low : prefixFraction*(n:ℝ)/2≤(m:ℝ) := le_of_not_gt ok
  have mp : 0<(m:ℝ) := (div_pos (mul_pos prefix_fraction_pos n0) (by norm_num)).trans_le low
  have mp' : 0<m := by exact_mod_cast mp
  have w0 : (0:ℝ)<C.width := by exact_mod_cast C.positiveWidth
  have floor : readyFloor C N≤(m:ℝ)/(4*(C.width:ℝ)) := by
    have d : 0<4*(C.width:ℝ) := by positivity
    unfold readyFloor
    apply (le_div_iff₀ d).mpr
    have h : prefixFraction*(n:ℝ)/(8*(C.width:ℝ))*(4*(C.width:ℝ))=prefixFraction*(n:ℝ)/2 := by
      field_simp
      ring
    exact h.trans_le low
  refine (measure_mono (fun v hv=>lt_of_lt_of_le hv floor)).trans
    ((actual_leaf_count_tail C hq hS bit nonzero a n u mp').trans ?_)
  apply ENNReal.ofReal_le_ofReal
  change 8*(C.width:ℝ)/(m:ℝ)≤16*(C.width:ℝ)/(prefixFraction*(n:ℝ))
  have P : 0<prefixFraction*(n:ℝ) := mul_pos prefix_fraction_pos n0
  apply (div_le_div_iff₀ mp P).mpr
  have z := mul_le_mul_of_nonneg_right low (show 0≤16*(C.width:ℝ) by positivity)
  nlinarith only [z]

private theorem selected_physical_eq_leaf (C : Config R) (a : ℤ) (n N : ℕ)
    (fits : n*(3*C.width)≤N) (u : Geometry) (v : Innovations C) {l r : ℤ}
    (root : ∀ i : bottomRuns C a n u,rootAt C u (selectedStart C a n u i)=some (l,r))
    (on : v.1 l (shapeOf C.rates u l r)=(shapeActive C (shapeOf C.rates u l r)).oneWord) :
    physicalReadyCount C a n u (renderSparse C (u,v))=leafReadyCount C a n u v.2 := by
  unfold physicalReadyCount leafReadyCount
  congr 1
  apply Finset.filter_congr
  intro i hi
  let j : bottomRuns C a n u := ⟨i,hi⟩
  have h := (selected_window_fit C a n N fits u j).1
  exact (congrArg (fun b : Bool=>b=true) (activated_physical_prefix h (root j) v on)).to_iff

/-- Paste the actual measured covering geometry, selected starts,
and original all-one register on the same native world; allow a
finite family of windows without requiring their leaf events to
be independent. -/
theorem native_measured_ready_lower {J : Type*} [Fintype J] (C : Config R)
    {q H : ℕ} (hq : 0<q) (hS : C.width=2^q) (bit : BinaryRead q) (hb : bit≠0)
    (H0 : 0<H) (a : ℤ) (w : J→ℤ) (N : J→ℕ)
    (wL : ∀ j,a≤w j) (wR : ∀ j,w j+(N j:ℤ)≤a+(H:ℤ))
    (runs : ∀ j,0<N j/(3*C.width)) :
    let F := actualFields q hq C.width hS
    let f := protectedFloor C.b C.eta C.s (physicalLengthBudget C.rates H)
      (physicalArityBudget C.rates H) R
    (ENNReal.ofReal (f*flagP C.s)*(1-∑ j,pureWindowLoss C (N j)))*uniformLine (goodFrame C H a w N) ≤
      (sparseWorldLaw C (flaggedWordLaw F bit) (unflaggedCodeLaw F bit)) (physicallyReadyWorld C H a w N) := by
  dsimp only
  let F := actualFields q hq C.width hS
  let U := flaggedWordLaw F bit
  let V := unflaggedCodeLaw F bit
  let M := leafFieldLaw C U V
  let P := innovationLaw C U V
  let G := goodFrame C H a w N
  let B := physicallyReadyWorld C H a w N
  let f := protectedFloor C.b C.eta C.s (physicalLengthBudget C.rates H)
    (physicalArityBudget C.rates H) R
  let c := ENNReal.ofReal (f*flagP C.s)*(1-∑ j,pureWindowLoss C (N j))
  have mG : MeasurableSet G := good_frame_meas C H a w N
  have mB : MeasurableSet B := physically_ready_world_meas C H a w N
  have checked (u : Geometry) : G.indicator (fun _=>c) u≤P (Prod.mk u ⁻¹' B) := by
    by_cases ug : u∈G
    · rw [Set.indicator_of_mem ug]
      obtain ⟨l,r,rt,_,atom⟩ := native_top_all_one_floor C ug.1.1 ug.2 H0
      let key := shapeOf C.rates u l r
      let A : Set (RootField C) := {v | v l key=(shapeActive C key).oneWord}
      let Z (j : J) : Set (LeafField C) :=
        {v | (leafReadyCount C (w j) (N j/(3*C.width)) u v:ℝ)<readyFloor C (N j)}
      have mZ : MeasurableSet (⋃ j,Z j) := MeasurableSet.iUnion fun j=>
        ((measurable_of_countable (fun n : ℕ=>(n:ℝ))).comp (leaf_ready_meas C _ _ u)) measurableSet_Iio
      have Zbound : M (⋃ j,Z j)≤∑ j,pureWindowLoss C (N j) := by
        apply (measure_iUnion_fintype_le M Z).trans
        apply Finset.sum_le_sum
        intro j _
        have ok : u∉windowFailure C (w j) (N j) := fun h=>ug.1.2 (Set.mem_iUnion.mpr ⟨j,h⟩)
        exact window_leaf_fails C hq hS bit hb (w j) (N j) u ok (runs j)
      have remain : 1-(∑ j,pureWindowLoss C (N j)) ≤ M (⋃ j,Z j)ᶜ := by
        rw [measure_compl mZ (measure_ne_top _ _),measure_univ]
        exact tsub_le_tsub_left Zbound _
      have Hpos : (0:ℤ)<H := by exact_mod_cast H0
      have rr : rootAt C u a=some (l,r) := rt a ⟨le_rfl,by omega⟩
      have incl : A ×ˢ (⋃ j,Z j)ᶜ ⊆ Prod.mk u ⁻¹' B := by
        rintro ⟨x,y⟩ ⟨ha,hz⟩
        change u∈G ∧ actualRootOn C a (u,x)=true ∧
          ∀ j,readyFloor C (N j)≤
            (physicalReadyCount C (w j) (N j/(3*C.width)) u (renderSparse C (u,(x,y))):ℝ)
        refine ⟨ug,?_,?_⟩
        · unfold actualRootOn
          change rootAt C u a = some (l,r) at rr
          rw [rr]
          exact decide_eq_true_eq.mpr ha
        · intro j
          let n := N j/(3*C.width)
          have fits : n*(3*C.width)≤N j := Nat.div_mul_le_self _ _
          have root (i : bottomRuns C (w j) n u) : rootAt C u (selectedStart C (w j) n u i)=some (l,r) := by
            have T := selected_window_fit C (w j) n (N j) fits u i
            apply rt
            exact ⟨(wL j).trans T.2.1,by
              have p : (0:ℤ)<C.width := by exact_mod_cast C.positiveWidth
              have q := (T.2.2.trans (wR j))
              omega⟩
          rw [selected_physical_eq_leaf C (w j) n (N j) fits u (x,y) root ha]
          exact le_of_not_gt (fun h=>hz (Set.mem_iUnion.mpr ⟨j,h⟩))
      calc
        c≤P (A ×ˢ (⋃ j,Z j)ᶜ) := by
          unfold P innovationLaw
          rw [Measure.prod_prod]
          exact mul_le_mul' atom remain
        _≤_ := measure_mono incl
    · rw [Set.indicator_of_notMem ug]
      exact bot_le
  change c*uniformLine G≤(uniformLine.prod P) B
  rw [Measure.prod_apply mB]
  calc
    _=(∫⁻ u,G.indicator (fun _=>c) u ∂uniformLine) := by
      rw [lintegral_indicator mG,lintegral_const,Measure.restrict_apply_univ]
    _≤_ := lintegral_mono checked

private theorem run_fraction_lower (C : Config R) (N : ℕ) (hn : 0<N/(3*C.width)) :
    (N:ℝ)≤6*(C.width:ℝ)*((N/(3*C.width):ℕ):ℝ) := by
  let n := N/(3*C.width)
  have h : 0<3*C.width := by have := C.positiveWidth;omega
  have lt : N<(3*C.width)*(n+1) := Nat.lt_mul_div_succ _ h
  have d : n+1≤2*n := by omega
  have q := Nat.mul_le_mul_left (3*C.width) d
  have E : N≤6*C.width*n := by
    have R : 3*C.width*(2*n)=6*C.width*n := by ring
    rw [←R]
    exact lt.le.trans q
  exact_mod_cast E

/-- The emitted count and conditional failure have the native
N/S² and S²/N rates with explicit constants, no clipped final run. -/
theorem physical_window_rates (C : Config R) (N : ℕ) (hn : 0<N/(3*C.width)) :
    prefixFraction*(N:ℝ)/(48*(C.width:ℝ)^2)≤readyFloor C N ∧
      pureWindowLoss C N≤ENNReal.ofReal (96*(C.width:ℝ)^2/(prefixFraction*(N:ℝ))) := by
  have x : (0:ℝ)<C.width := by exact_mod_cast C.positiveWidth
  have n : (0:ℝ)<(N/(3*C.width):ℕ) := by exact_mod_cast hn
  have N0 : 0<N := by
    by_contra! e
    have ez : N=0 := by omega
    simp [ez] at hn
  have NP : (0:ℝ)<N := by exact_mod_cast N0
  have F := run_fraction_lower C N hn
  unfold readyFloor pureWindowLoss
  constructor
  · apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have E := mul_le_mul_of_nonneg_left F (show 0≤8*prefixFraction*(C.width:ℝ) by
      have := prefix_fraction_pos;positivity)
    nlinarith only [E]
  · apply ENNReal.ofReal_le_ofReal
    apply (div_le_div_iff₀ (mul_pos prefix_fraction_pos n) (mul_pos prefix_fraction_pos NP)).mpr
    have E := mul_le_mul_of_nonneg_left F (show 0≤16*prefixFraction*(C.width:ℝ) by
      have := prefix_fraction_pos;positivity)
    nlinarith only [E]

def frameLower {J : Type*} [Fintype J] (C : Config R) (H : ℕ) (N : J→ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal topCoverFloor -
    (∑ j,ENNReal.ofReal (1/(prefixFraction^2*((N j/(3*C.width):ℕ):ℝ)))) - descendantLoss R H

/-- The integrated lower bound at the original dyadic scales, on
literal native ready-prefix counts, including the native activation
power and both explicit (distinct) geometry and leaf-count losses. -/
theorem original_measured_ready_power {b₀ η ζ : ℝ}
    (b0 : 0<b₀) (b1 : b₀<1) (η1 : 1≤η) (ζ0 : 0<ζ) {R : ℕ} (R0 : 0<R)
    {J : Type*} [Fintype J] :
    ∀ᶠ j : ℕ in atTop, ∀ (fit : partialWidth j≤horizonScale j) (s : ℕ) (s0 : 0<s)
      (δ : UnitRate) (hp : flagP s=(δ:ℝ)/(partialWidth j:ℝ)^3),
      packetBudget b₀ R j*(1+(partialWidth j:ℝ))^(-η)/2≤(δ:ℝ) →
      ∀ (q : ℕ) (hq : 0<q) (hS : partialWidth j=2^q),
      let H := horizonScale j
      let C := originalConfig H (partialWidth j) R s (partial_width_pos j) fit s0 δ hp
        (packetBudget b₀ R j) η (packet_budget_pos b0 R j) (packet_budget_lt_one b0 b1 R j) (by linarith)
      let F := actualFields q hq C.width hS
      let bit := nativeBinaryRead q hq
      ∀ (a : ℤ) (w : J→ℤ) (N : J→ℕ), (∀ i,a≤w i) → (∀ i,w i+(N i:ℤ)≤a+(H:ℤ)) →
        (∀ i,0<N i/(3*C.width)) →
        (ENNReal.ofReal ((H:ℝ)^(-(η+2/(R:ℝ)+ζ)))*(1-∑ i,pureWindowLoss C (N i)))*frameLower C H N ≤
          (sparseWorldLaw C (flaggedWordLaw F bit) (unflaggedCodeLaw F bit))
            (physicallyReadyWorld C H a w N) := by
  let A : ℝ := (R:ℝ)*(η+4)+1
  have η0 : 0≤η := by linarith
  have A0 : 0<A := by dsimp [A];positivity
  let ε := ζ/A
  have ε0 : 0<ε := div_pos ζ0 A0
  have ep : A*ε=ζ := by dsimp [ε];field_simp
  filter_upwards [original_power_inputs b0 η0 ε0 R] with j inputs
  intro fit s s0 δ hp band q hq hS
  dsimp only
  intro a w N wL wR hn
  let H := horizonScale j
  let C := originalConfig H (partialWidth j) R s (partial_width_pos j) fit s0 δ hp
        (packetBudget b₀ R j) η (packet_budget_pos b0 R j) (packet_budget_lt_one b0 b1 R j) η0
  have S2 : 1<C.width := by
    change 1<partialWidth j
    rw [hS]
    exact one_lt_pow₀ (by norm_num) hq.ne'
  have H2 : 1<H := S2.trans_le fit
  have H1 : (1:ℝ)≤H := by exact_mod_cast H2.le
  have rp : ∀ i,0<(C.rates i:ℝ) := actualThreshold_pos (partial_width_pos j) fit
  have top : (C.rates (Fin.last R):ℝ)=1/(H:ℝ) :=
    original_top_threshold (partial_width_pos j) fit R0
  obtain ⟨two,bsmall,sized,len,ary⟩ := inputs fit s δ hp band
  have f := protected_atom_power H1 η1 ε0.le R0 _ _ two bsmall sized len ary
  change (H:ℝ)^(-(η+2/(R:ℝ)+A*ε))≤_ at f
  rw [ep] at f
  have fg := top_typical_geometry C H2 a w N S2 top rp hn
  have checked := native_measured_ready_lower C hq hS (nativeBinaryRead q hq)
    (nativeBinaryRead_nonzero q hq) (zero_lt_one.trans H2) a w N wL wR hn
  exact (mul_le_mul' (mul_le_mul' (ENNReal.ofReal_le_ofReal f) le_rfl) fg).trans checked

end
end C186BA
