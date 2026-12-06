module

public import C186Uniform.CellEvent

@[expose] public section

/-! Uniform one-layer comparison of both entire measured half-lines. -/
namespace C186Uniform
open Set Finset MeasureTheory ProbabilityTheory C186AR C186AS C186BH C186BJ C186BK C186BL C186BM
open scoped Classical ENNReal C186AR C186AS C186BF C186BG C186BH
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
set_option maxHeartbeats 1500000

private def nodeBad (C : Config D) (h : ℤ) (m : ℕ) : Set (CommonWorld C) :=
  ⋃ k : Fin (D+1),{w | nodeFlag C h k m w=true}

private theorem node_bad_measurable (C : Config D) (h : ℤ) (m : ℕ) :
    MeasurableSet (nodeBad C h m) :=
  MeasurableSet.iUnion fun k=>node_flag_measurable C h k m (measurableSet_singleton true)

private theorem node_bad_mass (C : Config D) (Q₁ Q₀ : Measure (Grain C.width))
    [IsProbabilityMeasure Q₁] [IsProbabilityMeasure Q₀] (h : ℤ) (m : ℕ) :
    commonWorldLaw C Q₁ Q₀ (nodeBad C h m)≤
      ((D+1:ℕ):ℝ≥0∞)*ENNReal.ofReal (halfGapCost C m) := by
  unfold nodeBad
  refine (measure_iUnion_le _).trans ?_
  apply (tsum_le_tsum (fun k : Fin (D+1)=>node_flag_mass C Q₁ Q₀ h k m)).trans
  rw [tsum_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

private def rawBad (C : Config D) (n : ℕ) : Set (CommonWorld C) :=
  {w | (n:ℤ)<((n/2:ℕ):ℤ)+(C.width:ℤ) ∧ rawBoundaryCode C ((n/2:ℕ):ℤ) w}

private theorem raw_code_measurable (C : Config D) (s : ℤ) :
    Measurable (fun p : PhysicalUpdateField C×LeafField C=>rawCode C p.1 p.2 s) := by
  have F : Measurable (fun w : PhysicalUpdateField C=>rawFlag C w s) :=
    (measurable_pi_apply false).comp (measurable_fst.comp (measurable_pi_apply (0,s)))
  have G : Measurable (fun w : LeafField C=>(w s).1) := measurable_fst.comp (measurable_pi_apply s)
  exact (measurable_of_finite (fun p : Bool×Bool=>p.1 || p.2)).comp (F.prodMap G)

private theorem raw_boundary_measurable (C : Config D) (h : ℤ) :
    MeasurableSet {w : CommonWorld C | rawBoundaryCode C h w} := by
  have m : Measurable (fun w : CommonWorld C=>renderRaw C w h) := by
    have f (s : ℤ) : Measurable (fun w : CommonWorld C=>rawFlag C w.2.1 s) :=
      (measurable_pi_apply false).comp (measurable_fst.comp
        ((measurable_pi_apply (0,s)).comp (measurable_fst.comp measurable_snd)))
    have g (s : ℤ) : Measurable (fun w : CommonWorld C=>w.2.2 s) :=
      (measurable_pi_apply s).comp (measurable_snd.comp measurable_snd)
    apply paintZ_measurable h
    · intro s
      exact ((measurable_pi_apply s).comp (marker_measurable (C.rates 0))).comp measurable_fst
    · intro s
      exact (raw_code_measurable C s).comp measurable_snd
    · intro s i
      exact (measurable_of_finite (fun z : Bool×LeafSample C.width=>
        valueAt (if z.1 then z.2.2.1 else z.2.2.2) i)).comp ((f s).prodMk (g s))
  have e : {w : CommonWorld C | rawBoundaryCode C h w}=
      (fun w : CommonWorld C=>renderRaw C w h) ⁻¹' ({none}ᶜ) := by
    ext w
    unfold renderRaw paintZ
    cases q : latest C.width (bottomMark C w.1) h with
    | none=>simp [rawBoundaryCode,q]
    | some s=>cases t : rawCode C w.2.1 w.2.2 s <;> simp [rawBoundaryCode,q,t]
  rw [e]
  exact m (measurableSet_singleton none).compl

private theorem raw_bad_measurable (C : Config D) (n : ℕ) :
    MeasurableSet (rawBad C n) := (MeasurableSet.const _).inter (raw_boundary_measurable C _)

private theorem raw_bad_mass (C : Config D) (Q₁ Q₀ : Measure (Grain C.width))
    [IsProbabilityMeasure Q₁] [IsProbabilityMeasure Q₀] (n : ℕ)
    (δ : (C.delta:ℝ)≤halfGapCost C C.width) :
    commonWorldLaw C Q₁ Q₀ (rawBad C n)≤ENNReal.ofReal (halfGapCost C (n/2)) := by
  by_cases H : (n:ℤ)<((n/2:ℕ):ℤ)+(C.width:ℤ)
  · have hw : n/2≤C.width := by omega
    have E : rawBad C n={w | rawBoundaryCode C ((n/2:ℕ):ℤ) w} := by ext w;simp only [rawBad,mem_ofPred_eq,H,true_and]
    rw [E]
    exact (raw_boundary_mass C Q₁ Q₀ _).trans
      (ENNReal.ofReal_le_ofReal (δ.trans (half_gap_cost_anti C hw)))
  · have E : rawBad C n=∅ := by ext w;simp only [rawBad,mem_ofPred_eq,H,false_and,mem_empty_iff_false]
    rw [E,measure_empty]
    exact zero_le

def firstWorld {D} {C : Config D} (p : CommonWorld C×CommonWorld C) := p.1
def leftWorld (C : Config D) (h : ℤ) (p : CommonWorld C×CommonWorld C) :=
  commonSplice C h p.1 p.2
def rightWorld (C : Config D) (h : ℤ) (p : CommonWorld C×CommonWorld C) :=
  commonSplice C h p.2 p.1

/-- A mismatch at any coordinate on one actual observed side. -/
def sideMismatch {Ω : Type*} (Q : ℤ → Prop) (F G : Ω → ℤ → Option Bool) : Set Ω :=
  {w | ∃ x : ℤ,Q x ∧ F w x≠G w x}

/-- Mismatch events for the two full observed complementary halves. -/
def halfMismatch (C : Config D) (n : ℕ) : Set (CommonWorld C×CommonWorld C) :=
  sideMismatch (fun x => x≤0) (renderCommon C ∘ firstWorld)
    (renderCommon C ∘ leftWorld C ((n/2:ℕ):ℤ)) ∪
  sideMismatch (fun x => (n:ℤ)≤x) (renderCommon C ∘ firstWorld)
    (renderCommon C ∘ rightWorld C ((n/2:ℕ):ℤ))

private theorem side_mismatch_measurable {Ω : Type*} [MeasurableSpace Ω]
    (Q : ℤ → Prop) (F G : Ω → ℤ → Option Bool) (mf : Measurable F) (mg : Measurable G) :
    MeasurableSet (sideMismatch Q F G) := by
  let N : Set (Option Bool×Option Bool) := {z | z.1≠z.2}
  have mN : MeasurableSet N := (Set.to_countable _).measurableSet
  let U (x : ℤ) (w : Ω) := (F w x,G w x)
  have mU (x : ℤ) : Measurable (U x) :=
    ((measurable_pi_apply x).comp mf).prodMk ((measurable_pi_apply x).comp mg)
  have eq : sideMismatch Q F G = ⋃ x : ℤ,{w | Q x} ∩ (U x ⁻¹' N) := by
    ext w
    simp only [sideMismatch,mem_ofPred_eq,mem_iUnion,mem_inter_iff,Set.mem_preimage,U,N]
  rw [eq]
  exact MeasurableSet.iUnion fun x=>(MeasurableSet.const _).inter (mU x mN)

set_option maxHeartbeats 350000 in
theorem half_mismatch_measurable (C : Config D) (n : ℕ) : MeasurableSet (halfMismatch C n) := by
  let h : ℤ := ((n/2:ℕ):ℤ)
  let f : CommonWorld C×CommonWorld C → ℤ → Option Bool := renderCommon C ∘ firstWorld
  let l : CommonWorld C×CommonWorld C → ℤ → Option Bool := renderCommon C ∘ leftWorld C h
  let r : CommonWorld C×CommonWorld C → ℤ → Option Bool := renderCommon C ∘ rightWorld C h
  have mf : Measurable f := (render_common_measurable C).comp measurable_fst
  have ml : Measurable l := (render_common_measurable C).comp (common_splice_measurable C h)
  have mr : Measurable r :=
    (render_common_measurable C).comp ((common_splice_measurable C h).comp measurable_swap)
  let Q : ℤ → Prop := fun x => x≤0
  let R : ℤ → Prop := fun x => (n:ℤ)≤x
  have a : MeasurableSet (sideMismatch Q f l) := side_mismatch_measurable Q f l mf ml
  have b : MeasurableSet (sideMismatch R f r) := side_mismatch_measurable R f r mf mr
  change MeasurableSet (sideMismatch Q f l ∪ sideMismatch R f r)
  exact a.union b

private theorem roots_ae (C : Config D) (Q₁ Q₀ : Measure (Grain C.width))
    [IsProbabilityMeasure Q₁] [IsProbabilityMeasure Q₀] :
    ∀ᵐ w ∂commonWorldLaw C Q₁ Q₀, AllRoots C w.1 := by
  have g : MeasurePreserving Prod.fst (commonWorldLaw C Q₁ Q₀) uniformLine := by
    refine ⟨measurable_fst,?_⟩
    unfold commonWorldLaw
    rw [Measure.map_fst_prod,measure_univ,one_smul]
  exact g.quasiMeasurePreserving.ae (native_all_roots_ae C)

private theorem mismatches_covered (C : Config D) (n : ℕ) (hn : 0<n)
    (p : CommonWorld C×CommonWorld C)
    (a : AllRoots C p.1.1)
    (b : AllRoots C (leftWorld C ((n/2:ℕ):ℤ) p).1)
    (c : AllRoots C (rightWorld C ((n/2:ℕ):ℤ) p).1)
    (hp : p∈halfMismatch C n) :
    let m := n/2
    let h : ℤ := (m:ℤ)
    let U := nodeBad C h m
    let V := rawBad C n
    p∈(((firstWorld ⁻¹' U ∪ leftWorld C h ⁻¹' U) ∪ rightWorld C h ⁻¹' U) ∪
      (firstWorld ⁻¹' V ∪ rightWorld C h ⁻¹' V)) := by
  let m := n/2
  let h : ℤ := (m:ℤ)
  let L := leftWorld C h p
  let R := rightWorld C h p
  rcases hp with ⟨x,x0,e⟩ | ⟨x,nx,e⟩
  · have xh : x≤h := x0.trans (Int.natCast_nonneg m)
    have e' := observed_left_mismatch_split C p.1 L (h:=h) (y:=x) xh a b
      (fun i hi=>by simp [L,leftWorld,commonSplice,hi])
      (fun i hi=>by simp [L,leftWorld,commonSplice,hi])
      (fun i hi=>by simp [L,leftWorld,commonSplice,hi]) e
    have gap : (m:ℤ)≤(h-x).natAbs := by dsimp [h];omega
    rcases e' with t|t
    · exact Or.inl (Or.inl (Or.inl (Set.mem_iUnion.mpr (node_flag_of_reaching C p.1 gap t))))
    · exact Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr (node_flag_of_reaching C L gap t))))
  · have hx : h<x := by dsimp [h,m];omega
    have e' := observed_right_mismatch_split_or_raw C p.1 R (h:=h) (y:=x) hx a c
      (fun i hi=>by simp [R,rightWorld,commonSplice,not_le.mpr hi])
      (fun i hi=>by simp [R,rightWorld,commonSplice,not_le.mpr hi])
      (fun i hi=>by simp [R,rightWorld,commonSplice,not_le.mpr hi]) e
    have gap : (m:ℤ)≤(h-x).natAbs := by dsimp [h,m];omega
    rcases e' with (t|t)|⟨width,t|t⟩
    · exact Or.inl (Or.inl (Or.inl (Set.mem_iUnion.mpr (node_flag_of_reaching C p.1 gap t))))
    · exact Or.inl (Or.inr (Set.mem_iUnion.mpr (node_flag_of_reaching C R gap t)))
    · exact Or.inr (Or.inl ⟨nx.trans_lt width,t⟩)
    · exact Or.inr (Or.inr ⟨nx.trans_lt width,t⟩)

private theorem exact_half_gap_estimate (C : Config D) (Q₁ Q₀ : Measure (Grain C.width))
    [IsProbabilityMeasure Q₁] [IsProbabilityMeasure Q₀] (n : ℕ) (hn : 0<n)
    (δ : (C.delta:ℝ)≤halfGapCost C C.width) :
    let P := commonWorldLaw C Q₁ Q₀
    (P.prod P) (halfMismatch C n)≤
      ENNReal.ofReal ((3*(D+1:ℝ)+2)*halfGapCost C (n/2)) := by
  let P := commonWorldLaw C Q₁ Q₀
  letI : IsProbabilityMeasure P := by unfold P commonWorldLaw;infer_instance
  let m := n/2
  let h := (m:ℤ)
  let U := nodeBad C h m
  let V := rawBad C n
  let A := @firstWorld D C
  let L := leftWorld C h
  let R := rightWorld C h
  let M := P.prod P
  have a : MeasurePreserving A M P := ⟨measurable_fst,by
    unfold A M firstWorld
    rw [Measure.map_fst_prod,measure_univ,one_smul]⟩
  let Z (p : CommonWorld C×CommonWorld C) := (L p,R p)
  have z : MeasurePreserving Z M M := ⟨(common_splice_measurable C h).prodMk
    ((common_splice_measurable C h).comp measurable_swap),common_splice_product C Q₁ Q₀ h⟩
  have l : MeasurePreserving L M P := a.comp z
  have r : MeasurePreserving R M P :=
    (show MeasurePreserving (Prod.snd : CommonWorld C×CommonWorld C→CommonWorld C) M P from
      ⟨measurable_snd,by unfold M;rw [Measure.map_snd_prod,measure_univ,one_smul]⟩).comp z
  let S := ((A ⁻¹' U ∪ L ⁻¹' U) ∪ R ⁻¹' U) ∪ (A ⁻¹' V ∪ R ⁻¹' V)
  have mono : M (halfMismatch C n)≤M S := by
    apply measure_mono_ae
    filter_upwards [a.quasiMeasurePreserving.ae (roots_ae C Q₁ Q₀),
      l.quasiMeasurePreserving.ae (roots_ae C Q₁ Q₀),r.quasiMeasurePreserving.ae (roots_ae C Q₁ Q₀)]
      with p ap lp rp hp
    exact mismatches_covered C n hn p ap lp rp hp
  have ms : M S≤(M (A ⁻¹' U)+M (L ⁻¹' U)+M (R ⁻¹' U))+(M (A ⁻¹' V)+M (R ⁻¹' V)) :=
    (measure_union_le _ _).trans (add_le_add
      ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl))
      (measure_union_le _ _))
  have mU : MeasurableSet U := node_bad_measurable C h m
  have mV : MeasurableSet V := raw_bad_measurable C n
  have pre {f : CommonWorld C×CommonWorld C→CommonWorld C} (fP : MeasurePreserving f M P)
      {E : Set (CommonWorld C)} (me : MeasurableSet E) : M (f ⁻¹' E)=P E := by
    rw [←Measure.map_apply fP.measurable me,fP.map_eq]
  rw [pre a mU,pre l mU,pre r mU,pre a mV,pre r mV] at ms
  have W := node_bad_mass C Q₁ Q₀ h m
  have B := raw_bad_mass C Q₁ Q₀ n δ
  let b := ENNReal.ofReal (halfGapCost C m)
  let d := ((D+1:ℕ):ℝ≥0∞)
  have exp : (d*b+d*b+d*b)+(b+b)=ENNReal.ofReal ((3*(D+1:ℝ)+2)*halfGapCost C m) := by
    have hc := half_gap_cost_nonneg C m
    have t : d=ENNReal.ofReal (D+1:ℝ) := by
      dsimp [d]
      rw [←ENNReal.ofReal_natCast (D+1)]
      norm_cast
    dsimp [b]
    rw [ENNReal.ofReal_mul (by positivity : 0≤(3*(D+1:ℝ)+2)),
      ENNReal.ofReal_add (by positivity : 0≤(3*(D+1:ℝ))) (by norm_num : 0≤(2:ℝ)),
      ENNReal.ofReal_mul (by norm_num : 0≤(3:ℝ)),←t]
    norm_num
    ring
  exact mono.trans (ms.trans ((add_le_add (add_le_add (add_le_add W W) W) (add_le_add B B)).trans_eq exp))

private theorem logarithmic_cost_bound (C : Config D) (n : ℕ) :
    (3*(D+1:ℝ)+2)*halfGapCost C (n/2)≤
      8*(4:ℝ)^C.eta*(D+1:ℝ)*C.b*(1+(n:ℝ))^(-C.eta) := by
  have h₀ : n≤2*(n/2)+1 := by omega
  have h₁ : (n:ℝ)≤2*((n/2:ℕ):ℝ)+1 := by exact_mod_cast h₀
  have h₂ : (1+(n:ℝ))/4 ≤1+((n/2:ℕ):ℝ) := by
    have T : 0≤((n/2:ℕ):ℝ) := by positivity
    linarith
  have h₃ : ((1+(n:ℝ))/4)^(-C.eta)=(4:ℝ)^C.eta*(1+(n:ℝ))^(-C.eta) := by
    rw [Real.div_rpow (by positivity) (by norm_num),Real.rpow_neg (by norm_num : 0≤(4:ℝ)),div_inv_eq_mul,mul_comm]
  have H : halfGapCost C (n/2)≤C.b*((4:ℝ)^C.eta*(1+(n:ℝ))^(-C.eta)) := by
    apply mul_le_mul_of_nonneg_left _ C.b0.le
    rw [←h₃]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) h₂ (neg_nonpos.mpr C.eta0)
  have J : 3*(D+1:ℝ)+2≤8*(D+1:ℝ) := by
    have hh : 0≤(D:ℝ) := by positivity
    linarith
  calc
    _≤(8*(D+1:ℝ))*halfGapCost C (n/2) :=
      mul_le_mul_of_nonneg_right J (half_gap_cost_nonneg C _)
    _≤(8*(D+1:ℝ))*(C.b*((4:ℝ)^C.eta*(1+(n:ℝ))^(-C.eta))) :=
      mul_le_mul_of_nonneg_left H (by positivity)
    _=_ := by ring

/-- Full native measured marked half-line coupling, uniformly in width and
all marker rates under the original one-layer delta calibration. -/
theorem native_protected_half_line_bound (C : Config D) (Q₁ Q₀ : Measure (Grain C.width))
    [IsProbabilityMeasure Q₁] [IsProbabilityMeasure Q₀] (n : ℕ) (hn : 0<n)
    (δ : (C.delta:ℝ)≤C.b*(1+(C.width:ℝ))^(-C.eta)) :
    let P := commonWorldLaw C Q₁ Q₀
    (P.prod P) (halfMismatch C n)≤
      ENNReal.ofReal (8*(4:ℝ)^C.eta*(D+1:ℝ)*C.b*(1+(n:ℝ))^(-C.eta)) :=
  (exact_half_gap_estimate C Q₁ Q₀ n hn δ).trans
    (ENNReal.ofReal_le_ofReal (logarithmic_cost_bound C n))

end
end C186Uniform
