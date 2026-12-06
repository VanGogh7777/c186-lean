module
public import C186AY.ParserBudget

@[expose] public section


/-! A finite lower envelope of the evaluated native protected
certificate, not an independently chosen recursion or synthetic tree.
We recover the actual dyadic field size at each parsed node. -/
namespace C186AZ
open Set MeasureTheory C186AR C186AL C186AM C186AN C186AS C186AX C186AY
open scoped Classical ENNReal C186AS
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 5000000

private def nativeFieldTags (s : ℕ) {p : ℝ} : PacketTree p→Prop
  | .leaf => True
  | .node m d cs => (@Fintype.card d.K d.finite)=(2:ℕ)^adequatePower s m ∧
      ∀ j,nativeFieldTags s (cs j)

private theorem root_node_card (s m len : ℕ) (s0 : 0<s) :
    @Fintype.card (rootNode s m len s0).K (rootNode s m len s0).finite =
      (2:ℕ)^adequatePower s m := by
  unfold rootNode
  exact dyadic_node_size _ _ _ _ _ _ _

private theorem parser_field_tags (s : ℕ) (s0 : 0<s) (z : ℕ→ℕ→Bool)
    (nested : ∀ k x,z (k+1) x=true→z k x=true) (k a b : ℕ)
    (W : Walls (z k) a b) : nativeFieldTags s (parseCore s s0 z nested k a b W).tree := by
  induction k generalizing a b with
  | zero => exact True.intro
  | succ k ih =>
    rcases W with ⟨ab,al,br,ac⟩
    let A := boundedMarks (z k) a b
    have ne : A.Nonempty := ⟨a,mem_boundedMarks.mpr ⟨le_rfl,ab,nested k a al⟩⟩
    let m := A.card-1
    have eq : A.card=m+1 := (Nat.sub_add_cancel (Finset.card_pos.mpr ne)).symm
    let e := A.orderIsoOfFin eq
    let v (j : Fin (m+1)) := (e j).val
    have V (j : Fin (m+1)) : a≤v j ∧ v j<b ∧ z k (v j)=true :=
      mem_boundedMarks.mp (e j).property
    let w (j : Fin (m+1)) := nextCut (z k) (V j).2.1 (nested k b br)
    have Y (j : Fin (m+1)) : v j<w j ∧ w j≤b ∧ z k (w j)=true ∧
        ∀ u,v j<u→u<w j→z k u=false := nextCut_spec (V j).2.1 (nested k b br)
    have Z (j : Fin (m+1)) : Walls (z k) (v j) (w j) :=
      ⟨(Y j).1,(V j).2.2,(Y j).2.2.1,(Y j).2.2.2⟩
    change @Fintype.card (rootNode s m (b-a) s0).K (rootNode s m (b-a) s0).finite =
        (2:ℕ)^adequatePower s m ∧
      ∀ j : Fin (m+1),nativeFieldTags s (parseCore s s0 z nested k (v j) (w j) (Z j)).tree
    exact ⟨root_node_card _ _ _ _,fun j=>ih (v j) (w j) (Z j)⟩

private theorem shape_field_tags (s : ℕ) (s0 : 0<s) (c : Shape R) :
    nativeFieldTags s (shapeTree s s0 c) := by
  unfold shapeTree
  split
  · rename_i good
    exact parser_field_tags s s0 (table c) good.1 R 0 c.1 good.2
  · exact True.intro

def protectedFloor (b η : ℝ) (s : ℕ) (L B : ℕ→ℕ) : ℕ→ℝ
  | 0 => 1
  | k+1 => min (protectedFloor b η s L B k) (capFloor b η (L (k+1)) (B k)) /
      fieldCeil s (B k)

theorem protected_floor_pos {b : ℝ} (b0 : 0<b) (η : ℝ) (s : ℕ) (L B : ℕ→ℕ) (k : ℕ) :
    0<protectedFloor b η s L B k := by
  induction k with
  | zero => norm_num [protectedFloor]
  | succ k ih =>
    exact div_pos (lt_min ih (cap_floor_pos b0 _ _)) (field_ceil_pos _ _)

private theorem evaluated_floor {b η p : ℝ} (b0 : 0<b) (b1 : b<1) (η0 : 0≤η)
    (p0 : 0≤p) (p1 : p≤1) (s : ℕ) (L B : ℕ→ℕ) (k : ℕ)
    (T : PacketTree p) (tag : nativeFieldTags s T) (cap : treeBudgets L B k T) :
    protectedFloor b η s L B k ≤ (evaluate p0 p1 b0 b1 η0 T).certified := by
  induction k generalizing T with
  | zero =>
    cases T with
    | leaf => exact le_rfl
    | node => exact False.elim cap
  | succ k ih =>
    cases T with
    | leaf => exact False.elim cap
    | node m d cs =>
      have cap : d.length≤L (k+1) ∧ m+1≤B k ∧ ∀ j,treeBudgets L B k (cs j) := cap
      have tag : @Fintype.card d.K d.finite=(2:ℕ)^adequatePower s m ∧
          ∀ j,nativeFieldTags s (cs j) := tag
      have C (j : Fin (m+1)) := ih (cs j) (tag.2 j) (cap.2.2 j)
      rw [evaluated_node_certificate]
      let Q : ℝ := (@Fintype.card d.K d.finite:ℝ)
      have qp : 0<Q := by
        have e : Q=((2:ℕ)^adequatePower s m:ℕ) := by
          change (@Fintype.card d.K d.finite:ℝ)=((2:ℕ)^adequatePower s m:ℕ)
          rw [tag.1]
        rw [e]
        positivity
      have qle : Q≤fieldCeil s (B k) := by
        change (@Fintype.card d.K d.finite:ℝ)≤_
        rw [tag.1,Nat.cast_pow,Nat.cast_ofNat]
        exact adequate_field_bound cap.2.1
      let A := min (protectedFloor b η s L B k) (capFloor b η (L (k+1)) (B k))
      have a0 : 0≤A := (lt_min (protected_floor_pos b0 η s L B k) (cap_floor_pos b0 _ _)).le
      have h : A≤chosenWeight b η d (fun j=>evaluate p0 p1 b0 b1 η0 (cs j)) := by
        unfold chosenWeight
        apply min_le_min
        · exact Finset.le_inf' ⟨0,Finset.mem_univ _⟩ _ (fun j _=>C j)
        · exact capped_weight_bound b0 η0 cap.1 cap.2.1
      exact (div_le_div_of_nonneg_left a0 qp qle).trans
        (div_le_div_of_nonneg_right h qp.le)

/-- Exact finite geometry envelope for the evaluated certificate on
the actual relative-marker parser. The rates and caps are from B331. -/
theorem native_shape_certificate (C : Config R) (c : Shape R) (L B : ℕ→ℕ)
    (cap : treeBudgets L B R (shapeTree C.s C.s0 c)) :
    protectedFloor C.b C.eta C.s L B R≤(shapeActive C c).certified :=
  evaluated_floor C.b0 C.b1 C.eta0 (flagP_nonneg _) (flagP_lt_one C.s0).le
    C.s L B R _ (shape_field_tags C.s C.s0 c) cap

/-- Exact lower probability of the original all-one atom, solely on
the register at the given physical root and its true relative shape. -/
theorem native_register_atom_from_floor (C : Config R) (c : Shape R) (l : ℤ) {f : ℝ}
    (floor : f≤(shapeActive C c).certified) :
    ENNReal.ofReal (f*flagP C.s) ≤
      (tapedRoots C) {t | t l c=(shapeActive C c).oneWord} := by
  have mf : Measurable (fun t : ℤ→RootTape C =>t l c) :=
    (measurable_pi_apply c).comp (measurable_pi_apply l)
  have E : (tapedRoots C) {t | t l c=(shapeActive C c).oneWord}=
      rootRegisterLaw C c {(shapeActive C c).oneWord} := by
    rw [←register_exact C l c,Measure.map_apply mf (measurableSet_singleton _)]
    rfl
  rw [E,rootRegisterLaw]
  change ENNReal.ofReal (f*flagP C.s) ≤ _
  rw [show (finiteWeight (shapeActive C c).lawFun (shapeActive C c).goodLaw)
      {(shapeActive C c).oneWord} =
      ENNReal.ofReal ((shapeActive C c).lawFun (shapeActive C c).oneWord) from by
    have h := finiteWeight_singleton (shapeActive C c).lawFun (shapeActive C c).goodLaw
      (shapeActive C c).oneWord
    rw [measureReal_def] at h
    rw [←h,ENNReal.ofReal_toReal (measure_ne_top _ _)]]
  apply ENNReal.ofReal_le_ofReal
  exact (mul_le_mul_of_nonneg_right floor (flagP_nonneg _)).trans
    (evaluated_all_on (flagP_nonneg _) (flagP_lt_one C.s0).le C.b0 C.b1 C.eta0 _)

/-- The real top geometry supplies the finite floor and its physical
register atom on exactly the root used by the actual observation. -/
theorem native_top_all_one_floor (C : Config R) {H : ℕ} {a : ℤ} {u : Geometry}
    (top : u∈topCover C H a) (good : u∉descendantBad C.rates H a) (H0 : 0<H) :
    ∃ l r : ℤ, (∀ x∈Ico a (a+(H:ℤ)),rootAt C u x=some (l,r)) ∧
      let c := shapeOf C.rates u l r
      let f := protectedFloor C.b C.eta C.s (physicalLengthBudget C.rates H)
        (physicalArityBudget C.rates H) R
      f≤(shapeActive C c).certified ∧
        ENNReal.ofReal (f*flagP C.s)≤(tapedRoots C) {t | t l c=(shapeActive C c).oneWord} := by
  obtain ⟨l,r,_,_,_,_,root,cap⟩ := actual_top_parser_budgets C top good H0
  let c := shapeOf C.rates u l r
  have floor := native_shape_certificate C c _ _ cap
  exact ⟨l,r,root,floor,native_register_atom_from_floor C c l floor⟩

end
end C186AZ
