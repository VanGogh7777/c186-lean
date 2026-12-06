module

public import C186BM.Observed

@[expose] public section

/-! Actual split-cell event per depth, without a second parser. -/
namespace C186Uniform
open Set Finset MeasureTheory ProbabilityTheory C186AR C186AL C186AQ C186AS
  C186BG C186BH C186BI C186BJ C186BK C186BL C186BM
open scoped Classical ENNReal C186AR C186AS C186BF C186BG C186BH
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option linter.style.haveILetI false

/-- Exact keyed/raw equality from the checked native register proof, at its
already-matched typed tape rather than at its final register observation. -/
private theorem native_key_tape (C : Config D) {u : Geometry} {x l r : ℤ}
    (b : rootAt C u x=some (l,r)) (w : PhysicalUpdateField C) :
    let c := shapeOf C.rates u l r
    let h := actual_shape_admissible C.rates C.descending (cellAt_some.mp b)
    keySites C l c h w = nativeTape C b w := by
  let c := shapeOf C.rates u l r
  have h : admissible c := actual_shape_admissible C.rates C.descending (cellAt_some.mp b)
  change keySites C l c h w = commonForestTapes C u (fun _ : Unit => x)
    (fun _ => l) (fun _ => r) (fun _ => b) w ()
  funext q
  unfold keySites commonForestTapes
  change projectNode C _ _ (nodeTree _ q) _ _=projectNode C _ _ (nodeTree _ q) _ _
  have et : keyTrace C c h=physicalRootTrace C b := true_root_key_trace C b
  have ei : nodeInterval (keyTrace C c h) q=pathInterval C b q := by rw [et];rfl
  let v := pathInterval C b q
  have er : crop c v.1 v.2.1 v.2.2=pathShape C b q :=
    true_crop_shape C (pathAddress C b q).1 u l r
      (native_node_interval (physicalRootTrace C b) q).2.2.2.1.le
      (native_node_interval (physicalRootTrace C b) q).2.2.1
  -- Compare both raw projections with the same typed address and input tree.
  have align (v₁ v₂ : ℕ×ℕ×ℕ) (hv : v₁=v₂) (h₁ : v₁.1≤D) (h₂ : v₂.1≤D)
      (c₁ : Shape v₁.1) (c₂ : Shape v₂.1) (hc : HEq c₁ c₂)
      (e₁ : nodeTree (shapeTree C.s C.s0 c) q=shapeTree C.s C.s0 c₁)
      (e₂ : nodeTree (shapeTree C.s C.s0 c) q=shapeTree C.s C.s0 c₂) :
      let A : PhysicalNode D := (⟨v₁.1,Nat.lt_succ_of_le h₁⟩,l+(v₁.2.1:ℤ))
      let B : PhysicalNode D := (⟨v₂.1,Nat.lt_succ_of_le h₂⟩,l+(v₂.2.1:ℤ))
      projectNode C A c₁ _ e₁ (w A)=projectNode C B c₂ _ e₂ (w B) := by
    subst v₂
    cases eq_of_heq hc
    rfl
  exact align _ _ ei (native_node_interval (keyTrace C c h) q).1
    (native_node_interval (physicalRootTrace C b) q).1 _ _
    (HEq.trans (by rw [ei]) (heq_of_eq er)) _ _


private theorem changed_path_congr (C : Config D) (T : PacketTree (flagP C.s))
    (t : GeneTape C T) (v w : LeafPath T) (n : ℕ)
    (p : cutPath T v n = cutPath T w n) :
    changedAt C T t v n ↔ changedAt C T t w n := by
  induction T generalizing n with
  | leaf => rfl
  | node m d cs ih =>
    cases n with
    | zero => rfl
    | succ n =>
      rcases v with ⟨i,v⟩
      rcases w with ⟨j,w⟩
      have e := Option.some.inj p
      have k : i=j := congrArg Sigma.fst e
      subst j
      exact ih i (takeChild C t i) v w n (eq_of_heq (Sigma.mk.inj_iff.mp e).2)

private theorem changed_measurable (C : Config D) (T : PacketTree (flagP C.s))
    (v : LeafPath T) (n : ℕ) : MeasurableSet {t : GeneTape C T | changedAt C T t v n} := by
  induction T generalizing n with
  | leaf => simp [changedAt]
  | node m d cs ih =>
    have ch (i : Fin (m+1)) : Measurable (takeChild C (m:=m) (d:=d) (cs:=cs) · i) :=
      Measurable.of_eval fun _=>measurable_pi_apply _
    cases n with
    | zero =>
      let g (t : GeneTape C (.node m d cs)) : EvalWord C (.node m d cs) :=
        fun j=>bottomUp C (cs j) (takeChild C t j)
      have mg : Measurable g := Measurable.of_eval fun j=>(bottom_up_measurable C _).comp (ch j)
      let A : Set (EvalWord C (.node m d cs) × EvalWord C (.node m d cs)) := {z|z.1≠z.2}
      change MeasurableSet ((fun t=>(bottomUp C (.node m d cs) t,g t))⁻¹' A)
      exact ((bottom_up_measurable C _).prodMk mg) A.to_countable.measurableSet
    | succ n =>
      change MeasurableSet ((fun t => takeChild C (m:=m) (d:=d) (cs:=cs) t v.1) ⁻¹'
        {s | changedAt C (cs v.1) s v.2 n})
      exact ch v.1 (ih v.1 v.2 n)

/-- Same-world native closed-cell deduplication using one actual parser. -/
private theorem recenter (C : Config D) {u : Geometry} {s l r h : ℤ}
    (b : rootAt C u s=some (l,r)) (j : ℕ)
    (at_h : rootAt (prefixConfig C (cutLevel C b j)) u h=some (cutBounds C b j))
    (w : PhysicalUpdateField C) :
    ∃ bh : rootAt C u h=some (l,r),
      cutBounds C bh j=cutBounds C b j ∧
      (nativeChangedAt C b w j ↔ nativeChangedAt C bh w j) := by
  let p := cutPath (NativeT C u l r) (nativeRoute C b) j
  have span := native_node_interval (physicalRootTrace C b) p
  have Hb := cellAt_some.mp at_h
  have top := cellAt_some.mp b
  have rc : (l : ℤ)+((shapeOf C.rates u l r).1:ℤ)=r := by
    change l+((r-l).toNat:ℤ)=r
    rw [Int.toNat_of_nonneg (sub_nonneg.mpr (top.1.trans top.2.1.le))]
    omega
  have rt : ((nodeInterval (physicalRootTrace C b) p).2.2:ℤ)≤
     ((shapeOf C.rates u l r).1:ℤ) := by exact_mod_cast span.2.2.1
  have hl : l≤h := by
    have e := Hb.1
    change l+((pathInterval C b p).2.1:ℤ)≤h at e
    omega
  have hr : h<r := by
    have e := Hb.2.1
    change h<l+((pathInterval C b p).2.2:ℤ) at e
    change ((pathInterval C b p).2.2:ℤ)≤_ at rt
    omega
  have bh : rootAt C u h=some (l,r) := cellAt_some.mpr ⟨hl,hr,top.2.2⟩
  have k : cutLevel C bh j=cutLevel C b j :=
    Fin.ext ((native_cut_is_actual_cell C bh j).1.trans (native_cut_is_actual_cell C b j).1.symm)
  have bd : cutBounds C bh j=cutBounds C b j := by
    have E := (native_cut_is_actual_cell C bh j).2
    change rootAt (prefixConfig C (cutLevel C bh j)) u h=some (cutBounds C bh j) at E
    rw [k] at E
    exact Option.some.inj (E.symm.trans at_h)
  have eq : p = cutPath (NativeT C u l r) (nativeRoute C bh) j := by
    apply native_node_address_injective l (physicalRootTrace C b)
    have e : nodeAddress l (physicalRootTrace C b) p =
      nodeAddress l (physicalRootTrace C bh) (cutPath (NativeT C u l r) (nativeRoute C bh) j) :=
      Prod.ext (congrArg Fin.val k.symm) (congrArg Prod.fst bd.symm)
    exact e
  have nt : nativeTape C b w=nativeTape C bh w :=
    (native_key_tape C b w).symm.trans (native_key_tape C bh w)
  refine ⟨bh,bd,?_⟩
  unfold nativeChangedAt
  rw [nt]
  exact changed_path_congr C _ _ _ _ _ eq

private theorem key_tape_measurable (C : Config D) (l : ℤ) (c : Shape D) (h : admissible c) :
    Measurable (keySites C l c h) := by
  apply Measurable.of_eval
  intro v
  exact (project_node_measurable _ _ _ _ _).comp (measurable_pi_apply _)

def keyFlag (C : Config D) (h : ℤ) (j m : ℕ) (l : ℤ) (c : Shape D)
    (w : PhysicalUpdateField C) : Bool :=
  if hc : admissible c then
    if hx : offset h l < c.1 then
      let T := shapeTree C.s C.s0 c
      let v := shapeRoute C.s C.s0 c (offset h l) hx
      let z := nodeInterval (keyTrace C c hc) (cutPath T v j)
      decide (m≤z.2.2-z.2.1 ∧ changedAt C T (keySites C l c hc w) v j)
    else false
  else false

private theorem key_flag_measurable (C : Config D) (h : ℤ) (j m : ℕ) (l : ℤ) (c : Shape D) :
    Measurable (keyFlag C h j m l c) := by
  classical
  unfold keyFlag
  split
  · rename_i hc
    split
    · rename_i hx
      apply measurable_to_countable'
      intro b
      cases b with
      | true =>
        simp only [Set.preimage,Set.mem_singleton_iff,decide_eq_true_eq]
        exact (MeasurableSet.const _).inter
          (key_tape_measurable C l c hc (changed_measurable C _ _ j))
      | false =>
        simp only [Set.preimage,Set.mem_singleton_iff,decide_eq_false_iff_not]
        exact ((MeasurableSet.const _).inter
          (key_tape_measurable C l c hc (changed_measurable C _ _ j))).compl
    · exact measurable_const
  · exact measurable_const

private theorem key_flag_exact (C : Config D) {u : Geometry} {h l r : ℤ}
    (b : rootAt C u h=some (l,r)) (j m : ℕ) (w : PhysicalUpdateField C) :
    keyFlag C h j m l (shapeOf C.rates u l r) w=true ↔
      m≤((cutBounds C b j).2-(cutBounds C b j).1).toNat ∧ nativeChangedAt C b w j := by
  let c := shapeOf C.rates u l r
  have hc : admissible c := actual_shape_admissible C.rates C.descending (cellAt_some.mp b)
  have hx : offset h l<c.1 := offset_lt_cell b
  unfold keyFlag
  rw [dite_eq_left hc,dite_eq_left hx,decide_eq_true_eq]
  change (m≤_ ∧ changedAt C _ (keySites C l c hc w) (nativeRoute C b) j) ↔ _
  rw [native_key_tape C b w,true_root_key_trace C b]
  dsimp only [nativeChangedAt,cutBounds,pathInterval]
  have calc_len (a z : ℕ) :
      z-a = ((l+(z:ℤ))-(l+(a:ℤ))).toNat := by
    omega
  rw [calc_len]
  rfl

/-- Genuine length-gated update on the one top route from the split site. -/
def nodeFlag (C : Config D) (h : ℤ) (j m : ℕ) (w : CommonWorld C) : Bool :=
  match rootAt C w.1 h with
  | none => false
  | some (l,r) => keyFlag C h j m l (shapeOf C.rates w.1 l r) w.2.1

theorem node_flag_measurable (C : Config D) (h : ℤ) (j m : ℕ) :
    Measurable (nodeFlag C h j m) := by
  let g (w : CommonWorld C) := rootAt C w.1 h
  let F (s : Option Cell) (w : CommonWorld C) :=
    match s with
    | none=>false
    | some (l,r)=>keyFlag C h j m l (shapeOf C.rates w.1 l r) w.2.1
  have mg : Measurable g := (cellAt_measurable (C.rates (Fin.last D)) h).comp measurable_fst
  change Measurable (fun w=>F (g w) w)
  apply switch_measurable mg F
  rintro (_|⟨l,r⟩)
  · exact measurable_const
  · let shape (w : CommonWorld C) := shapeOf C.rates w.1 l r
    let f (c : Shape D) (w : CommonWorld C) := keyFlag C h j m l c w.2.1
    have ms : Measurable shape := (shapeOf_measurable C.rates l r).comp measurable_fst
    change Measurable (fun w=>f (shape w) w)
    exact switch_measurable ms f
      (fun c=>(key_flag_measurable C h j m l c).comp (measurable_fst.comp measurable_snd))

def halfGapCost (C : Config D) (m : ℕ) : ℝ := C.b*(1+(m:ℝ))^(-C.eta)

theorem half_gap_cost_nonneg (C : Config D) (m : ℕ) : 0≤halfGapCost C m :=
  mul_nonneg C.b0.le (Real.rpow_nonneg (by positivity) _)

theorem half_gap_cost_anti (C : Config D) {m M : ℕ} (h : m≤M) :
    halfGapCost C M≤halfGapCost C m := by
  apply mul_le_mul_of_nonneg_left _ C.b0.le
  apply Real.rpow_le_rpow_of_nonpos (by positivity) _ (neg_nonpos.mpr C.eta0)
  exact add_le_add_right (Nat.cast_le.mpr h) 1

private theorem node_flag_by_geometry (C : Config D) (Q₁ Q₀ : Measure (Grain C.width))
    [IsProbabilityMeasure Q₁] [IsProbabilityMeasure Q₀] (h : ℤ) (j m : ℕ) (u : Geometry) :
    ((physicalUpdateLaw C).prod (leafFieldLaw C Q₁ Q₀))
      {p | nodeFlag C h j m (u,p)=true}≤ENNReal.ofReal (halfGapCost C m) := by
  cases e : rootAt C u h with
  | none =>
    have E : {p : PhysicalUpdateField C×LeafField C | nodeFlag C h j m (u,p)=true}=∅ := by
      ext p
      simp [nodeFlag,e]
    rw [E,measure_empty]
    exact zero_le
  | some lr =>
    obtain ⟨l,r⟩ := lr
    let F := keyFlag C h j m l (shapeOf C.rates u l r)
    have mF : Measurable F := key_flag_measurable _ _ _ _ _ _
    let A := {w : PhysicalUpdateField C | nativeChangedAt C e w j}
    let len := ((cutBounds C e j).2-(cutBounds C e j).1).toNat
    have E : {p : PhysicalUpdateField C×LeafField C | nodeFlag C h j m (u,p)=true}=
        Prod.fst ⁻¹' (F ⁻¹' {true}) := by
      ext p
      simp [nodeFlag,e,F]
    rw [E,←Measure.map_apply measurable_fst (mF (measurableSet_singleton _)),
        Measure.map_fst_prod,measure_univ,one_smul]
    by_cases H : m≤len
    · have G : F ⁻¹' {true}=A := by
        ext w
        exact (key_flag_exact C e j m w).trans (and_iff_right H)
      rw [G]
      have B := native_selected_change_probability C e j
      change (physicalUpdateLaw C).real A≤halfGapCost C len at B
      rw [←ENNReal.ofReal_toReal (measure_ne_top (physicalUpdateLaw C) _)]
      exact ENNReal.ofReal_le_ofReal (B.trans (half_gap_cost_anti C H))
    · have G : F ⁻¹' {true}=∅ := by
        ext w
        simp only [Set.mem_preimage,Set.mem_singleton_iff,Set.mem_empty_iff_false]
        exact (key_flag_exact C e j m w).trans ⟨fun t=>H t.1,False.elim⟩
      rw [G,measure_empty]
      exact zero_le

theorem node_flag_mass (C : Config D) (Q₁ Q₀ : Measure (Grain C.width))
    [IsProbabilityMeasure Q₁] [IsProbabilityMeasure Q₀] (h : ℤ) (j m : ℕ) :
    commonWorldLaw C Q₁ Q₀ {w | nodeFlag C h j m w=true}≤ENNReal.ofReal (halfGapCost C m) := by
  unfold commonWorldLaw
  have mE : MeasurableSet {w : CommonWorld C | nodeFlag C h j m w=true} :=
    node_flag_measurable C h j m (measurableSet_singleton true)
  rw [Measure.prod_apply mE]
  calc
    _≤∫⁻ _ : Geometry, ENNReal.ofReal (halfGapCost C m) ∂uniformLine :=
      lintegral_mono (node_flag_by_geometry C Q₁ Q₀ h j m)
    _=_ := by rw [lintegral_const,measure_univ,mul_one]

theorem node_flag_of_reaching (C : Config D) (w : CommonWorld C) {h y : ℤ} {m : ℕ}
    (gap : (m:ℤ)≤(h-y).natAbs) (s : splitUpdateReaches C w h y) :
    ∃ j : Fin (D+1),nodeFlag C h j m w=true := by
  obtain ⟨x,l,r,b,j,jD,H,B,Y⟩:=s
  obtain ⟨b',eq,hch⟩:= recenter C b j B w.2.1
  let a := cutBounds C b j
  have walls := cellAt_some.mp B
  have len : m≤(a.2-a.1).toNat := by
    have h₁ : a.1≤h := walls.1
    have h₂ : h<a.2 := walls.2.1
    have y₁ : a.1≤y := Y.1
    have y₂ : y<a.2 := Y.2
    omega
  refine ⟨⟨j,by omega⟩,?_⟩
  unfold nodeFlag
  rw [b']
  apply (key_flag_exact C b' j m _).mpr
  rw [eq]
  exact ⟨len,hch.mp H⟩

end
end C186Uniform
