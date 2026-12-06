module
public import C186DenseCost.DensePhysical
public import ModelPreview
public import ProjectionAudit
@[expose] public section
noncomputable section
open Classical Set Finset MeasureTheory
open scoped Classical ENNReal C186AR C186AS D09Standalone.C186AR D09Standalone.C186AS
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 9600000
namespace D09GeometryAudit
open C186AL C186AQ

def mapNode {p : ℝ} {m : ℕ} (d : C186AL.NodeData p m) :
    D09Standalone.C186AL.NodeData p m :=
  ⟨d.K, d.field, d.finite, d.selection, d.sites, d.length, d.ratio⟩

theorem rootNode_transport (s m len : ℕ) (h : 0 < s) :
    mapNode (C186AN.rootNode s m len h) = D09Standalone.C186AN.rootNode s m len h := rfl

def mapTree {p : ℝ} : C186AL.PacketTree p → D09Standalone.C186AL.PacketTree p
  | .leaf => .leaf
  | .node m d cs => .node m (mapNode d) (fun j => mapTree (cs j))

def leafPathEquiv {p : ℝ} : ∀ t : C186AL.PacketTree p,
    C186AQ.LeafPath t ≃ D09Standalone.C186AQ.LeafPath (mapTree t)
  | .leaf => Equiv.refl _
  | .node _ _ cs => Equiv.sigmaCongrRight (fun j => leafPathEquiv (cs j))

theorem geometry_cell_eq (z : ℤ → Bool) (x : ℤ) :
    C186AS.cellAt z x = D09Standalone.C186AS.cellAt z x := rfl

theorem shape_eq {D : ℕ} (ρ : Fin (D+1) → C186AR.UnitRate) (u : ℤ → ℝ) (l r : ℤ) :
    C186AS.shapeOf ρ u l r = D09Standalone.C186AS.shapeOf ρ u l r := rfl

theorem parse_tree_eq (s : ℕ) (s0 : 0 < s) (marks : ℕ → ℕ → Bool)
    (nested : ∀ k x, marks (k+1) x=true → marks k x=true) :
    ∀ k l r (walls : C186AS.Walls (marks k) l r),
    mapTree (C186AS.parseCore s s0 marks nested k l r walls).tree =
      (D09Standalone.C186AS.parseCore s s0 marks nested k l r walls).tree := by
  intro k
  induction k with
  | zero => intros; rfl
  | succ k ih =>
    intro l r walls
    simp only [C186AS.parseCore, D09Standalone.C186AS.parseCore, Nat.rec_add_one, mapTree]
    rw [rootNode_transport]
    congr 1
    funext j
    exact ih _ _ _

theorem cast_sigma_at {I : Type} {A B : I → Type} (e : A = B) (i : I) (f : A i) :
    cast (congrArg (fun C : I → Type => Sigma C) e) ⟨i, f⟩ =
      ⟨i, cast (congrFun e i) f⟩ := by
  subst B
  rfl

theorem route_node_eq {p : ℝ} {m : ℕ}
    {a : C186AL.NodeData p m} {b : D09Standalone.C186AL.NodeData p m}
    {O : Fin (m+1) → C186AL.PacketTree p} {N : Fin (m+1) → D09Standalone.C186AL.PacketTree p}
    (t : mapTree (.node m a O) = .node m b N) (c : ∀ j, mapTree (O j) = N j)
    (i : Fin (m+1)) (r : C186AQ.LeafPath (O i)) :
    cast (congrArg D09Standalone.C186AQ.LeafPath t) (leafPathEquiv (.node m a O) ⟨i, r⟩) =
      ⟨i, cast (congrArg D09Standalone.C186AQ.LeafPath (c i)) (leafPathEquiv (O i) r)⟩ := by
  exact cast_sigma_at (funext fun j => congrArg D09Standalone.C186AQ.LeafPath (c j)) i (leafPathEquiv (O i) r)

theorem parse_route_eq (s : ℕ) (s0 : 0 < s) (marks : ℕ → ℕ → Bool)
    (nested : ∀ k x, marks (k+1) x=true → marks k x=true) :
    ∀ k l r (walls : C186AS.Walls (marks k) l r) (i : ℕ) (li : l ≤ i) (ir : i < r),
    let o := C186AS.parseCore s s0 marks nested k l r walls
    let n := D09Standalone.C186AS.parseCore s s0 marks nested k l r walls
    cast (congrArg D09Standalone.C186AQ.LeafPath (parse_tree_eq s s0 marks nested k l r walls))
      (leafPathEquiv o.tree (o.route i li ir)) = n.route i li ir := by
  intro k
  induction k with
  | zero => intros; rfl
  | succ k ih =>
    intro l r walls i li ir
    simp only [C186AS.parseCore, D09Standalone.C186AS.parseCore, Nat.rec_add_one]
    refine (route_node_eq (parse_tree_eq s s0 marks nested (k+1) l r walls)
      (fun j => parse_tree_eq s s0 marks nested k _ _ _) _ _).trans ?_
    exact congrArg (Sigma.mk _) (ih _ _ _ _ _ _)


theorem shape_tree_eq {D : ℕ} (s : ℕ) (s0 : 0 < s) (c : C186AS.Shape D) :
    mapTree (C186AS.shapeTree s s0 c) = D09Standalone.C186AS.shapeTree s s0 c := by
  classical
  have A : C186AS.admissible c = D09Standalone.C186AS.admissible c := rfl
  by_cases h : C186AS.admissible c
  · have h' : D09Standalone.C186AS.admissible c := Eq.mp A h
    rw [C186AS.shapeTree,dite_eq_left h,D09Standalone.C186AS.shapeTree,dite_eq_left h']
    exact parse_tree_eq s s0 (C186AS.table c) h.1 D 0 c.1 h.2
  · have h' : ¬ D09Standalone.C186AS.admissible c := fun k => h (Eq.mpr A k)
    rw [C186AS.shapeTree,dite_eq_right h,D09Standalone.C186AS.shapeTree,dite_eq_right h']
    rfl

theorem branch_route_transport {p : ℝ}
    {o o' : C186AL.PacketTree p} {n n' : D09Standalone.C186AL.PacketTree p}
    (eo : o = o') (en : n = n') (ht : mapTree o = n) (hw : mapTree o' = n')
    (l : C186AQ.LeafPath o') (r : D09Standalone.C186AQ.LeafPath n')
    (h : cast (congrArg D09Standalone.C186AQ.LeafPath hw) (leafPathEquiv o' l) = r) :
    cast (congrArg D09Standalone.C186AQ.LeafPath ht)
      (leafPathEquiv o (cast (congrArg C186AQ.LeafPath eo.symm) l)) =
    cast (congrArg D09Standalone.C186AQ.LeafPath en.symm) r := by
  subst o'
  subst n'
  exact h

theorem shape_route_eq {D : ℕ} (s : ℕ) (s0 : 0 < s) (c : C186AS.Shape D) (i : ℕ) (hi : i < c.1) :
    cast (congrArg D09Standalone.C186AQ.LeafPath (shape_tree_eq s s0 c))
      (leafPathEquiv (C186AS.shapeTree s s0 c) (C186AS.shapeRoute s s0 c i hi)) =
      D09Standalone.C186AS.shapeRoute s s0 c i hi := by
  classical
  have A : C186AS.admissible c = D09Standalone.C186AS.admissible c := rfl
  unfold C186AS.shapeRoute D09Standalone.C186AS.shapeRoute
  by_cases h : C186AS.admissible c
  · have h' : D09Standalone.C186AS.admissible c := Eq.mp A h
    simp only [dite_eq_left h, dite_eq_left h']
    have eo : C186AS.shapeTree s s0 c = (C186AS.parsedShape s s0 c h).tree := dite_eq_left h
    have en : D09Standalone.C186AS.shapeTree s s0 c = (D09Standalone.C186AS.parsedShape s s0 c h').tree := dite_eq_left h'
    exact branch_route_transport eo en (shape_tree_eq s s0 c)
      (parse_tree_eq s s0 (C186AS.table c) h.1 D 0 c.1 h.2) _ _
      (parse_route_eq s s0 (C186AS.table c) h.1 D 0 c.1 h.2 i (Nat.zero_le _) hi)
  · have h' : ¬ D09Standalone.C186AS.admissible c := fun k => h (Eq.mpr A k)
    simp only [dite_eq_right h, dite_eq_right h']
    have eo : C186AS.shapeTree s s0 c = .leaf := dite_eq_right h
    have en : D09Standalone.C186AS.shapeTree s s0 c = .leaf := dite_eq_right h'
    exact branch_route_transport eo en (shape_tree_eq s s0 c) rfl PUnit.unit PUnit.unit rfl

def mapConfig {D : ℕ} (C : C186AS.Config D) : D09Standalone.C186AS.Config D :=
  ⟨C.s,C.s0,C.width,C.positiveWidth,C.delta,C.pBelow,C.b,C.b0,C.b1,C.eta,C.eta0,
    C.rates,C.descending,C.topPositive,C.bottom⟩

theorem nativeConfigs_eq {b₀ η : ℝ} (b0 : 0 < b₀) (b1 : b₀ < 1) (η0 : 0 ≤ η) (j R : ℕ) :
    mapConfig (C186BD.nativeConfigs b0 b1 η0 j R) = D09Standalone.C186BD.nativeConfigs b0 b1 η0 j R := rfl

def projectNativeActive {p : ℝ} (o : C186AL.Active p) : D09Standalone.C186AL.Active p :=
  ⟨o.Word,o.finite,o.lawFun,o.zeroWord,o.oneWord,o.certified⟩

theorem project_native_join {p b η : ℝ} {m : ℕ} (b0 : 0 < b) (b1 : b < 1) (η0 : 0 ≤ η)
    (d : C186AL.NodeData p m) (C : Fin (m+1) → C186AL.Active p) :
    projectNativeActive (C186AL.joinActual b0 b1 η0 d C) =
      D09Standalone.C186AL.joinActual b0 b1 η0 (mapNode d) (fun j => projectNativeActive (C j)) := rfl

theorem project_native_evaluate {p b η : ℝ} (p0 : 0≤p) (p1 : p≤1) (b0 : 0<b) (b1 : b<1) (η0 : 0≤η)
    (t : C186AL.PacketTree p) :
    projectNativeActive (C186AL.evaluate p0 p1 b0 b1 η0 t) =
      D09Standalone.C186AL.evaluate p0 p1 b0 b1 η0 (mapTree t) := by
  induction t with
  | leaf => rfl
  | node m d cs ih =>
    simp only [C186AL.evaluate, D09Standalone.C186AL.evaluate, mapTree, project_native_join, ih]

theorem cast_pi_at {I : Type} {A B : I → Type} (e : A = B) (f : ∀ i, A i) (i : I) :
    (cast (congrArg (fun C : I → Type => ∀ j, C j) e) f) i = cast (congrFun e i) (f i) := by
  subst B
  rfl

theorem readLeaf_native_eq {p b η : ℝ} (p0 : 0≤p) (p1 : p≤1) (b0 : 0<b) (b1 : b<1) (η0 : 0≤η)
    (t : C186AL.PacketTree p) :
    ∀ (l : C186AQ.LeafPath t) (x : (C186AL.evaluate p0 p1 b0 b1 η0 t).Word),
      D09Standalone.C186AQ.readLeaf p0 p1 b0 b1 η0 (mapTree t) (leafPathEquiv t l)
        (cast (congrArg D09Standalone.C186AL.Active.Word (project_native_evaluate p0 p1 b0 b1 η0 t)) x) =
      C186AQ.readLeaf p0 p1 b0 b1 η0 t l x := by
  induction t with
  | leaf => intro l x; rfl
  | node m d cs ih =>
    intro l x
    obtain ⟨j, l⟩ := l
    simp only [D09Standalone.C186AQ.readLeaf, C186AQ.readLeaf, mapTree, leafPathEquiv,
      Equiv.sigmaCongrRight_apply, Equiv.toFun_as_coe]
    rw [← ih j l (x j)]
    have pointwise : (fun k => (C186AL.evaluate p0 p1 b0 b1 η0 (cs k)).Word) =
        (fun k => (D09Standalone.C186AL.evaluate p0 p1 b0 b1 η0 (mapTree (cs k))).Word) :=
      funext (fun k => congrArg D09Standalone.C186AL.Active.Word (project_native_evaluate p0 p1 b0 b1 η0 (cs k)))
    exact congrArg (D09Standalone.C186AQ.readLeaf p0 p1 b0 b1 η0 (mapTree (cs j))
      (leafPathEquiv (cs j) l)) (cast_pi_at pointwise x j)

theorem shapeActive_eq {D : ℕ} (C : C186AS.Config D) (c : C186AS.Shape D) :
    projectNativeActive (C186AS.shapeActive C c) = D09Standalone.C186AS.shapeActive (mapConfig C) c :=
  (project_native_evaluate (C186AS.flagP_nonneg _) (C186AS.flagP_lt_one C.s0).le
    C.b0 C.b1 C.eta0 (C186AS.shapeTree C.s C.s0 c)).trans
      (congrArg (D09Standalone.C186AL.evaluate (C186AS.flagP_nonneg _) (C186AS.flagP_lt_one C.s0).le
        C.b0 C.b1 C.eta0) (shape_tree_eq C.s C.s0 c))

def registerEquiv {D : ℕ} (C : C186AS.Config D) (c : C186AS.Shape D) :
    C186AS.RootRegister C c ≃ D09Standalone.C186AS.RootRegister (mapConfig C) c :=
  Equiv.cast (congrArg D09Standalone.C186AL.Active.Word (shapeActive_eq C c))

theorem finiteRegister_map {p : ℝ} (old : C186AL.Active p) (new : D09Standalone.C186AL.Active p)
    (h : projectNativeActive old = new) :
    @Measure.map old.Word new.Word ⊤ ⊤
      (Equiv.cast (congrArg D09Standalone.C186AL.Active.Word h))
      (@C186AR.finiteWeight old.Word old.finite ⊤ old.lawFun old.goodLaw) =
      @D09ProjectionAudit.finiteWeightDirect new.Word new.finite ⊤ new.lawFun := by
  subst new
  change @Measure.map old.Word old.Word ⊤ ⊤ id
    (@C186AR.finiteWeight old.Word old.finite ⊤ old.lawFun old.goodLaw) = _
  rw [Measure.map_id]
  exact (@D09ProjectionAudit.finiteWeightDirect_fidelity old.Word old.finite ⊤
    old.lawFun old.goodLaw.1 old.goodLaw.2).symm

theorem rootRegisterLaw_map {D : ℕ} (C : C186AS.Config D) (c : C186AS.Shape D) :
    (C186AS.rootRegisterLaw C c).map (registerEquiv C c) =
      D09Standalone.C186AS.rootRegisterLaw (mapConfig C) c :=
  finiteRegister_map (C186AS.shapeActive C c) (D09Standalone.C186AS.shapeActive (mapConfig C) c) (shapeActive_eq C c)

theorem readLeaf_cast {p b η : ℝ} (p0 : 0≤p) (p1 : p≤1) (b0 : 0<b) (b1 : b<1) (η0 : 0≤η)
    (ot : C186AL.PacketTree p) (nt : D09Standalone.C186AL.PacketTree p) (ht : mapTree ot = nt)
    (ol : C186AQ.LeafPath ot) (nl : D09Standalone.C186AQ.LeafPath nt)
    (hl : cast (congrArg D09Standalone.C186AQ.LeafPath ht) (leafPathEquiv ot ol) = nl)
    (x : (C186AL.evaluate p0 p1 b0 b1 η0 ot).Word) :
    D09Standalone.C186AQ.readLeaf p0 p1 b0 b1 η0 nt nl (cast (congrArg D09Standalone.C186AL.Active.Word
      ((project_native_evaluate p0 p1 b0 b1 η0 ot).trans
        (congrArg (D09Standalone.C186AL.evaluate p0 p1 b0 b1 η0) ht))) x) =
      C186AQ.readLeaf p0 p1 b0 b1 η0 ot ol x := by
  subst nt
  subst nl
  exact readLeaf_native_eq p0 p1 b0 b1 η0 ot ol x

theorem readRegister_map {D : ℕ} (C : C186AS.Config D) (c : C186AS.Shape D) (off : ℕ)
    (x : C186AS.RootRegister C c) :
    D09Standalone.C186AS.readRegister (mapConfig C) c off (registerEquiv C c x) =
      C186AS.readRegister C c off x := by
  by_cases h : off < c.1
  · simp only [D09Standalone.C186AS.readRegister, C186AS.readRegister, dite_eq_left h]
    exact readLeaf_cast _ _ _ _ _ _ _ (shape_tree_eq C.s C.s0 c) _ _
      (shape_route_eq C.s C.s0 c off h) x
  · simp only [D09Standalone.C186AS.readRegister, C186AS.readRegister, dite_eq_right h]

#print axioms nativeConfigs_eq
#print axioms rootRegisterLaw_map
#print axioms readRegister_map
end D09GeometryAudit
end
end
