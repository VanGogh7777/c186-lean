module
public import C186AL.PacketTree
public import C186AL.LaterOverwrite

@[expose] public section


/-! At any finite physical leaf path the native evaluated affine/residual
mixture preserves the whole child law. Therefore the conditional original
code-use probability is restored to delta without independent leaf flags. -/
noncomputable section
namespace C186AQ
open Classical Finset C186AL C186F
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false

def bernoulli (p : ℝ) : Bool → ℝ := endpoints p false true

theorem bernoulli_law {p : ℝ} (p0 : 0≤p) (p1 : p≤1) : law (bernoulli p) :=
  endpoints_law p0 p1 _ _

theorem bernoulli_read (p : ℝ) (f : Bool→ℝ) :
    ex (bernoulli p) f=(1-p)*f false+p*f true := endpoint_ex _ _ _ _

private theorem join_projection {p b η : ℝ} {m : ℕ} (b0 : 0<b) (b1 : b<1) (η0 : 0≤η)
    (d : NodeData p m) (C : Fin (m+1)→Active p) (j : Fin (m+1)) (f : (C j).Word→ℝ) :
    let A := joinActual b0 b1 η0 d C
    @ex A.Word A.finite A.lawFun (fun x=>f (x j)) = @ex (C j).Word (C j).finite (C j).lawFun f := by
  let : Field d.K := d.field
  let : Fintype d.K := d.finite
  let inst (i : Fin (m+1)) : Fintype (C i).Word := (C i).finite
  let τ := chosenWeight b η d C
  let lo := fun i=>(C i).zeroWord
  let hi := fun i=>(C i).oneWord
  let P := fun i=>(C i).lawFun
  have H (i : Fin (m+1)) : protectedBy (flagRate d.selection) τ (P i) (lo i) (hi i) := by
    refine transfer_protection (rate_unit d.selection).1 (rate_unit d.selection).2
      (chosenWeight_child b η d C i) ?_
    rw [d.ratio]
    exact (C i).protected_mass
  exact merge_child d.selection d.sites (chosenWeight_range b0 b1 η0 d C).2
    (fun i=>(C i).goodLaw) H j f

def LeafPath {p : ℝ} : PacketTree p → Type
  | .leaf => PUnit
  | .node m _ cs => Σ j : Fin (m+1),LeafPath (cs j)

def readLeaf {p b η : ℝ} (p0 : 0≤p) (p1 : p≤1) (b0 : 0<b) (b1 : b<1) (η0 : 0≤η) :
    ∀ T : PacketTree p, LeafPath T → (evaluate p0 p1 b0 b1 η0 T).Word → Bool
  | .leaf, _, z => z
  | .node _ _ cs, l, z => readLeaf p0 p1 b0 b1 η0 (cs l.1) l.2 (z l.1)

theorem evaluated_leaf_marginal {p b η : ℝ} (p0 : 0≤p) (p1 : p≤1)
    (b0 : 0<b) (b1 : b<1) (η0 : 0≤η) (T : PacketTree p) (f : Bool→ℝ) :
    ∀ l : LeafPath T, let A := evaluate p0 p1 b0 b1 η0 T
      @ex A.Word A.finite A.lawFun (fun z=>f (readLeaf p0 p1 b0 b1 η0 T l z)) = ex (bernoulli p) f := by
  induction T with
  | leaf => intro _; rfl
  | node m d cs ih =>
    intro l
    let C := fun j=>evaluate p0 p1 b0 b1 η0 (cs j)
    let proj := fun z=>f (readLeaf p0 p1 b0 b1 η0 (cs l.1) l.2 z)
    exact (join_projection b0 b1 η0 d C l.1 proj).trans (ih l.1 l.2)

def otherCode (δ p : ℝ) : ℝ := (δ-p)/(1-p)

theorem other_code_unit {δ p : ℝ} (p1 : p<1) (low : p≤δ) (high : δ≤1) :
    0≤otherCode δ p ∧ otherCode δ p≤1 := by
  have z : 0<1-p := sub_pos.mpr p1
  exact ⟨div_nonneg (sub_nonneg.mpr low) z.le,(div_le_one z).mpr (by linarith)⟩

/-- Code-use under the original flag-conditioned kernel, independent of
the payload values on a coded leaf. A flag was code and zero high
coefficients, so the conditional non-flag code rate is (delta−p)/(1−p). -/
theorem leaf_code_mass {δ p b η : ℝ} (p0 : 0≤p) (p1 : p<1)
    (b0 : 0<b) (b1 : b<1) (η0 : 0≤η) (T : PacketTree p) (l : LeafPath T) :
    let A := evaluate p0 p1.le b0 b1 η0 T
    @ex A.Word A.finite A.lawFun (fun z=>ex (bernoulli (otherCode δ p)) (fun extra=>
      if readLeaf p0 p1.le b0 b1 η0 T l z || extra then 1 else 0)) = δ := by
  change _=δ
  let f (v : Bool) := ex (bernoulli (otherCode δ p)) (fun extra=>if v || extra then (1:ℝ) else 0)
  change @ex _ (evaluate p0 p1.le b0 b1 η0 T).finite (evaluate p0 p1.le b0 b1 η0 T).lawFun
    (fun z=>f (readLeaf p0 p1.le b0 b1 η0 T l z))=δ
  rw [evaluated_leaf_marginal p0 p1.le b0 b1 η0 T f l]
  unfold f
  rw [bernoulli_read]
  simp only [Bool.false_or,Bool.true_or,ite_true]
  rw [bernoulli_read,bernoulli_read]
  change (1-p)*((1-otherCode δ p)*0+otherCode δ p*1)+
    p*((1-otherCode δ p)*1+otherCode δ p*1)=δ
  have z : (1-p)≠0 := (sub_pos.mpr p1).ne'
  unfold otherCode
  field_simp
  ring

/-- A possible start is linked to its physical upper root and its path
in that root's finite native tree. The word of a root is drawn only once. -/
structure Forest (K : Type) (p : ℝ) where
  tree : K→PacketTree p
  root : K→K
  route : ∀ i,LeafPath (tree (root i))

section ForestLaw
variable {K : Type} [Fintype K] [DecidableEq K]
variable {δ p b η : ℝ} (p0 : 0≤p) (p1 : p<1) (b0 : 0<b) (b1 : b<1) (η0 : 0≤η)
variable (G : Forest K p)

def cell (j : K) := evaluate p0 p1.le b0 b1 η0 (G.tree j)
def flagMass (z : ∀ j,(cell p0 p1 b0 b1 η0 G j).Word) : ℝ :=
  ∏ j,(cell p0 p1 b0 b1 η0 G j).lawFun (z j)

def codeMass : (K→Bool)→ℝ := by
  let inst (j : K) : Fintype (cell p0 p1 b0 b1 η0 G j).Word := (cell p0 p1 b0 b1 η0 G j).finite
  let q := coupleIndependent (flagMass p0 p1 b0 b1 η0 G)
    (independent (fun _ : K=>bernoulli (otherCode δ p)))
  exact push (fun x i=>readLeaf p0 p1.le b0 b1 η0 (G.tree (G.root i)) (G.route i) (x.1 (G.root i)) || x.2 i) q

theorem codeMass_law (low : p≤δ) (high : δ≤1) : law (codeMass (δ:=δ) p0 p1 b0 b1 η0 G) := by
  let inst (j : K) : Fintype (cell p0 p1 b0 b1 η0 G j).Word := (cell p0 p1 b0 b1 η0 G j).finite
  have base : law (flagMass p0 p1 b0 b1 η0 G) :=
    independent_law _ (fun j=>(cell p0 p1 b0 b1 η0 G j).goodLaw)
  have u := other_code_unit p1 low high
  unfold codeMass
  apply C186AL.push_law
  exact independent_pair_law base (independent_law _ (fun _=>bernoulli_law u.1 u.2))

theorem codeMass_coordinate (low : p≤δ) (high : δ≤1) (i : K) :
    ex (codeMass (δ:=δ) p0 p1 b0 b1 η0 G) (fun z=>if z i then 1 else 0)=δ := by
  let inst (j : K) : Fintype (cell p0 p1 b0 b1 η0 G j).Word := (cell p0 p1 b0 b1 η0 G j).finite
  let flag := fun (z : ∀ j,(cell p0 p1 b0 b1 η0 G j).Word)=>readLeaf p0 p1.le b0 b1 η0 (G.tree (G.root i)) (G.route i) (z (G.root i))
  let q := independent (fun _ : K=>bernoulli (otherCode δ p))
  let z0 := fun (z : ∀ j,(cell p0 p1 b0 b1 η0 G j).Word) (v : K→Bool)=>
    if flag z || v i then (1:ℝ) else 0
  unfold codeMass
  rw [C186AL.push_ex]
  change ex (coupleIndependent (flagMass p0 p1 b0 b1 η0 G) q) (fun z=>z0 z.1 z.2)=δ
  rw [independent_pair_ex _ _ z0]
  have u := other_code_unit p1 low high
  simp_rw [show ∀ z,ex q (z0 z)=ex (bernoulli (otherCode δ p)) (fun v=>if flag z || v then 1 else 0) from
    fun z=>independent_marginal _ (fun _=>bernoulli_law u.1 u.2) i (fun v=>if flag z || v then 1 else 0)]
  unfold flagMass
  change ex (independent (fun j=>(cell p0 p1 b0 b1 η0 G j).lawFun))
    (fun z=>ex (bernoulli (otherCode δ p))
      (fun extra=>if readLeaf p0 p1.le b0 b1 η0 (G.tree (G.root i)) (G.route i) (z (G.root i)) || extra then 1 else 0))=δ
  let f (w : (cell p0 p1 b0 b1 η0 G (G.root i)).Word) := ex (bernoulli (otherCode δ p))
    (fun extra=>if readLeaf p0 p1.le b0 b1 η0 (G.tree (G.root i)) (G.route i) w || extra then (1:ℝ) else 0)
  apply (independent_marginal _ (fun j=>(cell p0 p1 b0 b1 η0 G j).goodLaw) (G.root i) f).trans
  exact leaf_code_mass p0 p1 b0 b1 η0 (G.tree (G.root i)) (G.route i)

end ForestLaw

end C186AQ
