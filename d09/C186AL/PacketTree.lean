module
public import C186AL.ProtectedMerge
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section


/-! Evaluate the original finite flag tree under a fixed marked geometry.
All-on probabilities are consequences of the actual recursive law. The
random probability of a covering geometry is a different question. -/
noncomputable section
namespace C186AL
open Classical Finset C186F
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

structure NodeData (p : ℝ) (m : ℕ) where
  K : Type
  field : Field K
  finite : Fintype K
  selection : Finset K
  sites : Fin (m+1)↪K
  length : ℕ
  ratio : @flagRate K finite selection=p

inductive PacketTree (p : ℝ) where
  | leaf
  | node (m : ℕ) (d : NodeData p m) (children : Fin (m+1)→PacketTree p)

structure Active (p : ℝ) where
  Word : Type
  finite : Fintype Word
  lawFun : Word→ℝ
  zeroWord : Word
  oneWord : Word
  distinct : oneWord≠zeroWord
  goodLaw : @law Word finite lawFun
  certified : ℝ
  positive : 0<certified
  protected_mass : protectedBy p certified lawFun zeroWord oneWord

def bareLeaf (p : ℝ) (p0 : 0≤p) (p1 : p≤1) : Active p where
  Word := Bool
  finite := inferInstance
  lawFun := endpoints p false true
  zeroWord := false
  oneWord := true
  distinct := by decide
  goodLaw := endpoints_law p0 p1 false true
  certified := 1
  positive := by norm_num
  protected_mass := by intro x;rw [one_mul]

def updateCap (b η : ℝ) (length m : ℕ) : ℝ :=
  b*(1+(length:ℝ))^(-η)/((m:ℝ)+2)

theorem updateCap_range {b η : ℝ} (b0 : 0<b) (b1 : b<1) (η0 : 0≤η) (length m : ℕ) :
    0<updateCap b η length m ∧ updateCap b η length m<1 := by
  have x : 0<(1+(length:ℝ)) := by positivity
  have y : 0<(1+(length:ℝ))^(-η) := Real.rpow_pos_of_pos x _
  have y1 : (1+(length:ℝ))^(-η)≤1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith only [Nat.cast_nonneg (α:=ℝ) length]) (neg_nonpos.mpr η0)
  unfold updateCap
  refine ⟨by positivity,(div_lt_iff₀ (by positivity)).mpr ?_⟩
  rw [one_mul]
  have h : b*(1+(length:ℝ))^(-η)≤b := by simpa using mul_le_mul_of_nonneg_left y1 b0.le
  linarith only [h,b1,Nat.cast_nonneg (α:=ℝ) m]

def chosenWeight {p : ℝ} {m : ℕ} (b η : ℝ) (d : NodeData p m) (children : Fin (m+1)→Active p) :=
  min ((Finset.univ : Finset (Fin (m+1))).inf' ⟨0,mem_univ _⟩ fun j=>(children j).certified)
    (updateCap b η d.length m)

theorem chosenWeight_child {p : ℝ} {m : ℕ} (b η : ℝ) (d : NodeData p m)
    (children : Fin (m+1)→Active p) (j : Fin (m+1)) :
    chosenWeight b η d children≤(children j).certified :=
  (min_le_left _ _).trans (Finset.inf'_le (fun j=>(children j).certified) (mem_univ j))

theorem chosenWeight_range {p b η : ℝ} {m : ℕ} (b0 : 0<b) (b1 : b<1) (η0 : 0≤η)
    (d : NodeData p m) (children : Fin (m+1)→Active p) :
    0<chosenWeight b η d children ∧ chosenWeight b η d children<1 := by
  have h := updateCap_range b0 b1 η0 d.length m
  constructor
  · unfold chosenWeight
    apply lt_min
    · obtain ⟨j,_,e⟩ := Finset.exists_mem_eq_inf' (s:=(Finset.univ : Finset (Fin (m+1))))
        ⟨0,mem_univ _⟩ (fun j=>(children j).certified)
      rw [e]
      exact (children j).positive
    · exact h.1
  · exact (min_le_right _ _).trans_lt h.2

def joinActual {p b η : ℝ} {m : ℕ} (b0 : 0<b) (b1 : b<1) (η0 : 0≤η)
    (d : NodeData p m) (C : Fin (m+1)→Active p) : Active p := by
  letI : Field d.K := d.field
  letI : Fintype d.K := d.finite
  letI (j : Fin (m+1)) : Fintype (C j).Word := (C j).finite
  let τ := chosenWeight b η d C
  let lo := fun j=>(C j).zeroWord
  let hi := fun j=>(C j).oneWord
  let P := fun j=>(C j).lawFun
  have t := chosenWeight_range b0 b1 η0 d C
  have H (j : Fin (m+1)) : protectedBy (flagRate d.selection) τ (P j) (lo j) (hi j) := by
    refine transfer_protection (rate_unit d.selection).1 (rate_unit d.selection).2
      (chosenWeight_child b η d C j) ?_
    rw [d.ratio]
    exact (C j).protected_mass
  refine {
    Word := ∀ j,(C j).Word
    finite := inferInstance
    lawFun := merge d.selection d.sites τ P lo hi
    zeroWord := lo
    oneWord := hi
    distinct := fun E=>(C 0).distinct (congrFun E 0)
    goodLaw := merge_law d.selection d.sites t.1.le t.2 (fun j=>(C j).goodLaw) H
    certified := τ/(Fintype.card d.K:ℝ)
    positive := div_pos t.1 (by exact_mod_cast Fintype.card_pos)
    protected_mass := ?_ }
  exact Eq.mp (congrArg (fun r=>protectedBy r (τ/(Fintype.card d.K:ℝ))
      (merge d.selection d.sites τ P lo hi) lo hi) d.ratio)
    (merge_protected d.selection d.sites t.1.le t.2 (fun j=>(C j).goodLaw) H)

def evaluate {p b η : ℝ} (p0 : 0≤p) (p1 : p≤1) (b0 : 0<b) (b1 : b<1) (η0 : 0≤η) :
    PacketTree p→Active p
  | .leaf => bareLeaf p p0 p1
  | .node _ d cs => joinActual b0 b1 η0 d (fun j=>evaluate p0 p1 b0 b1 η0 (cs j))

theorem evaluated_all_on {p b η : ℝ} (p0 : 0≤p) (p1 : p≤1) (b0 : 0<b) (b1 : b<1) (η0 : 0≤η)
    (T : PacketTree p) :
    let q := evaluate p0 p1 b0 b1 η0 T
    q.certified*p≤q.lawFun q.oneWord := by
  intro q
  let := q.finite
  exact protected_all_on q.distinct q.protected_mass

theorem evaluated_leaf_certificate {p b η : ℝ} (p0 : 0≤p) (p1 : p≤1)
    (b0 : 0<b) (b1 : b<1) (η0 : 0≤η) :
    (evaluate p0 p1 b0 b1 η0 (.leaf : PacketTree p)).certified=1 := rfl

theorem evaluated_node_certificate {p b η : ℝ} {m : ℕ} (p0 : 0≤p) (p1 : p≤1)
    (b0 : 0<b) (b1 : b<1) (η0 : 0≤η) (d : NodeData p m) (cs : Fin (m+1)→PacketTree p) :
    (evaluate p0 p1 b0 b1 η0 (.node m d cs)).certified=
      chosenWeight b η d (fun j=>evaluate p0 p1 b0 b1 η0 (cs j))/(@Fintype.card d.K d.finite:ℝ) := by
  simp only [evaluate,joinActual]

end C186AL
