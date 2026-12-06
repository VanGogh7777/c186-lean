module
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Finset.Sort
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Fixed C186 §09 material: sharp measured spectral cost (private draft)
A single stationary interleaving of calibrated sparse layers and dense
grain laws is fixed before reading any window. Each dense grain is selected
from the original Walsh and covered zero-tile predicate. The explicit fair
IID fallback is unreachable by the historical witness; only the justified
selection is physically used. The recursion merges the same probability
laws in the same order without storing unused certification fields.
The measured count uses the exact integer window, independent fair-replace
channel and open bidiagonal singular values; both exposure endpoints stay.
-/
@[expose] public section
noncomputable section
open Classical Finset Set MeasureTheory ProbabilityTheory Filter
open scoped Classical ENNReal Topology BigOperators
set_option backward.isDefEq.respectTransparency false
set_option backward.proofsInPublic true
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 7200000
namespace D09Standalone

namespace C186AL
variable {U V : Type*} [Fintype U] [Fintype V]
def atom (u x : U) : ℝ := if x=u then 1 else 0
def mix (p : ℝ) (a b : U→ℝ) (x : U) := (1-p)*a x+p*b x
def push (f : U→V) (p : U→ℝ) (v : V) := ∑ u,p u*atom (f u) v
def ex (p f : U→ℝ) := ∑ u,p u*f u
def event (p : U→ℝ) (s : Set U) := ex p (fun u => if u∈s then 1 else 0)

omit [Fintype U] in
def uniform (U : Type*) [Fintype U] (_ : U) : ℝ := 1/(Fintype.card U:ℝ)
variable {J : Type*} [Fintype J] [DecidableEq J] {T : J→Type*} [∀ j,Fintype (T j)]
def independent (p : ∀ j,T j→ℝ) (x : ∀ j,T j) := ∏ j,p j (x j)
end C186AL

namespace C186AL
variable {F J : Type*} [Field F] [Fintype F] [Fintype J] [DecidableEq J]
def mark (M : Finset F) (x : F) : Bool := decide (x∈M)
def flagRate (M : Finset F) : ℝ := M.card/(Fintype.card F:ℝ)
def affine (M : Finset F) (arg : J→F) (z : F×F) (j : J) := mark M (z.1*arg j+z.2)
def affineLaw (M : Finset F) (arg : J→F) := push (affine M arg) (uniform (F×F))
def endpoints {U : Type*} (p : ℝ) (lo hi : U) : U→ℝ := mix p (atom lo) (atom hi)
end C186AL

namespace C186AL
variable {U : Type*} [Fintype U]
def residual (p τ : ℝ) (a : U→ℝ) (lo hi x : U) :=
  (a x-τ*endpoints p lo hi x)/(1-τ)
variable {F J : Type*} [Field F] [Fintype F] [Fintype J] [DecidableEq J]
variable {T : J→Type*} [∀ j,Fintype (T j)]
def assign (lo hi : ∀ j,T j) (flags : J→Bool) (j : J) : T j :=
  if flags j then hi j else lo j
def merge (M : Finset F) (arg : J→F) (τ : ℝ) (a : ∀ j,T j→ℝ) (lo hi : ∀ j,T j) :
    (∀ j,T j)→ℝ :=
  mix τ (independent (fun j=>residual (flagRate M) τ (a j) (lo j) (hi j)))
    (push (assign lo hi) (affineLaw M arg))
end C186AL

namespace C186AL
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
  certified : ℝ
def bareLeaf (p : ℝ) (_p0 : 0≤p) (_p1 : p≤1) : Active p where
  Word := Bool
  finite := inferInstance
  lawFun := endpoints p false true
  zeroWord := false
  oneWord := true
  certified := 1
def updateCap (b η : ℝ) (length m : ℕ) : ℝ :=
  b*(1+(length:ℝ))^(-η)/((m:ℝ)+2)
def chosenWeight {p : ℝ} {m : ℕ} (b η : ℝ) (d : NodeData p m) (children : Fin (m+1)→Active p) :=
  min ((Finset.univ : Finset (Fin (m+1))).inf' ⟨0,mem_univ _⟩ fun j=>(children j).certified)
    (updateCap b η d.length m)
def joinActual {p b η : ℝ} {m : ℕ} (_b0 : 0<b) (_b1 : b<1) (_η0 : 0≤η)
    (d : NodeData p m) (C : Fin (m+1)→Active p) : Active p := by
  letI : Field d.K := d.field
  letI : Fintype d.K := d.finite
  letI (j : Fin (m+1)) : Fintype (C j).Word := (C j).finite
  let τ := chosenWeight b η d C
  let lo := fun j=>(C j).zeroWord
  let hi := fun j=>(C j).oneWord
  let P := fun j=>(C j).lawFun
  exact {
    Word := ∀ j,(C j).Word
    finite := inferInstance
    lawFun := merge d.selection d.sites τ P lo hi
    zeroWord := lo
    oneWord := hi
    certified := τ/(Fintype.card d.K:ℝ) }
def evaluate {p b η : ℝ} (p0 : 0≤p) (p1 : p≤1) (b0 : 0<b) (b1 : b<1) (η0 : 0≤η) :
    PacketTree p→Active p
  | .leaf => bareLeaf p p0 p1
  | .node _ d cs => joinActual b0 b1 η0 d (fun j=>evaluate p0 p1 b0 b1 η0 (cs j))
end C186AL

namespace C186AL
def dyadicNode (k s m len : ℕ) (k0 : 0<k) (sk : s≤k) (enough : m+1≤2^k) :
    NodeData (1/(2:ℝ)^s) m := by
  letI : Fact (Nat.Prime 2) := ⟨by decide⟩
  let K := GaloisField 2 k
  letI : Fintype K := Fintype.ofFinite K
  have hc : Fintype.card K=2^k := by
    rw [Fintype.card_eq_nat_card]
    exact GaloisField.card 2 k k0.ne'
  let e : K ≃ Fin (2^k) := Fintype.equivFinOfCardEq hc
  have sz : 2^(k-s)≤(2:ℕ)^k := Nat.pow_le_pow_right (by decide) (Nat.sub_le ..)
  let sel := (Finset.univ : Finset (Fin (2^(k-s)))).map ((Fin.castLEEmb sz).trans e.symm.toEmbedding)
  refine ⟨K,inferInstance,inferInstance,sel,(Fin.castLEEmb enough).trans e.symm.toEmbedding,len,?_⟩
  change flagRate sel=_
  unfold flagRate
  simp only [sel,card_map,card_univ,Fintype.card_fin,hc,Nat.cast_pow,Nat.cast_ofNat]
  have eq : (2:ℝ)^(k-s)*(2:ℝ)^s=(2:ℝ)^k := by rw [←pow_add,Nat.sub_add_cancel sk]
  apply (div_eq_div_iff (by positivity) (by positivity)).mpr
  simpa using eq
end C186AL

namespace C186X
def Crossing (F : ℝ → ℝ) (z : ℝ) : Prop := 0<z ∧ F z=1 ∧ ∀ q, 0<q → q<z → F q<1
end C186X

namespace C186F
variable {ι : Type*} [Fintype ι]
noncomputable def mgf (p u : ι → ℝ) (s : ℝ) := ∑ i, p i * Real.exp (u i*s)
end C186F

namespace C186F
noncomputable def b0 (r l h : ℝ) := ((1+r)*l+(1-r)*h)/2
noncomputable def b1 (r l h : ℝ) := ((1-r)*l+(1+r)*h)/2
end C186F

namespace C186AJ
open C186F
def lowProb (γ : ℝ) (y : Bool) := if y then (1-γ)/2 else (1+γ)/2
def weight (γ : ℝ) (y x : Bool) := if x then 1-lowProb γ y else lowProb γ y
def gain (a b : ℝ) (x : Bool) := if x then -b else a
def worst (γ a b : ℝ) := mgf (weight γ false) (gain a b)
def kappa (γ a b : ℝ) : ℝ := by classical exact if h : ∃ z, C186X.Crossing (worst γ a b) z then h.choose else 0
end C186AJ

namespace C186AK
open C186AJ
open scoped symmDiff
variable {D : Type*} [Fintype D] [DecidableEq D]
def kernel (ρ : ℝ) (x y : D→Bool) := ∏ i,weight ρ (x i) (y i)
end C186AK

namespace C186AQ
open C186AL C186F
def LeafPath {p : ℝ} : PacketTree p → Type
  | .leaf => PUnit
  | .node m _ cs => Σ j : Fin (m+1),LeafPath (cs j)
def readLeaf {p b η : ℝ} (p0 : 0≤p) (p1 : p≤1) (b0 : 0<b) (b1 : b<1) (η0 : 0≤η) :
    ∀ T : PacketTree p, LeafPath T → (evaluate p0 p1 b0 b1 η0 T).Word → Bool
  | .leaf, _, z => z
  | .node _ _ cs, l, z => readLeaf p0 p1 b0 b1 η0 (cs l.1) l.2 (z l.1)
def otherCode (δ p : ℝ) : ℝ := (δ-p)/(1-p)
theorem other_code_unit {δ p : ℝ} (p1 : p<1) (low : p≤δ) (high : δ≤1) :
    0≤otherCode δ p ∧ otherCode δ p≤1 := by
  have z : 0<1-p := sub_pos.mpr p1
  exact ⟨div_nonneg (sub_nonneg.mpr low) z.le,(div_le_one z).mpr (by linarith)⟩
end C186AQ

namespace C186AR
open C186AQ
scoped instance optionMeasurable : MeasurableSpace (Option Bool) := ⊤
scoped instance optionSingleton : MeasurableSingletonClass (Option Bool) := ⟨fun _=>by trivial⟩
def sleeve (L : ℕ) (x : ℤ) : Finset ℤ := Finset.Ico (x+1-(L:ℤ)) (x+1)
def liveStarts (L : ℕ) (z : ℤ → Bool) (x : ℤ) : Finset ℤ :=
  (sleeve L x).filter (fun k=>z k=true)
def latest (L : ℕ) (z : ℤ → Bool) (x : ℤ) : Option ℤ :=
  if h : (liveStarts L z x).Nonempty then some ((liveStarts L z x).max' h) else none
def paintZ (L : ℕ) (z code : ℤ → Bool) (bits : ℤ→ℕ → Bool) (x : ℤ) : Option Bool :=
  match latest L z x with
  | none => none
  | some k => if code k then some (bits k (x-k).toNat) else none
end C186AR

namespace C186AR
open C186AQ
open scoped C186AR
def iid (ι : Type*) {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] :
    Measure (ι→X) := Measure.infinitePi (fun _=>μ)
instance iid_prob (ι : Type*) {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] : IsProbabilityMeasure (iid ι μ) := by unfold iid; infer_instance
abbrev UnitRate := Set.Icc (0:ℝ) 1
def startCoin (θ : UnitRate) : Measure Bool := bernoulliMeasure true false θ
instance startCoin_prob (θ : UnitRate) : IsProbabilityMeasure (startCoin θ) := by unfold startCoin; infer_instance
abbrev Grain (T : ℕ) := Fin T→Bool
abbrev GrainSite (T : ℕ) := Bool×Grain T
def grainPackage {T : ℕ} (θ : UnitRate) (Q : Measure (Grain T)) : Measure (GrainSite T) :=
  (startCoin θ).prod Q
instance grainPackage_prob {T : ℕ} (θ : UnitRate) (Q : Measure (Grain T)) [IsProbabilityMeasure Q] :
    IsProbabilityMeasure (grainPackage θ Q) := by unfold grainPackage; infer_instance
def valueAt {T : ℕ} (w : Grain T) (i : ℕ) : Bool :=
  if h : i<T then w ⟨i,h⟩ else false
def markDense (T : ℕ) (w : ℤ→GrainSite T) (x : ℤ) : Option Bool :=
  paintZ T (fun k=>(w k).1) (fun _=>true) (fun k i=>valueAt (w k).2 i) x
def denseLaw (T : ℕ) (θ : UnitRate) (Q : Measure (Grain T)) [IsProbabilityMeasure Q] :
    Measure (ℤ→Option Bool) := (iid ℤ (grainPackage θ Q)).map (markDense T)
def view {Y : Type*} (a : ℤ) (M : ℕ) (x : ℤ→Y) : Fin M→Y := fun i=>x (a+i.val)
end C186AR

namespace C186AR
def unitUniform : Measure ℝ := volume.restrict (Icc 0 1)
instance unitUniform_prob : IsProbabilityMeasure unitUniform := by
  constructor
  unfold unitUniform
  rw [Measure.restrict_apply_univ,Real.volume_Icc]
  norm_num
def uniformLine : Measure (ℤ→ℝ) := iid ℤ unitUniform
def marker (ρ : UnitRate) (u : ℤ→ℝ) (k : ℤ) : Bool := decide (u k≤(ρ:ℝ))
def brackets (z : ℤ→Bool) (x l r : ℤ) : Prop :=
  l≤x ∧ x<r ∧ z l=true ∧ z r=true ∧
    (∀ k,l<k→k<r→z k=false)
end C186AR

namespace C186AS
open C186AR
open scoped C186AR
abbrev Cell := ℤ×ℤ
scoped instance cellOptMeasurable : MeasurableSpace (Option Cell) := ⊤
def cellAt (z : ℤ→Bool) (x : ℤ) : Option Cell :=
  if h : ∃ b : Cell,brackets z x b.1 b.2 then some (Classical.choose h) else none
abbrev Shape (D : ℕ) := Σ n : ℕ,Fin (D+1)→Fin (n+1)→Bool
scoped instance shapeMeasurable (D : ℕ) : MeasurableSpace (Shape D) := ⊤
def shapeAt {D : ℕ} (ρ : Fin (D+1)→UnitRate) (u : ℤ→ℝ) (l : ℤ) (n : ℕ) : Shape D :=
  ⟨n,fun j k=>marker (ρ j) u (l+(k.val:ℤ))⟩
def shapeOf {D : ℕ} (ρ : Fin (D+1)→UnitRate) (u : ℤ→ℝ) (l r : ℤ) : Shape D :=
  shapeAt ρ u l (r-l).toNat
end C186AS

namespace C186AM
open C186AL
theorem adequate_exists (s m : ℕ) : ∃ k : ℕ,s≤k ∧ m+1≤2^k :=
  ⟨max s (m+1),le_max_left _ _,(le_max_right _ _).trans
    (show max s (m+1)<2^(max s (m+1)) from Nat.lt_two_pow_self).le⟩
def adequatePower (s m : ℕ) : ℕ := Nat.find (adequate_exists s m)
theorem adequate_spec (s m : ℕ) :
    s≤adequatePower s m ∧ m+1≤2^(adequatePower s m) :=
  Nat.find_spec (adequate_exists s m)
end C186AM

namespace C186AN
open C186AL C186AM
def rootNode (s m len : ℕ) (s0:0<s) : NodeData (1/(2:ℝ)^s) m :=
  dyadicNode (adequatePower s m) s m len (s0.trans_le (adequate_spec _ _).1)
    (adequate_spec _ _).1 (adequate_spec _ _).2
end C186AN

namespace C186AS
open C186AL C186AN C186AQ C186AR
def boundedMarks (z : ℕ → Bool) (l r : ℕ) : Finset ℕ :=
  (Finset.Ico l r).filter (fun k=>z k=true)
theorem mem_boundedMarks {z : ℕ → Bool} {l r k : ℕ} :
    k∈boundedMarks z l r ↔ l ≤ k ∧ k < r ∧ z k=true := by
  change k ∈ (Finset.Ico l r).filter (fun i => z i = true) ↔ _
  exact Finset.mem_filter.trans (and_congr Finset.mem_Ico Iff.rfl |>.trans and_assoc)
def following (z : ℕ → Bool) (l r : ℕ) : Finset ℕ :=
  (Finset.Ioc l r).filter (fun k=>z k=true)
theorem mem_following {z : ℕ → Bool} {l r k : ℕ} :
    k∈following z l r ↔ l < k ∧ k ≤ r ∧ z k=true := by
  change k ∈ (Finset.Ioc l r).filter (fun i => z i = true) ↔ _
  exact Finset.mem_filter.trans (and_congr Finset.mem_Ioc Iff.rfl |>.trans and_assoc)
def nextCut (z : ℕ → Bool) {l r : ℕ} (lt : l < r) (hr : z r=true) : ℕ :=
  (following z l r).min' ⟨r,mem_following.mpr ⟨lt,le_rfl,hr⟩⟩
theorem nextCut_spec {z : ℕ → Bool} {l r : ℕ} (lt : l < r) (hr : z r=true) :
    let y:=nextCut z lt hr
    l < y ∧ y ≤ r ∧ z y=true ∧ (∀ q,l < q → q < y → z q=false) := by
  have e := mem_following.mp (Finset.min'_mem (following z l r) ⟨r,mem_following.mpr ⟨lt,le_rfl,hr⟩⟩)
  refine ⟨e.1,e.2.1,e.2.2,?_⟩
  intro q lq qy
  by_cases zq : z q = true
  · have le : nextCut z lt hr ≤ q :=
      Finset.min'_le _ _ (mem_following.mpr ⟨lq,qy.le.trans e.2.1,zq⟩)
    exact False.elim ((not_le_of_gt qy) le)
  · exact Bool.eq_false_of_not_eq_true zq
def lastCut (z : ℕ → Bool) {l r i : ℕ} (hl : z l=true) (li : l ≤ i) (ir : i < r) :
    ↥(boundedMarks z l r) := by
  let A := (boundedMarks z l r).filter (fun k=>k ≤ i)
  have ne : A.Nonempty :=
    ⟨l,mem_filter.mpr ⟨mem_boundedMarks.mpr ⟨le_rfl,li.trans_lt ir,hl⟩,li⟩⟩
  exact ⟨A.max' ne,(mem_filter.mp (max'_mem A ne)).1⟩
theorem lastCut_le_pos {z : ℕ → Bool} {l r i : ℕ} (hl : z l=true) (li : l ≤ i) (ir : i < r) :
    (lastCut z hl li ir).val ≤ i := by
  let A := (boundedMarks z l r).filter (fun k=>k ≤ i)
  have ne : A.Nonempty :=
    ⟨l,mem_filter.mpr ⟨mem_boundedMarks.mpr ⟨le_rfl,li.trans_lt ir,hl⟩,li⟩⟩
  change A.max' ne ≤ i
  exact (mem_filter.mp (max'_mem A ne)).2
theorem pos_lt_next_of_last {z : ℕ → Bool} {l r i : ℕ}
    (hl : z l=true) (hr : z r=true) (li : l ≤ i) (ir : i < r) :
    let x:=lastCut z hl li ir
    i < nextCut z (mem_boundedMarks.mp x.property).2.1 hr := by
  intro x
  let q := nextCut z (mem_boundedMarks.mp x.property).2.1 hr
  have hq:=nextCut_spec (mem_boundedMarks.mp x.property).2.1 hr
  by_contra! h
  have qb : q∈(boundedMarks z l r).filter (fun k=>k ≤ i) :=
    mem_filter.mpr ⟨mem_boundedMarks.mpr ⟨(mem_boundedMarks.mp x.property).1.trans hq.1.le,
       h.trans_lt ir,hq.2.2.1⟩,h⟩
  have B : q ≤ x.val := Finset.le_max' _ _ qb
  exact (not_lt_of_ge B) hq.1
def Walls (z : ℕ → Bool) (l r : ℕ) : Prop :=
  l < r ∧ z l=true ∧ z r=true ∧ ∀ j,l < j → j < r → z j=false
def table (c : Shape D) (k x : ℕ) : Bool :=
  if hk : k < D+1 then if hx : x < c.1+1 then c.2 ⟨k,hk⟩ ⟨x,hx⟩ else false else false
def Descending (ρ : Fin (D+1) → UnitRate) : Prop :=
  ∀ i j,i ≤ j → (ρ j:ℝ) ≤ (ρ i:ℝ)
structure Parsed (p : ℝ) (marks : ℕ → ℕ → Bool) (l r : ℕ) where
  tree : PacketTree p
  left : LeafPath tree → ℕ
  right : LeafPath tree → ℕ
  walls : ∀ q,Walls (marks 0) (left q) (right q)
  contained : ∀ q,l ≤ left q ∧ right q ≤ r
  route : ∀ i : ℕ,l ≤ i → i < r → LeafPath tree
  route_in : ∀ i (a : l ≤ i) (b : i < r),left (route i a b) ≤ i ∧ i < right (route i a b)
def parseCore (s : ℕ) (s0 : 0 < s) (marks : ℕ → ℕ → Bool)
    (nested : ∀ k x, marks (k+1) x=true → marks k x=true) :
    ∀ k l r,Walls (marks k) l r → Parsed (1/(2:ℝ)^s) marks l r :=
  Nat.rec (motive := fun k=>∀ l r,Walls (marks k) l r → Parsed (1/(2:ℝ)^s) marks l r)
    (fun l r H=>{
      tree := .leaf
      left := fun _=>l
      right := fun _=>r
      walls := fun _=>H
      contained := fun _=>⟨le_rfl,le_rfl⟩
      route := fun _ _ _=>PUnit.unit
      route_in := fun _ a b=>⟨a,b⟩ })
    (fun k step l r H=>by
      let Z := marks k
      obtain ⟨lr,lup,rup,_⟩:=H
      have lo : Z l=true := nested k l lup
      have hi : Z r=true := nested k r rup
      let A := boundedMarks Z l r
      have ne : A.Nonempty := ⟨l,mem_boundedMarks.mpr ⟨le_rfl,lr,lo⟩⟩
      let m := A.card-1
      have cc : A.card=m+1 := (Nat.sub_add_cancel (card_pos.mpr ne)).symm
      let e := A.orderIsoOfFin cc
      let a (j : Fin (m+1)) : ℕ := (e j).val
      have ha (j : Fin (m+1)) : l ≤ a j ∧ a j < r ∧ Z (a j)=true :=
        mem_boundedMarks.mp (e j).property
      let b (j : Fin (m+1)) : ℕ := nextCut Z (ha j).2.1 hi
      have hb (j : Fin (m+1)) :
          a j < b j ∧ b j ≤ r ∧ Z (b j)=true ∧ (∀ t,a j < t → t < b j → Z t=false) :=
        nextCut_spec (ha j).2.1 hi
      let C (j : Fin (m+1)) := step (a j) (b j)
        ⟨(hb j).1,(ha j).2.2,(hb j).2.2.1,(hb j).2.2.2⟩
      let child (i : ℕ) (li : l ≤ i) (ir : i < r) := e.symm (lastCut Z lo li ir)
      have same (i : ℕ) (li : l ≤ i) (ir : i < r) :
          a (child i li ir)=(lastCut Z lo li ir).val :=
        congrArg Subtype.val (e.apply_symm_apply _)
      have lef (i : ℕ) (li : l ≤ i) (ir : i < r) : a (child i li ir) ≤ i := by
        rw [same]
        exact lastCut_le_pos lo li ir
      have rig (i : ℕ) (li : l ≤ i) (ir : i < r) : i < b (child i li ir) := by
        have p := pos_lt_next_of_last lo hi li ir
        have E : ∀ (x y : ℕ) (hh : x=y) (xr : x < r) (yr : y < r),
            nextCut Z xr hi=nextCut Z yr hi := by
          intro x y hh xr yr
          subst y
          rfl
        have v := E _ _ (same i li ir) (ha (child i li ir)).2.1
          (mem_boundedMarks.mp (lastCut Z lo li ir).property).2.1
        change i < nextCut Z (ha (child i li ir)).2.1 hi
        rw [v]
        exact p
      exact {
        tree := .node m (rootNode s m (r-l) s0) (fun j=>(C j).tree)
        left := fun q=>(C q.1).left q.2
        right := fun q=>(C q.1).right q.2
        walls := fun q=>(C q.1).walls q.2
        contained := fun q=>⟨(ha q.1).1.trans ((C q.1).contained q.2).1,
          ((C q.1).contained q.2).2.trans (hb q.1).2.1⟩
        route := fun i li ir=>⟨child i li ir,(C (child i li ir)).route i (lef i li ir) (rig i li ir)⟩
        route_in := fun i li ir=>(C (child i li ir)).route_in i (lef i li ir) (rig i li ir) })
def admissible (c : Shape D) : Prop :=
  (∀ k x,table c (k+1) x=true → table c k x=true) ∧ Walls (table c D) 0 c.1
def parsedShape (s : ℕ) (s0 : 0 < s) (c : Shape D) (ok : admissible c) :
    Parsed (1/(2:ℝ)^s) (table c) 0 c.1 :=
  parseCore s s0 (table c) ok.1 D 0 c.1 ok.2
def shapeTree (s : ℕ) (s0 : 0 < s) (c : Shape D) : PacketTree (1/(2:ℝ)^s) :=
  if ok : admissible c then (parsedShape s s0 c ok).tree else .leaf
def shapeRoute (s : ℕ) (s0 : 0 < s) (c : Shape D) (i : ℕ) (hi : i < c.1) :
    LeafPath (shapeTree s s0 c) := by
  unfold shapeTree
  split
  · rename_i ok
    exact (parsedShape s s0 c ok).route i (Nat.zero_le _) hi
  · exact PUnit.unit
end C186AS

namespace C186AR
open scoped C186AR
abbrev StackWorld := (ℤ→Bool)×(ℕ→ℤ→Option Bool)
def fairCoin : Measure Bool := startCoin ⟨1/2,by norm_num,by norm_num⟩
instance fairCoin_prob : IsProbabilityMeasure fairCoin := by unfold fairCoin; infer_instance
def stagePaint : ℕ→StackWorld→ℤ→Bool
  | 0,w,x => w.1 x
  | n+1,w,x => (w.2 n x).getD (stagePaint n w x)
def settled (w : StackWorld) (x : ℤ) : Bool :=
  decide (∃ n : ℕ,∀ m : ℕ,n≤m→stagePaint m w x=true)
def stationaryStack (L : ℕ → Measure (ℤ → Option Bool)) : Measure (ℤ → Bool) :=
  ((iid ℤ fairCoin).prod (Measure.infinitePi L)).map settled
end C186AR

namespace C186AR
def squareBudget (j : ℕ) : ℝ := 1/((j:ℝ)+1)^2
def denseWidth (j : ℕ) : ℕ := 4*2^j
def denseIntensity (bstar ξ : ℝ) (j : ℕ) : ℝ :=
  bstar*squareBudget j*((denseWidth j:ℕ):ℝ)^(-1-ξ)
theorem denseWidth_ge (j : ℕ) : j+1≤denseWidth j := by
  have h : ∀ i : ℕ,i+1≤2^i := by
    intro i
    induction i with
    | zero => decide
    | succ i ih =>
      rw [pow_succ, Nat.mul_two]
      exact (Nat.succ_le_succ ih).trans (Nat.add_le_add_left (Nat.one_le_pow i 2 (by decide)) _)
  exact (h j).trans (Nat.le_mul_of_pos_left _ (by decide))
theorem dense_scaled_risk (bstar ξ C : ℝ) (hb : 0≤bstar) (hξ : 0≤ξ) {j M : ℕ}
    (hm : (M:ℝ)≤C*((j:ℝ)+1)) :
    (((denseWidth j+M:ℕ):ℝ))*denseIntensity bstar ξ j ≤
      (1+C)*bstar*squareBudget j := by
  let T : ℝ := (denseWidth j:ℕ)
  have hT : (j:ℝ)+1≤T := by
    have H : (↑(j+1):ℝ)≤↑(denseWidth j) := by exact_mod_cast denseWidth_ge j
    simpa [T] using H
  have h1 : 1≤T := by
    have hj : 0≤(j:ℝ) := by positivity
    linarith
  have hC : 0≤C := by
    by_contra! h
    have d : C*((j:ℝ)+1)<0 := mul_neg_of_neg_of_pos h (by positivity)
    exact (not_lt_of_ge (Nat.cast_nonneg M)) (lt_of_le_of_lt hm d)
  have hM : (M:ℝ)≤C*T := hm.trans (mul_le_mul_of_nonneg_left hT hC)
  have hr : T^(-1-ξ)≤T^(-1:ℝ) := Real.rpow_le_rpow_of_exponent_le h1 (by linarith)
  have hr0 : 0≤T^(-1-ξ) := Real.rpow_nonneg (by linarith) _
  have hf : 0≤bstar*squareBudget j := mul_nonneg hb (by unfold squareBudget;positivity)
  have hT0 : 0<T := by linarith
  rw [Nat.cast_add]
  change (T+(M:ℝ))*(bstar*squareBudget j*T^(-1-ξ))≤_
  calc
    _ ≤ ((1+C)*T)*(bstar*squareBudget j*T^(-1-ξ)) :=
      mul_le_mul_of_nonneg_right (by nlinarith only [hM]) (mul_nonneg hf hr0)
    _ ≤ ((1+C)*T)*(bstar*squareBudget j*T^(-1:ℝ)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr hf) (by positivity)
    _ = _ := by rw [Real.rpow_neg_one];field_simp
def denseTheta {bstar ξ : ℝ} (hb : bstar ∈ Icc (0:ℝ) 1) (hξ : 0≤ξ) (j : ℕ) : UnitRate :=
  ⟨denseIntensity bstar ξ j,by
    have hT : 0≤((denseWidth j:ℕ):ℝ) := Nat.cast_nonneg _
    exact mul_nonneg (mul_nonneg hb.1 (by unfold squareBudget;positivity)) (Real.rpow_nonneg hT _),by
    have h:=dense_scaled_risk bstar ξ 0 hb.1 hξ (j:=j) (M:=0) (by simp)
    have hT : (1:ℝ)≤denseWidth j := by have :=denseWidth_ge j; exact_mod_cast (by omega : 1≤denseWidth j)
    have hh : squareBudget j≤1 := by
      unfold squareBudget
      apply (div_le_iff₀ (by positivity)).2
      nlinarith only [Nat.cast_nonneg (α:=ℝ) j,sq_nonneg (j:ℝ)]
    push_cast at h
    simp only [add_zero,zero_add,one_mul] at h
    have hi : 0≤denseIntensity bstar ξ j :=
      mul_nonneg (mul_nonneg hb.1 (by unfold squareBudget;positivity)) (Real.rpow_nonneg (by positivity) _)
    exact (le_mul_of_one_le_left hi hT).trans (h.trans ((mul_le_of_le_one_right hb.1 hh).trans hb.2))⟩
def denseSchedule {bstar ξ : ℝ} (hb : bstar ∈ Icc (0:ℝ) 1) (hξ : 0≤ξ)
    (Q : (j : ℕ)→Measure (Grain (denseWidth j))) [∀ j, IsProbabilityMeasure (Q j)] :
    ℕ → Measure (ℤ → Option Bool) := fun j => denseLaw (denseWidth j) (denseTheta hb hξ j) (Q j)
end C186AR

namespace C186AS
open C186AL C186AQ C186AR C186F
open scoped C186AR C186AS
def flagP (s : ℕ) : ℝ := 1/(2:ℝ)^s
theorem flagP_nonneg (s : ℕ) : 0 ≤ flagP s := by unfold flagP; positivity
theorem flagP_lt_one {s : ℕ} (s0 : 0 < s) : flagP s < 1 := by
  unfold flagP
  have h : (1:ℝ) < (2:ℝ)^s := one_lt_pow₀ (by norm_num) s0.ne'
  exact (div_lt_one (by positivity)).2 h
structure Config (D : ℕ) where
  s : ℕ
  s0 : 0 < s
  width : ℕ
  positiveWidth : 0 < width
  delta : UnitRate
  pBelow : flagP s ≤ (delta:ℝ)
  b : ℝ
  b0 : 0 < b
  b1 : b < 1
  eta : ℝ
  eta0 : 0 ≤ eta
  rates : Fin (D+1) → UnitRate
  descending : Descending rates
  topPositive : 0 < (rates (Fin.last D):ℝ)
  bottom : (rates 0:ℝ)=1/(width:ℝ)
def extraRate (C : Config D) : UnitRate :=
  ⟨otherCode C.delta (flagP C.s),other_code_unit (flagP_lt_one C.s0) C.pBelow C.delta.property.2⟩
def shapeActive (C : Config D) (c : Shape D) : Active (flagP C.s) :=
  evaluate (flagP_nonneg _) (flagP_lt_one C.s0).le C.b0 C.b1 C.eta0 (shapeTree C.s C.s0 c)
abbrev RootRegister (C : Config D) (c : Shape D) := (shapeActive C c).Word
instance rootRegisterFintype (C : Config D) (c : Shape D) : Fintype (RootRegister C c) :=
  (shapeActive C c).finite
scoped instance rootRegisterMeasurable (C : Config D) (c : Shape D) :
    MeasurableSpace (RootRegister C c) := ⊤
scoped instance rootRegisterSingleton (C : Config D) (c : Shape D) :
    MeasurableSingletonClass (RootRegister C c) := ⟨fun _=>by trivial⟩
def rootRegisterLaw (C : Config D) (c : Shape D) : Measure (RootRegister C c) :=
  Measure.sum (fun x => ENNReal.ofReal ((shapeActive C c).lawFun x) • Measure.dirac x)
abbrev RootTape (C : Config D) := ∀ c : Shape D,RootRegister C c
def rootTapeLaw (C : Config D) : Measure (RootTape C) :=
  Measure.infinitePi (rootRegisterLaw C)
def tapedRoots (C : Config D) : Measure (ℤ → RootTape C) :=
  Measure.infinitePi fun _ : ℤ => rootTapeLaw C
def readRegister (C : Config D) (c : Shape D) (off : ℕ) (t : RootRegister C c) : Bool :=
  if h : off < c.1 then
    readLeaf (flagP_nonneg _) (flagP_lt_one C.s0).le C.b0 C.b1 C.eta0
      (shapeTree C.s C.s0 c) (shapeRoute C.s C.s0 c off h) t
  else false
end C186AS

namespace C186AS
open C186AL C186AQ C186AR
open scoped C186AR C186AS
abbrev Geometry := ℤ → ℝ
abbrev RootField (C : Config D) := ℤ → RootTape C
abbrev LeafSample (S : ℕ) := Bool×(Grain S×Grain S)
abbrev LeafField (C : Config D) := ℤ → LeafSample C.width
abbrev Innovations (C : Config D) := RootField C×LeafField C
abbrev SparseWorld (C : Config D) := Geometry×Innovations C
def leafSampleLaw (C : Config D) (Q₁ Q₀ : Measure (Grain C.width)) : Measure (LeafSample C.width) :=
  (startCoin (extraRate C)).prod (Q₁.prod Q₀)
instance leafSampleLaw_prob (C : Config D) (Q₁ Q₀ : Measure (Grain C.width))
    [IsProbabilityMeasure Q₁] [IsProbabilityMeasure Q₀] :
    IsProbabilityMeasure (leafSampleLaw C Q₁ Q₀) := by unfold leafSampleLaw;infer_instance
def leafFieldLaw (C : Config D) (Q₁ Q₀ : Measure (Grain C.width))
    [IsProbabilityMeasure Q₁] [IsProbabilityMeasure Q₀] : Measure (LeafField C) :=
  iid ℤ (leafSampleLaw C Q₁ Q₀)
def innovationLaw (C : Config D) (Q₁ Q₀ : Measure (Grain C.width))
    [IsProbabilityMeasure Q₁] [IsProbabilityMeasure Q₀] : Measure (Innovations C) :=
  (tapedRoots C).prod (leafFieldLaw C Q₁ Q₀)
def sparseWorldLaw (C : Config D) (Q₁ Q₀ : Measure (Grain C.width))
    [IsProbabilityMeasure Q₁] [IsProbabilityMeasure Q₀] : Measure (SparseWorld C) :=
  uniformLine.prod (innovationLaw C Q₁ Q₀)
def rootAt (C : Config D) (u : Geometry) (x : ℤ) : Option Cell :=
  cellAt (marker (C.rates (Fin.last D)) u) x
def bottomMark (C : Config D) (u : Geometry) : ℤ → Bool := marker (C.rates 0) u
def offset (x l : ℤ) : ℕ := (x-l).toNat
def readTapeAt (C : Config D) (t : RootField C) (l : ℤ) (c : Shape D) (off : ℕ) : Bool :=
  readRegister C c off (t l c)
def anchoredFlag (C : Config D) (u : Geometry) (t : RootField C) (x : ℤ) : Bool :=
  match rootAt C u x with
  | none => false
  | some (l,r) => readTapeAt C t l (shapeOf C.rates u l r) (offset x l)
def codeAt (C : Config D) (w : SparseWorld C) (x : ℤ) : Bool :=
  anchoredFlag C w.1 w.2.1 x || (w.2.2 x).1
def payloadAt (C : Config D) (w : SparseWorld C) (x : ℤ) (i : ℕ) : Bool :=
  valueAt (if anchoredFlag C w.1 w.2.1 x then (w.2.2 x).2.1 else (w.2.2 x).2.2) i
def renderSparse (C : Config D) (w : SparseWorld C) (x : ℤ) : Option Bool :=
  paintZ C.width (bottomMark C w.1) (codeAt C w) (payloadAt C w) x
def sparseLaw (C : Config D) (Q₁ Q₀ : Measure (Grain C.width))
    [IsProbabilityMeasure Q₁] [IsProbabilityMeasure Q₀] : Measure (ℤ → Option Bool) :=
  (sparseWorldLaw C Q₁ Q₀).map (renderSparse C)
end C186AS

namespace C186AS
open C186AL C186AR MeasureTheory.Measure
open scoped C186AR C186AS
scoped instance codePrimeTwo : Fact (Nat.Prime 2) := ⟨by decide⟩
abbrev BinaryField (q : ℕ) := GaloisField 2 q
instance codecFieldFintype (q : ℕ) : Fintype (BinaryField q) := Fintype.ofFinite _
scoped instance codecFieldMeasurable (q : ℕ) : MeasurableSpace (BinaryField q) := ⊤
scoped instance codecFieldSingleton (q : ℕ) : MeasurableSingletonClass (BinaryField q) := ⟨fun _=>by trivial⟩
def actualFields (q : ℕ) (h : 0 < q) (S : ℕ) (e : S=2^q) : Fin S≃BinaryField q :=
  (Fintype.equivFinOfCardEq (show Fintype.card (BinaryField q)=S by
    rw [Fintype.card_eq_nat_card,e,GaloisField.card 2 q h.ne'])).symm
abbrev BinaryRead (q : ℕ) := BinaryField q →ₗ[ZMod 2] ZMod 2
abbrev HighWord (q : ℕ) := Fin 3→BinaryField q
def actualOddWord {q S : ℕ} (site : Fin S≃BinaryField q) (bit : BinaryRead q)
    (A : Bool) (c₁ : BinaryField q) (high : HighWord q) : Grain S :=
  fun j=>xor A (decide (bit (c₁*(site j)+high 0*(site j)^3+
    high 1*(site j)^5+high 2*(site j)^7)=1))
theorem uniformSet_probability {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    {A : Finset X} (h : A.Nonempty) : IsProbabilityMeasure (uniformOfFinset A) := by
  constructor
  rw [Measure.uniformOfFinset_apply]
  have full (d : DecidablePred fun x : X => x ∈ (Set.univ : Set X)) :
      @Finset.filter X (fun x => x ∈ (Set.univ : Set X)) d A = A :=
    Finset.filter_true_of_mem (fun x _ => Set.mem_univ x)
  rw [full]
  exact ENNReal.div_self (by exact_mod_cast (Finset.card_pos.mpr h).ne') (ENNReal.natCast_ne_top _)
def uniformField (q : ℕ) : Measure (BinaryField q) := uniformOfFinset univ
instance uniformField_prob (q : ℕ) : IsProbabilityMeasure (uniformField q) :=
  uniformSet_probability ⟨0,mem_univ _⟩
def eligibleHigh (q : ℕ) : Finset (HighWord q) := univ.erase 0
theorem eligibleHigh_nonempty (q : ℕ) : (eligibleHigh q).Nonempty := by
  refine ⟨fun _=>1,Finset.mem_erase.mpr ⟨?_,mem_univ _⟩⟩
  intro H
  exact one_ne_zero (congrFun H (0:Fin 3))
def uniformNonzeroHigh (q : ℕ) : Measure (HighWord q) := uniformOfFinset (eligibleHigh q)
instance uniformNonzeroHigh_prob (q : ℕ) : IsProbabilityMeasure (uniformNonzeroHigh q) :=
  uniformSet_probability (eligibleHigh_nonempty q)
def nativeBinaryRead (q : ℕ) (h : 0 < q) : BinaryRead q :=
  (Module.finBasisOfFinrankEq (R:=ZMod 2) (M:=BinaryField q)
    (GaloisField.finrank 2 h.ne')).coord ⟨0,h⟩
def flaggedWordLaw {q S : ℕ} (site : Fin S≃BinaryField q) (bit : BinaryRead q) : Measure (Grain S) :=
  (fairCoin.prod (uniformField q)).map (fun w=>actualOddWord site bit w.1 w.2 0)
instance flaggedWordLaw_prob {q S : ℕ} (site : Fin S≃BinaryField q) (bit : BinaryRead q) :
    IsProbabilityMeasure (flaggedWordLaw site bit) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_of_finite _).aemeasurable).2 inferInstance
def unflaggedCodeLaw {q S : ℕ} (site : Fin S≃BinaryField q) (bit : BinaryRead q) : Measure (Grain S) :=
  (fairCoin.prod ((uniformField q).prod (uniformNonzeroHigh q))).map
    (fun w=>actualOddWord site bit w.1 w.2.1 w.2.2)
instance unflaggedCodeLaw_prob {q S : ℕ} (site : Fin S≃BinaryField q) (bit : BinaryRead q) :
    IsProbabilityMeasure (unflaggedCodeLaw site bit) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_of_finite _).aemeasurable).2 inferInstance
def markerLength (H S D : ℕ) (i : Fin (D+1)) : ℝ :=
  (S:ℝ)*((H:ℝ)/(S:ℝ))^((i.val:ℝ)/(D:ℝ))
theorem markerLength_ge {H S D : ℕ} (hs : 0 < S) (hHS : S ≤ H) (i : Fin (D+1)) :
    (S:ℝ) ≤ markerLength H S D i := by
  have base : (1:ℝ) ≤ (H:ℝ)/(S:ℝ) := (le_div_iff₀ (by exact_mod_cast hs)).2 (by rw [one_mul]; exact_mod_cast hHS)
  unfold markerLength
  exact le_mul_of_one_le_right (Nat.cast_nonneg _) (Real.one_le_rpow base (by positivity))
def actualThreshold {H S : ℕ} (hs : 0 < S) (hHS : S ≤ H) (D : ℕ) (i : Fin (D+1)) : UnitRate :=
  ⟨1/markerLength H S D i,by
    have p : (0:ℝ) < S := by exact_mod_cast hs
    exact div_nonneg zero_le_one (p.le.trans (markerLength_ge hs hHS i)),by
    have s1 : (1:ℝ) ≤ S := by exact_mod_cast hs
    have h := s1.trans (markerLength_ge hs hHS i)
    exact (div_le_one (zero_lt_one.trans_le h)).2 h⟩
theorem actualThreshold_descending {H S D : ℕ} (hs : 0 < S) (hHS : S ≤ H) :
    Descending (actualThreshold hs hHS D) := by
  intro i j ij
  apply one_div_le_one_div_of_le
  · exact (show (0:ℝ) < S by exact_mod_cast hs).trans_le (markerLength_ge hs hHS i)
  · unfold markerLength
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    have base : (1:ℝ) ≤ (H:ℝ)/(S:ℝ) := (le_div_iff₀ (by exact_mod_cast hs)).2 (by rw [one_mul]; exact_mod_cast hHS)
    exact Real.rpow_le_rpow_of_exponent_le base
      (div_le_div_of_nonneg_right (by exact_mod_cast ij) (Nat.cast_nonneg _))
theorem actualThreshold_pos {H S D : ℕ} (hs : 0 < S) (hHS : S ≤ H) (i : Fin (D+1)) :
    0 < (actualThreshold hs hHS D i:ℝ) :=
  one_div_pos.mpr ((show (0:ℝ) < S by exact_mod_cast hs).trans_le (markerLength_ge hs hHS i))
theorem actualThreshold_bottom {H S D : ℕ} (hs : 0 < S) (hHS : S ≤ H) :
    (actualThreshold hs hHS D 0:ℝ)=1/(S:ℝ) := by
  change 1/markerLength H S D 0=_
  simp [markerLength]
def originalConfig (H S D s : ℕ) (hs : 0 < S) (hHS : S ≤ H)
    (s0 : 0 < s) (δ : UnitRate) (hp : flagP s=(δ:ℝ)/(S:ℝ)^3)
    (b η : ℝ) (b0 : 0 < b) (b1 : b < 1) (η0 : 0 ≤ η) : Config D where
  s:=s
  s0:=s0
  width:=S
  positiveWidth:=hs
  delta:=δ
  pBelow:=by
    rw [hp]
    have h : (1:ℝ) ≤ S := by exact_mod_cast hs
    exact div_le_self δ.property.1 (one_le_pow₀ h)
  b:=b
  b0:=b0
  b1:=b1
  eta:=η
  eta0:=η0
  rates:=actualThreshold hs hHS D
  descending:=actualThreshold_descending hs hHS
  topPositive:=actualThreshold_pos hs hHS _
  bottom:=actualThreshold_bottom hs hHS
def originalEightMarked (C : Config D) (q : ℕ) (hq : 0 < q) (hS : C.width=2^q)
    (bit : BinaryRead q) : Measure (ℤ → Option Bool) :=
  let e := actualFields q hq C.width hS
  sparseLaw C (flaggedWordLaw e bit) (unflaggedCodeLaw e bit)
def originalSparseFamily (C : (j R : ℕ)→Config R) (q : ℕ→ℕ)
    (hq : ∀ j,0 < q j) (hS : ∀ j R,(C j R).width=2^(q j))
    (bit : (j : ℕ)→BinaryRead (q j)) : ℕ → ℕ → Measure (ℤ → Option Bool) :=
  fun j R => originalEightMarked (C j R) (q j) (hq j) (hS j R) (bit j)
end C186AS

namespace C186AT
open C186AR C186AS MeasureTheory.Measure
open scoped C186AR C186AS
def sign (b : Bool) : ℝ := if b then -1 else 1
def ws {I : Type*} (s : Finset I) (x : I→Bool) : ℝ := ∏ i∈s,sign (x i)
end C186AT

namespace U8V
open Module
open scoped InnerProductSpace
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
def svCount (T : E→ₗ[ℝ]F) (t : ℝ) :=
  Fintype.card {i : Fin (finrank ℝ E) // T.singularValues i ≤ t}
end U8V

namespace C186B
open U8V
abbrev BoxE (N : ℕ) := EuclideanSpace ℝ (Fin N)
def boxRaw (h : ℕ→ℝ) (N : ℕ) : (Fin N→ℝ)→ₗ[ℝ](Fin N→ℝ) where
  toFun x i := h i*x i + if 0 < i.val then x ⟨i.val-1,by omega⟩ else 0
  map_add' x y := by
    funext i
    change h i*(x i+y i)+(if 0 < i.val then x _+y _ else 0)=_
    simp only [Pi.add_apply]; split_ifs <;> ring
  map_smul' k x := by
    funext i; simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply]; split_ifs <;> ring
def boxD (h : ℕ→ℝ) (N : ℕ) : BoxE N→ₗ[ℝ]BoxE N :=
  (WithLp.linearEquiv 2 ℝ _).symm.toLinearMap.comp
    ((boxRaw h N).comp (WithLp.linearEquiv 2 ℝ _).toLinearMap)
def hop (xs : List ℝ) (i : ℕ) : ℝ := Real.exp (-xs[i]?.getD 0)
end C186B

namespace C186AT
open C186AR C186AS
open scoped C186AR C186AS
abbrev BinaryLine := ℤ → Bool
abbrev MarkedLine := ℤ → Option Bool
end C186AT

namespace C186AT
open C186AQ C186AR C186AS
open scoped C186AR C186AS
def moment {S : ℕ} (μ : Measure (Grain S)) (s : Finset (Fin S)) : ℝ := ∫ w,ws s w ∂μ
end C186AT

namespace C186AT
open C186AR C186AS
open scoped C186AR C186AS
def FiniteWalsh8 {T : ℕ} (Q : Measure (Grain T)) : Prop :=
  ∀ s : Finset (Fin T),s.Nonempty → s.card ≤ 8 → moment Q s=0
end C186AT

namespace C186AU
open C186AR C186AS C186AT
open scoped C186AR C186AS
def zeroTiles {N : ℕ} (a : ℤ) (S n : ℕ) : Set MarkedLine :=
  {x | ∃ v : Finset ℤ,n≤v.card ∧ (∀ y∈v,a≤y ∧ y+(S:ℤ)≤a+(N:ℤ)) ∧
    (∀ y∈v,∀ z∈v,y<z → y+(S:ℤ)≤z) ∧
    ∀ y∈v,∀ i : Fin S,x (y+i.val)=some false}
end C186AU

namespace C186AT
open C186AR C186AS
open scoped C186AR C186AS
def mergeMarkAt (a b : Option Bool) : Option Bool := b.or a
def mergeMark (w : MarkedLine×MarkedLine) : MarkedLine :=
  fun x=>mergeMarkAt (w.1 x) (w.2 x)
def scaleBlock (d : Measure MarkedLine) (s : ℕ → Measure MarkedLine) : ℕ → Measure MarkedLine
  | 0 => d
  | n+1 => ((scaleBlock d s n).prod (s (n+1))).map mergeMark
def mixedSchedule (depth : ℕ → ℕ) (D : ℕ → Measure MarkedLine)
    (S : ℕ → ℕ → Measure MarkedLine) : ℕ → Measure MarkedLine :=
  fun j => scaleBlock (D j) (S j) (depth j)
def originalDepth (j : ℕ) : ℕ := max 1 ⌊Real.log ((j:ℝ)+1)⌋₊
end C186AT

namespace C186AZ
open C186AR C186AS
def horizonScale (j : ℕ) : ℕ := 2^j
def partialWidth (j : ℕ) : ℕ :=
  2^⌈Real.logb 2 ((j:ℝ)*Real.log ((j:ℝ)+1))⌉₊
def packetBudget (b₀ : ℝ) (R j : ℕ) : ℝ :=
  b₀/(((j:ℝ)+1)^2*((R:ℝ)+1)^4)
theorem partial_width_pos (j : ℕ) : 0<partialWidth j := by
  unfold partialWidth
  positivity
theorem packet_budget_pos {b₀ : ℝ} (b0 : 0<b₀) (R j : ℕ) :
    0<packetBudget b₀ R j := by unfold packetBudget;positivity
theorem packet_budget_lt_one {b₀ : ℝ} (b0 : 0<b₀) (b1 : b₀<1) (R j : ℕ) :
    packetBudget b₀ R j<1 := by
  have f : (1:ℝ)≤((j:ℝ)+1)^2 := one_le_pow₀ (by linarith [Nat.cast_nonneg (α:=ℝ) j])
  have g : (1:ℝ)≤((R:ℝ)+1)^4 := one_le_pow₀ (by linarith [Nat.cast_nonneg (α:=ℝ) R])
  unfold packetBudget
  exact (div_le_self b0.le (by simpa only [one_mul] using mul_le_mul f g zero_le_one (zero_le_one.trans f))).trans_lt b1
theorem native_erasure_exists {b₀ η : ℝ} (b0 : 0<b₀) (b1 : b₀<1) (η0 : 0≤η) (R j : ℕ) :
    ∃ (s : ℕ) (_s0 : 0<s) (δ : UnitRate),
      flagP s=(δ:ℝ)/(partialWidth j:ℝ)^3 ∧
      packetBudget b₀ R j*(1+(partialWidth j:ℝ))^(-η)/2≤(δ:ℝ) ∧
      (δ:ℝ)≤packetBudget b₀ R j*(1+(partialWidth j:ℝ))^(-η) := by
  let v := packetBudget b₀ R j*(1+(partialWidth j:ℝ))^(-η)
  have v0 : 0<v := mul_pos (packet_budget_pos b0 _ _) (Real.rpow_pos_of_pos (by positivity) _)
  have v1 : v<1 := by
    have W1 : (1:ℝ)≤1+(partialWidth j:ℝ) := by linarith [Nat.cast_nonneg (α:=ℝ) (partialWidth j)]
    have w := Real.rpow_le_one_of_one_le_of_nonpos W1 (neg_nonpos.mpr η0)
    have e := mul_le_mul_of_nonneg_left w (packet_budget_pos b0 R j).le
    rw [mul_one] at e
    exact e.trans_lt (packet_budget_lt_one b0 b1 R j)
  let x := v⁻¹
  have x1 : 1<x := (one_lt_inv₀ v0).mpr v1
  have x0 : 0<x := zero_lt_one.trans x1
  let d := ⌈Real.logb 2 x⌉₊
  have lg : 0<Real.logb 2 x := Real.logb_pos (by norm_num) x1
  have d0 : 0<d := Nat.ceil_pos.mpr lg
  have I : (2:ℝ)^(Real.logb 2 x)=x := Real.rpow_logb (by norm_num) (by norm_num) x0
  have L : x≤(2:ℝ)^d := by
    rw [←I,←Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
  have U : (2:ℝ)^d≤2*x := by
    rw [←Real.rpow_natCast]
    apply (Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.ceil_lt_add_one lg.le).le).trans
    rw [Real.rpow_add (by norm_num),I,Real.rpow_one,mul_comm]
  let δ : UnitRate := ⟨((2:ℝ)^d)⁻¹,by
    exact ⟨inv_nonneg.mpr (by positivity),inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))⟩⟩
  let q := ⌈Real.logb 2 ((j:ℝ)*Real.log ((j:ℝ)+1))⌉₊
  refine ⟨d+3*q,Nat.add_pos_left d0 _,δ,?_,?_,?_⟩
  · change 1/(2:ℝ)^(d+3*q)=((2:ℝ)^d)⁻¹/(((2:ℕ)^q:ℕ):ℝ)^3
    rw [Nat.cast_pow,Nat.cast_ofNat,pow_add,Nat.mul_comm 3 q,pow_mul,one_div,div_eq_mul_inv,mul_inv]
  · have B := inv_anti₀ (show (0:ℝ)<(2:ℝ)^d by positivity) U
    change v/2≤((2:ℝ)^d)⁻¹
    rw [mul_inv,show x⁻¹=v from inv_inv _] at B
    simpa [div_eq_mul_inv,mul_comm] using B
  · have V := inv_anti₀ x0 L
    change ((2:ℝ)^d)⁻¹≤v
    simpa [x] using V
end C186AZ

namespace C186BD
open C186AR C186AS C186AT C186AZ
open scoped C186AR C186AS
def sourceIndex (j : ℕ) : ℕ := max 2 j
def nativeDegree (j : ℕ) : ℕ :=
  ⌈Real.logb 2 ((sourceIndex j:ℝ)*Real.log ((sourceIndex j:ℝ)+1))⌉₊
theorem native_degree_pos (j : ℕ) : 0<nativeDegree j := by
  have h : (2:ℝ)≤sourceIndex j := by exact_mod_cast (le_max_left 2 j)
  have e : (1:ℝ)≤Real.log ((sourceIndex j:ℝ)+1) := by
    have q : Real.exp 1≤(sourceIndex j:ℝ)+1 := Real.exp_one_lt_d9.le.trans (by linarith)
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) q
  exact Nat.ceil_pos.mpr (Real.logb_pos (by norm_num) (by
    have m := mul_le_mul h e (by norm_num) (show (0:ℝ)≤sourceIndex j by positivity)
    linarith only [m]))
theorem erasureSpec {b₀ η : ℝ} (b0 : 0<b₀) (b1 : b₀<1) (η0 : 0≤η) (j R : ℕ) :
    ∃ (s : ℕ) (_s0 : 0<s) (δ : UnitRate),
      flagP s=(δ:ℝ)/(partialWidth j:ℝ)^3 ∧
      packetBudget b₀ R j*(1+(partialWidth j:ℝ))^(-η)/2≤(δ:ℝ) ∧
      (δ:ℝ)≤packetBudget b₀ R j*(1+(partialWidth j:ℝ))^(-η) :=
  native_erasure_exists b0 b1 η0 R j
def flagIndex {b₀ η : ℝ} (b0 : 0<b₀) (b1 : b₀<1) (η0 : 0≤η) (j R : ℕ) : ℕ :=
  (erasureSpec b0 b1 η0 j R).choose
theorem flagIndex_pos {b₀ η : ℝ} (b0 : 0<b₀) (b1 : b₀<1) (η0 : 0≤η) (j R : ℕ) :
    0<flagIndex b0 b1 η0 j R := (erasureSpec b0 b1 η0 j R).choose_spec.choose
def epsilonRate {b₀ η : ℝ} (b0 : 0<b₀) (b1 : b₀<1) (η0 : 0≤η) (j R : ℕ) : UnitRate :=
  (erasureSpec b0 b1 η0 j R).choose_spec.choose_spec.choose
theorem epsilon_spec {b₀ η : ℝ} (b0 : 0<b₀) (b1 : b₀<1) (η0 : 0≤η) (j R : ℕ) :
    let δ := epsilonRate b0 b1 η0 j R
    flagP (flagIndex b0 b1 η0 j R)=(δ:ℝ)/(partialWidth j:ℝ)^3 ∧
    packetBudget b₀ R j*(1+(partialWidth j:ℝ))^(-η)/2≤(δ:ℝ) ∧
    (δ:ℝ)≤packetBudget b₀ R j*(1+(partialWidth j:ℝ))^(-η) :=
  (erasureSpec b0 b1 η0 j R).choose_spec.choose_spec.choose_spec
def protoConfigs {b₀ η : ℝ} (b0 : 0<b₀) (b1 : b₀<1) (η0 : 0≤η) (j R : ℕ) : Config R :=
  originalConfig (max (horizonScale j) (partialWidth j)) (partialWidth j) R
    (flagIndex b0 b1 η0 j R) (partial_width_pos _) (le_max_right _ _) (flagIndex_pos b0 b1 η0 j R)
    (epsilonRate b0 b1 η0 j R) (epsilon_spec b0 b1 η0 j R).1 (packetBudget b₀ R j) η
    (packet_budget_pos b0 R _) (packet_budget_lt_one b0 b1 R _) η0
def nativeConfigs {b₀ η : ℝ} (b0 : 0<b₀) (b1 : b₀<1) (η0 : 0≤η) (j R : ℕ) : Config R :=
  protoConfigs b0 b1 η0 (sourceIndex j) R
theorem native_configs_width {b₀ η : ℝ} (b0 : 0<b₀) (b1 : b₀<1) (η0 : 0≤η) (j R : ℕ) :
    (nativeConfigs b0 b1 η0 j R).width=2^nativeDegree j := rfl
def nativeMaterial {b₀ η : ℝ} (b0 : 0<b₀) (b1 : b₀<1) (η0 : 0≤η)
    {bstar ξ : ℝ} (bs : bstar∈Icc (0:ℝ) 1) (hξ : 0≤ξ)
    (Q : (j : ℕ)→Measure (Grain (denseWidth j))) [∀ j,IsProbabilityMeasure (Q j)] :
    Measure BinaryLine :=
  stationaryStack (mixedSchedule originalDepth (denseSchedule bs hξ Q)
    (originalSparseFamily (nativeConfigs b0 b1 η0) nativeDegree native_degree_pos
      (native_configs_width b0 b1 η0) (fun j=>nativeBinaryRead (nativeDegree j) (native_degree_pos j))))
end C186BD

namespace C186DenseCost
open C186AR C186AS C186AT C186AU C186AZ C186BD
open scoped C186AR C186AS
def denseLeaves (j : ℕ) : ℕ := denseWidth j/partialWidth j
def FitsDense (j : ℕ) : Prop :=
  2≤j ∧ denseLeaves j*partialWidth j=denseWidth j ∧
    (256:ℝ)*(partialWidth j:ℝ)^4≤denseLeaves j
def fittedTileMass (T S N : ℕ) (θ : UnitRate) : ℝ :=
  ((T:ℝ)*(θ:ℝ)/4)*(Real.exp (-128)/128/((T:ℝ)^2*(S:ℝ)^6))*
    (1-4/((N/S-1:ℕ):ℝ))
structure DensePayloadSpec (j : ℕ) (Q : Measure (Grain (denseWidth j))) : Prop where
  prob : IsProbabilityMeasure Q
  eight : FiniteWalsh8 Q
  lower : let _ := prob; FitsDense j → ∀ (N : ℕ) (a : ℤ) (θ : UnitRate),0<N → 2*N≤denseWidth j →
    (((denseWidth j)+N:ℕ):ℝ)*(θ:ℝ)≤1/2 → 4≤N/partialWidth j-1 →
    fittedTileMass (denseWidth j) (partialWidth j) N θ ≤
      (denseLaw (denseWidth j) θ Q).real
        (zeroTiles (N:=N) a (partialWidth j) ((N/partialWidth j-1)/4))
def originalDensePayload (j : ℕ) : Measure (Grain (denseWidth j)) :=
  if h : ∃ Q, DensePayloadSpec j Q then Classical.choose h else iid (Fin (denseWidth j)) fairCoin
instance originalDensePayload_probability (j : ℕ) : IsProbabilityMeasure (originalDensePayload j) := by
  unfold originalDensePayload
  split
  · rename_i h; exact (Classical.choose_spec h).prob
  · infer_instance
def denseMixedMaterial {b₀ ξ : ℝ} (b0 : 0<b₀) (b1 : b₀<1) (ξ1 : 1≤ξ)
    {bstar : ℝ} (bs : bstar∈Icc (0:ℝ) 1) : Measure BinaryLine :=
  nativeMaterial b0 b1 (zero_le_one.trans ξ1) bs (zero_le_one.trans ξ1) originalDensePayload
end C186DenseCost

namespace C186AO
open C186AJ C186B
variable {N : ℕ}
def gainWord (a b : ℝ) {n : ℕ} (x : Fin n→Bool) : List ℝ :=
  List.ofFn (fun i=>gain a b (x i))
def countLow (a b E : ℝ) (x : Fin N→Bool) : ℕ :=
  U8V.svCount (boxD (hop (gainWord a b x)) N) E
end C186AO

namespace C186AV
def actualObservedWindow {N : ℕ} (μ : Measure (Fin N→Bool)) (γ : ℝ) :
    Measure (Fin N→Bool) :=
  Measure.sum fun x : Fin N→Bool=>
    (ENNReal.ofReal (∫ y,C186AK.kernel γ y x ∂μ)) • Measure.dirac x
end C186AV

namespace C186Converse
open C186AO C186AT C186AV C186DenseCost
theorem native_qstar_sharp_spectral_log_cost
    {b₀ ξ : ℝ} (b0 : 0<b₀) (b1 : b₀<1) (ξ1 : 1≤ξ)
    {bstar : ℝ} (bs : bstar∈Icc (0:ℝ) 1) (star : 0<bstar) (a : ℤ)
    {u v γmax d h : ℝ} (u0 : 0<u) (uv : u<v)
    (g0 : 0≤γmax) (g1 : γmax≤1) (drift : u<(1-γmax)*(u+v)/2) (dp : 0<d)
    (hh : h∈Icc (1:ℝ) 2)
    {N r : ℕ→ℕ} {t γ : ℕ→ℝ} (Ninf : Tendsto N atTop atTop)
    (noise : ∀ᶠ k in atTop,0≤γ k ∧ γ k≤γmax)
    (clock : ∀ᶠ k in atTop,t k=Real.log (N k:ℝ)/(C186AJ.kappa 0 u v))
    (expo : Tendsto (fun k=>Real.log ((N k:ℝ)*Real.exp (-(C186AJ.kappa (γ k) u v)*t k))/Real.log (t k))
      atTop (𝓝 h))
    (rank : Tendsto (fun k=>(r k:ℝ)*Real.log (Real.log (N k:ℝ))/Real.log (N k:ℝ)) atTop (𝓝 d)) :
    let P := denseMixedMaterial b0 b1 ξ1 bs
    let p := fun k=>(actualObservedWindow (P.map (C186AR.view a (N k))) (γ k)).real
      {x | r k≤countLow u v (Real.exp (-t k)) x}
    let cost := min d (min (ξ+d*(2-h)) (ξ+2))
    (∀ᶠ k in atTop,0<p k) ∧
    Tendsto (fun k=>-Real.log (p k)/Real.log (N k:ℝ)) atTop (𝓝 cost) := by
  sorry
end C186Converse

end D09Standalone
end
end
