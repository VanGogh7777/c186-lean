module
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

@[expose] public section
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal

namespace D09ProjectionAudit

-- Verbatim computational formulas. The two noncomputational interfaces (original
-- layer type and historical outer application) are supplied by the historical audit.
abbrev MarkedLine := ℤ → Option Bool
scoped instance optionMeasurable : MeasurableSpace (Option Bool) := ⊤
abbrev StackWorld := (ℤ → Bool) × (ℕ → MarkedLine)

def mergeMarkAt (a b : Option Bool) : Option Bool := b.or a
def mergeMark (w : MarkedLine×MarkedLine) : MarkedLine :=
  fun x=>mergeMarkAt (w.1 x) (w.2 x)

def scaleLaw (d : Measure MarkedLine) (s : ℕ → Measure MarkedLine) : ℕ → Measure MarkedLine
  | 0 => d
  | n+1 => ((scaleLaw d s n).prod (s (n+1))).map mergeMark

def historicalBlock {L : Type*} (oldMerge : L → L → L) (d : L) (s : ℕ → L) : ℕ → L
  | 0 => d
  | n+1 => oldMerge (historicalBlock oldMerge d s n) (s (n+1))

theorem scaleLaw_fidelity {L : Type*} (law : L → Measure MarkedLine)
    (oldMerge : L → L → L)
    (merge_projection : ∀ a b, law (oldMerge a b) = ((law a).prod (law b)).map mergeMark)
    (d : L) (s : ℕ → L) (n : ℕ) :
    scaleLaw (law d) (fun k => law (s k)) n = law (historicalBlock oldMerge d s n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [scaleLaw, historicalBlock, merge_projection, ih]

def stagePaint : ℕ→StackWorld→ℤ→Bool
  | 0,w,x => w.1 x
  | n+1,w,x => (w.2 n x).getD (stagePaint n w x)

def settled (w : StackWorld) (x : ℤ) : Bool :=
  decide (∃ n : ℕ,∀ m : ℕ,n≤m→stagePaint m w x=true)

def productAndSettle (root : Measure (ℤ → Bool)) (layers : ℕ → Measure MarkedLine) :
    Measure (ℤ → Bool) := (root.prod (Measure.infinitePi layers)).map settled

theorem stack_fidelity {L : Type*} (law : L → Measure MarkedLine)
    (oldMerge : L → L → L)
    (merge_projection : ∀ a b, law (oldMerge a b) = ((law a).prod (law b)).map mergeMark)
    (root : Measure (ℤ → Bool)) (n : ℕ → ℕ) (D : ℕ → L) (S : ℕ → ℕ → L) :
    productAndSettle root (fun j => scaleLaw (law (D j)) (fun k => law (S j k)) (n j)) =
      productAndSettle root (fun j => law (historicalBlock oldMerge (D j) (S j) (n j))) :=
  congrArg (productAndSettle root) (funext (fun j => scaleLaw_fidelity law oldMerge merge_projection
    (D j) (S j) (n j)))

def finiteWeightDirect {X : Type*} [Fintype X] [MeasurableSpace X] (p : X → ℝ) : Measure X :=
  Measure.sum (fun x => (ENNReal.ofReal (p x)) • Measure.dirac x)

theorem finiteWeightDirect_fidelity {X : Type*} [Fintype X] [MeasurableSpace X]
    (p : X → ℝ) (h0 : ∀ x, 0 ≤ p x) (h1 : ∑ x, p x = 1) :
    finiteWeightDirect p =
      (PMF.ofFintype (fun x => ENNReal.ofReal (p x)) (by
        rw [←ENNReal.ofReal_sum_of_nonneg (fun x _ => h0 x), h1, ENNReal.ofReal_one])).toMeasure := by
  ext s hs
  rw [finiteWeightDirect, Measure.sum_apply _ hs, PMF.toMeasure_ofFintype_apply _ s hs]
  apply tsum_congr
  intro x
  rw [smul_apply, Measure.dirac_apply' _ hs]
  simp [Set.indicator_apply]

#print axioms scaleLaw_fidelity
#print axioms stack_fidelity
#print axioms finiteWeightDirect_fidelity
end D09ProjectionAudit
end
