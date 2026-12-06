/- SPDX-License-Identifier: Apache-2.0 -/
module
public import C186AH.Quenched
public import C186AH.Exponent
public import Mathlib.Topology.Order.Monotone

@[expose] public section

noncomputable section
namespace C186AH
open C186B C186F C186L C186T U8V C186Q Filter MeasureTheory
open scoped Topology
variable {W : C186AG.Width}
private theorem K_mono (n : ℕ) (xs : List ℝ) {t u : ℝ} (h : t≤u) : K n t xs ≤ K n u xs := by
  let T := boxD (hop xs) n
  have H := Fintype.card_le_of_injective
    (fun v:Low T t => (⟨v.1,v.2.trans h⟩:Low T u))
    (fun v w e=>Subtype.ext (congrArg (fun x:Low T u=>x.val) e))
  unfold K; exact_mod_cast H

private theorem F_mono {Q : Cube W.n→ℝ} (hQ : law Q) {r : ℝ} (h0 : 0≤r) (h1 : r≤1)
    (a b : ℝ) : Monotone (fun t=>expectedIDS Q r a b (max 0 t)) := by
  intro t u h
  have hp := weight_law hQ h0 h1
  apply le_of_tendsto_of_tendsto' (fixed_energy_limit hQ h0 h1 a b (le_max_left 0 t))
    (fixed_energy_limit hQ h0 h1 a b (le_max_left 0 u))
  intro n
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
  apply offset_mono hp.1
  intro c i
  apply iid_mono _ hp.1
  intro cs _
  exact K_mono _ _ (max_le_max_left 0 h)

/-- Convergence of monotone functions on all rationals plus the jumps of
their target upgrades to pointwise convergence at every real argument. -/
private theorem dense_squeeze (X : ℕ→ℝ→ℝ) (F : ℝ→ℝ) (mono : ∀n,Monotone (X n))
    (rat : ∀q:ℚ,Tendsto (fun n=>X n q) atTop (𝓝 (F q))) (t : ℝ)
    (cont : ContinuousAt F t) : Tendsto (fun n=>X n t) atTop (𝓝 (F t)) := by
  apply Metric.tendsto_nhds.mpr; intro ε he
  obtain ⟨δ,hd,h⟩ := Metric.continuousAt_iff.mp cont (ε/2) (by positivity)
  obtain ⟨l,l0,l1⟩ := exists_rat_btwn (show t-δ<t by linarith)
  obtain ⟨r,r0,r1⟩ := exists_rat_btwn (show t<t+δ by linarith)
  have L := h (x:=(l:ℝ)) (by rw [Real.dist_eq,abs_lt]; constructor <;> linarith)
  have R := h (x:=(r:ℝ)) (by rw [Real.dist_eq,abs_lt]; constructor <;> linarith)
  filter_upwards [Metric.tendsto_nhds.mp (rat l) (ε/2) (by positivity),
    Metric.tendsto_nhds.mp (rat r) (ε/2) (by positivity)] with n hnL hnR
  rw [Real.dist_eq,abs_lt] at L R hnL hnR ⊢
  constructor
  · linarith only [L.1,hnL.1,mono n l1.le]
  · linarith only [R.2,hnR.2,mono n r0.le]

/-- A *single* full-measure set works for all nonnegative energies and
all initial physical offsets, including discontinuities and inclusive endpoints.
No claim about an infinite operator's spectral projection is used. -/
theorem quenched_all {Q : Cube W.n→ℝ} (hQ : law Q) {r : ℝ} (h0 : 0≤r) (h1 : r≤1) (a b : ℝ) :
    ∀ᵐ ω ∂seqLaw (weight_law hQ h0 h1), ∀init : List ℝ,init.length≤(W.n+1) → ∀t:ℝ,0≤t →
      Tendsto (fun n=>sampleDensity a b init ω n t) atTop (𝓝 (expectedIDS Q r a b t)) := by
  let F := fun t=>expectedIDS Q r a b (max 0 t)
  let D := {t:ℝ | ¬ContinuousAt F t}
  have cd : D.Countable := (F_mono hQ h0 h1 a b).countable_not_continuousAt
  let Good := fun (ω:ℕ→(Mark W.n)) (t:ℝ) => ∀init:List ℝ,init.length≤(W.n+1) →
    Tendsto (fun n=>sampleDensity a b init ω n (max 0 t)) atTop (𝓝 (F t))
  have at_t (t:ℝ) : ∀ᵐ ω ∂seqLaw (weight_law hQ h0 h1), Good ω t :=
    quenched_fixed hQ h0 h1 a b (le_max_left 0 t)
  have disc : ∀ᵐ ω ∂seqLaw (weight_law hQ h0 h1),∀t∈D,Good ω t :=
    (ae_ball_iff cd).mpr fun t _=>at_t t
  have rat := ae_all_iff.mpr (fun q:ℚ=>at_t (q:ℝ))
  filter_upwards [disc,rat] with ω hd hr
  intro init hi t ht
  let X := fun n s=>sampleDensity a b init ω n (max 0 s)
  suffices goal : Tendsto (fun n=>X n t) atTop (𝓝 (F t)) by
    simpa only [X,F,max_eq_right ht] using goal
  by_cases h : t∈D
  · exact hd t h init hi
  · apply dense_squeeze X F _ (fun q=>hr q init hi) t (not_not.mp h)
    intro n x y hxy
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
    exact K_mono _ _ (max_le_max_left 0 hxy)

/-- Sample-defined IDOS, using the limit of actual open-box counts per
cell along this trajectory. The next theorem proves its limit exists on
the same probability-one event at all energies needed by the exponent. -/
def sampleIDS (a b : ℝ) (init : List ℝ) (ω : ℕ→(Mark W.n)) (t : ℝ) :=
  limUnder atTop (fun n : ℕ=>(observedBoxCount (streamHop a b init ω) n t:ℝ)/n)

theorem quenched_exponent {Q : Cube W.n→ℝ} {δ r a b : ℝ}
    (hd : 0<δ) (hQ : W.Primary δ Q) (ha : 0<a) (hab : a<b) (h0 : 0≤r) (h1 : r≤1) :
    ∀ᵐ ω ∂seqLaw (weight_law hQ.1.1 h0 h1), ∀init : List ℝ,init.length≤(W.n+1) →
      Tendsto (fun T : ℝ => -Real.log (sampleIDS a b init ω (Real.exp (-T)))/T) atTop
        (𝓝 (root Q r a b)) := by
  filter_upwards [quenched_all hQ.1.1 h0 h1 a b] with ω hw
  intro init hi
  apply (expected_exponent_all hd hQ ha hab h0 h1).congr
  intro T
  have vv := (hw init hi _ (Real.exp_pos (-T)).le).limUnder_eq
  simp only [sampleDensity,K,nested_boxes] at vv
  rw [sampleIDS,vv]

end C186AH
