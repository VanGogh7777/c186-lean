module
public import C186BD.StationaryFrame
public import C186AU.RetainedTiles

@[expose] public section

/-! The dense payload is selected at its own scale before an observation horizon,
before readout, and independently of all later material layers. -/
noncomputable section
namespace C186DenseCost
open Classical Finset Set MeasureTheory C186AR C186AT C186AS C186AU C186AZ C186BD
open scoped C186AR C186AS
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

def denseLeaves (j : ℕ) : ℕ := denseWidth j/partialWidth j

def FitsDense (j : ℕ) : Prop :=
  2≤j ∧ denseLeaves j*partialWidth j=denseWidth j ∧
    (256:ℝ)*(partialWidth j:ℝ)^4≤denseLeaves j

/-- Uniform finite covered-window charge on one scale, including the
stationary covering-start chance and the four-wise flag endpoint. -/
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

private theorem iid_grain_fair (T : ℕ) : FiniteWalsh8 (iid (Fin T) fairCoin) := by
  intro s non _
  unfold moment ws
  rw [iid_finite_coordinate_moments fairCoin s (fun _=>sign)
    (fun _=>measurable_of_finite _)]
  obtain ⟨i,hi⟩ := non
  apply Finset.prod_eq_zero hi
  rw [show fairCoin=startCoin ⟨1/2,by constructor <;> norm_num⟩ from rfl,coin_bmean]
  simp [bmean,sign]
  norm_num

private theorem fixed_fitted_grain {q S B T : ℕ} (q0 : 0<q) (Sval : S=2^q) (Tval : B*S=T)
    (large : (256:ℝ)*(S:ℝ)^4≤B) :
    ∃ Q : Measure (Grain T),∃ prob : IsProbabilityMeasure Q, let _ := prob; FiniteWalsh8 Q ∧
      ∀ (N : ℕ) (a : ℤ) (θ : UnitRate),0<N → 2*N≤T →
        ((T+N:ℕ):ℝ)*(θ:ℝ)≤1/2 → 4≤N/S-1 →
        fittedTileMass T S N θ≤
          (denseLaw T θ Q).real (zeroTiles (N:=N) a S ((N/S-1)/4)) := by
  subst T
  let field := actualFields q q0 S Sval
  let bit := nativeBinaryRead q q0
  obtain ⟨μ,prob,four,symm,walsh,lower⟩ :=
    native_dense_fitting_zero_tiles (B:=B) field bit (nativeBinaryRead_nonzero q q0) q0 Sval large
  let := prob
  exact ⟨nativeGrainLaw field bit q0 actualTile μ,inferInstance,walsh,lower⟩

theorem exists_fixed_payload (j : ℕ) : ∃ Q,DensePayloadSpec j Q := by
  by_cases h : FitsDense j
  · have j2 := h.1
    have Sval : partialWidth j=2^nativeDegree j := by
      unfold partialWidth nativeDegree sourceIndex
      rw [max_eq_right j2]
    obtain ⟨Q,prob,walsh,lower⟩ :=
      fixed_fitted_grain (native_degree_pos j) Sval h.2.1 h.2.2
    exact ⟨Q,⟨prob,walsh,fun _=>lower⟩⟩
  · exact ⟨iid (Fin (denseWidth j)) fairCoin,⟨inferInstance,iid_grain_fair _,fun g=>(h g).elim⟩⟩

/-- One fixed scale-indexed choice of the original correlated grains.
No target horizon or downstream material parameter occurs in this definition. -/
def originalDensePayload (j : ℕ) : Measure (Grain (denseWidth j)) :=
  Classical.choose (exists_fixed_payload j)

theorem originalDensePayload_spec (j : ℕ) : DensePayloadSpec j (originalDensePayload j) :=
  Classical.choose_spec (exists_fixed_payload j)

instance originalDensePayload_probability (j : ℕ) :
    IsProbabilityMeasure (originalDensePayload j) := (originalDensePayload_spec j).prob

theorem originalDensePayload_eight (j : ℕ) : FiniteWalsh8 (originalDensePayload j) :=
  (originalDensePayload_spec j).eight

end C186DenseCost
