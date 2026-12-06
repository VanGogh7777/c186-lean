module
public import C186BA.Selected

@[expose] public section


/-! True flag-one leaf tape concentration on the prefixes selected
from one physical geometry. The small expectation is retained in the
variance, rather than upper bounding variance by the total sites. -/
namespace C186BA
open Set MeasureTheory ProbabilityTheory C186AR C186AS C186AT C186AW C186AX
open scoped Classical ENNReal BigOperators
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

private def oneIf (b : Bool) : ℝ := if b then 1 else 0

private theorem one_if_meas : Measurable oneIf := measurable_of_finite _

private theorem one_if_lp (p : UnitRate) : MemLp oneIf 2 (startCoin p) :=
  memLp_of_bounded (a:=0) (b:=1) (Filter.Eventually.of_forall fun b=>by cases b <;> norm_num [oneIf])
    one_if_meas.aestronglyMeasurable 2

private theorem one_if_mean (p : UnitRate) :
    ∫ b,oneIf b ∂startCoin p=(p:ℝ) := by
  have e : oneIf=Set.indicator ({true}:Set Bool) (1:Bool→ℝ) := by
    funext b
    cases b <;> simp [oneIf]
  rw [e,integral_indicator_one (measurableSet_singleton _),startCoin_true]

private theorem one_if_var (p : UnitRate) :
    variance oneIf (startCoin p)≤(p:ℝ) := by
  have e : (fun b=>oneIf b^2)=oneIf := by funext b; cases b <;> norm_num [oneIf]
  have q := variance_le_expectation_sq (one_if_lp p).aestronglyMeasurable
  change variance oneIf (startCoin p)≤ ∫ b,oneIf b^2 ∂startCoin p at q
  rwa [e,one_if_mean] at q

private def coinSum {I : Type*} [Fintype I] (v : I→Bool) : ℝ := ∑ i,oneIf (v i)

private theorem coin_sum_mean {I : Type*} [Fintype I] (p : UnitRate) :
    ∫ v,coinSum v ∂(Measure.pi (fun _ : I=>startCoin p))=(Fintype.card I:ℝ)*(p:ℝ) := by
  let μ := Measure.pi (fun _ : I=>startCoin p)
  unfold coinSum
  rw [integral_finsetSum]
  · have re (i : I) : ∫ v,oneIf (v i) ∂μ=(p:ℝ) := by
      rw [←one_if_mean p]
      have mp := measurePreserving_eval (fun _ : I=>startCoin p) i
      rw [←mp.map_eq,integral_map mp.measurable.aemeasurable one_if_meas.aestronglyMeasurable]
    change (∑ i : I,(∫ v,oneIf (v i) ∂μ))=_
    simp only [re,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  · intro i _
    exact ((one_if_lp p).comp_measurePreserving (measurePreserving_eval _ i)).integrable (by norm_num)

private theorem coin_sum_var {I : Type*} [Fintype I] (p : UnitRate) :
    variance (coinSum (I:=I)) (Measure.pi (fun _ : I=>startCoin p))≤(Fintype.card I:ℝ)*(p:ℝ) := by
  have e : coinSum (I:=I)=(∑ i : I,fun v : I→Bool=>oneIf (v i)) := by
    funext v
    simp only [coinSum,Finset.sum_apply]
  rw [e,variance_sum_pi (fun _=>one_if_lp p)]
  calc
    _≤∑ _i : I,(p:ℝ) := Finset.sum_le_sum (fun _ _=>one_if_var p)
    _=_ := by simp [nsmul_eq_mul]

private theorem coin_tail {I : Type*} [Fintype I] (p : UnitRate)
    (m : 0<Fintype.card I) (hp : 0<(p:ℝ)) :
    Measure.pi (fun _ : I=>startCoin p) {v | coinSum v<(Fintype.card I:ℝ)*(p:ℝ)/2} ≤
      ENNReal.ofReal (4/((Fintype.card I:ℝ)*(p:ℝ))) := by
  let μ := Measure.pi (fun _ : I=>startCoin p)
  let c := (Fintype.card I:ℝ)*(p:ℝ)
  have c0 : 0<c := mul_pos (by exact_mod_cast m) hp
  let d := c/2
  have d0 : 0<d := by dsimp [d]; positivity
  have M : MemLp (coinSum (I:=I)) 2 μ := by
    unfold coinSum
    exact memLp_finsetSum Finset.univ (fun i _=>(one_if_lp p).comp_measurePreserving (measurePreserving_eval _ i))
  have inc : {v : I→Bool | coinSum v<d}⊆{v : I→Bool | d≤|coinSum v-(∫ w,coinSum w ∂μ)|} := by
    intro v h
    have h : coinSum v<d := h
    rw [Set.mem_ofPred_eq,coin_sum_mean]
    change d≤|coinSum v-c|
    dsimp [d] at *
    rw [abs_of_nonpos (by linarith)]
    linarith
  change μ {v | coinSum v<d}≤ENNReal.ofReal (4/c)
  apply (measure_mono inc).trans ((meas_ge_le_variance_div_sq M d0).trans _)
  apply ENNReal.ofReal_le_ofReal
  calc
    _≤c/d^2 := div_le_div_of_nonneg_right (coin_sum_var (I:=I) p) (sq_nonneg _)
    _=_ := by dsimp [d];field_simp;norm_num

def leafReadyCount (C : Config R) (a : ℤ) (n : ℕ) (u : Geometry) (w : LeafField C) : ℕ :=
  ((bottomRuns C a n u).filter fun i=>quietWord (w (bottomChosen C a i.val u)).2.1=true).card

private theorem leaf_count_as_sum (C : Config R) (a : ℤ) (n : ℕ) (u : Geometry)
    (w : LeafField C) :
    (leafReadyCount C a n u w:ℝ)=
      coinSum (fun i=>quietWord (w (selectedStart C a n u i)).2.1) := by
  let K := bottomRuns C a n u
  let p (i : Fin n) := quietWord (w (bottomChosen C a i.val u)).2.1=true
  change ((K.filter p).card:ℝ)=∑ i : K,if p i.val then 1 else 0
  have e : (Finset.univ : Finset K)=K.attach := by ext i;simp
  rw [Finset.sum_boole,e,Finset.filter_attach p K,Finset.card_map,Finset.card_attach]

/-- The true selected physical starts keep their genuine post-flag
coin law. This is conditional on the supplied geometry, before
integration; root flags themselves are not assumed independent. -/
theorem actual_leaf_count_tail (C : Config R) {q : ℕ} (hq : 0<q)
    (hS : C.width=2^q) (bit : BinaryRead q) (hb : bit≠0)
    (a : ℤ) (n : ℕ) (u : Geometry) (hn : 0<(bottomRuns C a n u).card) :
    let F := actualFields q hq C.width hS
    (leafFieldLaw C (flaggedWordLaw F bit) (unflaggedCodeLaw F bit))
      {w | (leafReadyCount C a n u w:ℝ)<((bottomRuns C a n u).card:ℝ)/(4*(C.width:ℝ))} ≤
      ENNReal.ofReal (8*(C.width:ℝ)/((bottomRuns C a n u).card:ℝ)) := by
  dsimp only
  let F := actualFields q hq C.width hS
  let K := bottomRuns C a n u
  let f (w : LeafField C) (i : K) := quietWord (w (selectedStart C a n u i)).2.1
  let p := pureUnit C.width C.positiveWidth
  have mf : Measurable f := Measurable.of_eval fun _=>
    (measurable_of_finite (fun z : LeafSample C.width=>quietWord z.2.1)).comp (measurable_pi_apply _)
  let E : Set (K→Bool) := {v | coinSum v<(Fintype.card K:ℝ)*(p:ℝ)/2}
  have mE : MeasurableSet E := (Set.toFinite E).measurableSet
  have W : (C.width:ℝ)>0 := by exact_mod_cast C.positiveWidth
  have h : {w | (leafReadyCount C a n u w:ℝ)<(K.card:ℝ)/(4*(C.width:ℝ))}=f ⁻¹' E := by
    ext w
    simp only [E,Set.mem_preimage,Set.mem_ofPred_eq,leaf_count_as_sum,f,Fintype.card_coe]
    change coinSum (f w)<_ ↔ coinSum (f w)<(K.card:ℝ)*(1/(2*(C.width:ℝ)))/2
    have z : (K.card:ℝ)/(4*(C.width:ℝ))=(K.card:ℝ)*(1/(2*(C.width:ℝ)))/2 := by ring
    rw [z]
  rw [h,←Measure.map_apply mf mE,actual_pure_prefix_coins C hq hS bit hb
    (selected_start_injective C a n u)]
  have T := coin_tail (I:=K) p (by simpa [K] using hn) (by change 0<1/(2*(C.width:ℝ));positivity)
  have kn : (0:ℝ)<K.card := by exact_mod_cast hn
  have e : 4/((Fintype.card K:ℝ)*(p:ℝ))=8*(C.width:ℝ)/(K.card:ℝ) := by
    rw [Fintype.card_coe]
    change 4/((K.card:ℝ)*(1/(2*(C.width:ℝ))))=_
    field_simp;norm_num
  rwa [e] at T

end
end C186BA
