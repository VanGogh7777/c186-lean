module
public import C186AY.MarkerTails

@[expose] public section


/-! Simultaneous length and child-start bounds in the literal B329 top
bracket. The padded tests are deterministic reads on the same cloud;
no cell-conditioned binomial or independence of levels is assumed. -/
namespace C186AY
open Set MeasureTheory C186AR C186AS C186AX
open scoped Classical ENNReal BigOperators
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

def cellBudget (ρ : UnitRate) (H : ℕ) : ℕ :=
  ⌈4*Real.log (H:ℝ)/(ρ:ℝ)⌉₊

def offspringBudget (ρ : UnitRate) (d H : ℕ) : ℕ :=
  ⌈((d:ℝ)*(ρ:ℝ)+4*Real.log (H:ℝ))/Real.log 2⌉₊

def geometryTail (H : ℕ) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-(4*Real.log (H:ℝ))))

theorem geometry_tail_exact {H : ℕ} (hp : 0<H) :
    geometryTail H=ENNReal.ofReal (1/(H:ℝ)^4) := by
  have p : (0:ℝ)<H := by exact_mod_cast hp
  unfold geometryTail
  rw [Real.exp_neg, show (4:ℝ)*Real.log H=((4:ℕ):ℝ)*Real.log H by norm_num,
    Real.exp_nat_mul,Real.exp_log p, one_div]

private theorem budget_gap_tail (ρ : UnitRate) (rp : 0<(ρ:ℝ)) (H : ℕ) (x : ℤ) :
    uniformLine (gapFailure ρ x (cellBudget ρ H))≤geometryTail H := by
  have p := Nat.le_ceil (4*Real.log (H:ℝ)/(ρ:ℝ))
  have p : 4*Real.log (H:ℝ)≤(cellBudget ρ H:ℝ)*(ρ:ℝ) := (div_le_iff₀ rp).mp p
  apply (native_gap_tail _ _ _).trans
  apply ENNReal.ofReal_le_ofReal
  exact Real.exp_le_exp.mpr (by change -(cellBudget ρ H:ℝ)*(ρ:ℝ)≤-(4*Real.log (H:ℝ)); linarith)

private theorem budget_crowd_tail (ρ : UnitRate) (d H : ℕ) (x : ℤ) :
    uniformLine (crowdFailure ρ x d (offspringBudget ρ d H))≤geometryTail H := by
  have p := (div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))).mp
    (Nat.le_ceil (((d:ℝ)*(ρ:ℝ)+4*Real.log (H:ℝ))/Real.log 2))
  apply (native_crowd_tail _ _ _ _).trans
  apply ENNReal.ofReal_le_ofReal
  exact Real.exp_le_exp.mpr (by change (d:ℝ)*↑ρ+4*Real.log ↑H≤(offspringBudget ρ d H:ℝ)*Real.log 2 at p;linarith)

def bracketSite (H : ℕ) (a : ℤ) (j : Fin (3*H)) : ℤ :=
  a-(H:ℤ)+(j.val:ℤ)

def nextBudget (ρ : Fin (R+1)→UnitRate) (H : ℕ) (i : Fin R) :=
  offspringBudget (ρ i.castSucc) (cellBudget (ρ i.succ) H) H

def gapBad (ρ : Fin (R+1)→UnitRate) (H : ℕ) (a : ℤ) : Set Geometry :=
  ⋃ i : Fin (R+1),⋃ j : Fin (3*H),gapFailure (ρ i) (bracketSite H a j) (cellBudget (ρ i) H)

def crowdBad (ρ : Fin (R+1)→UnitRate) (H : ℕ) (a : ℤ) : Set Geometry :=
  ⋃ i : Fin R,⋃ j : Fin (3*H),
      crowdFailure (ρ i.castSucc) (bracketSite H a j) (cellBudget (ρ i.succ) H) (nextBudget ρ H i)

def descendantBad (ρ : Fin (R+1)→UnitRate) (H : ℕ) (a : ℤ) : Set Geometry :=
  gapBad ρ H a ∪ crowdBad ρ H a

theorem descendant_bad_meas (ρ : Fin (R+1)→UnitRate) (H : ℕ) (a : ℤ) :
    MeasurableSet (descendantBad ρ H a) :=
  (MeasurableSet.iUnion fun _=>MeasurableSet.iUnion fun _=>gap_failure_meas _ _ _).union
    (MeasurableSet.iUnion fun _=>MeasurableSet.iUnion fun _=>crowd_failure_meas _ _ _ _)

def descendantLoss (R H : ℕ) : ℝ≥0∞ :=
  ((R+1:ℕ):ℝ≥0∞)*(((3*H:ℕ):ℝ≥0∞)*geometryTail H) +
    (R:ℝ≥0∞)*(((3*H:ℕ):ℝ≥0∞)*geometryTail H)

/-- Exactly 3H candidate left positions at each tested level. -/
theorem descendant_bad_probability (ρ : Fin (R+1)→UnitRate) (H : ℕ) (a : ℤ)
    (rp : ∀ i,0<(ρ i:ℝ)) :
    uniformLine (descendantBad ρ H a)≤descendantLoss R H := by
  have g (i : Fin (R+1)) :
      uniformLine (⋃ j : Fin (3*H),gapFailure (ρ i) (bracketSite H a j) (cellBudget (ρ i) H)) ≤
        (((3*H:ℕ):ℝ≥0∞)*geometryTail H) := by
    refine (measure_iUnion_fintype_le uniformLine _).trans ?_
    refine (Finset.sum_le_sum (fun j _=>budget_gap_tail (ρ i) (rp i) H (bracketSite H a j))).trans ?_
    simp [nsmul_eq_mul]
  have c (i : Fin R) :
      uniformLine (⋃ j : Fin (3*H),crowdFailure (ρ i.castSucc) (bracketSite H a j)
        (cellBudget (ρ i.succ) H) (nextBudget ρ H i))≤
        (((3*H:ℕ):ℝ≥0∞)*geometryTail H) := by
    refine (measure_iUnion_fintype_le uniformLine _).trans ?_
    refine (Finset.sum_le_sum (fun j _=>budget_crowd_tail _ _ _ _)).trans ?_
    simp [nsmul_eq_mul]
  have G : uniformLine (gapBad ρ H a)≤((R+1:ℕ):ℝ≥0∞)*(((3*H:ℕ):ℝ≥0∞)*geometryTail H) := by
    refine (measure_iUnion_fintype_le uniformLine _).trans ((Finset.sum_le_sum (fun i _=>g i)).trans ?_)
    simp [nsmul_eq_mul]
  have C : uniformLine (crowdBad ρ H a)≤(R:ℝ≥0∞)*(((3*H:ℕ):ℝ≥0∞)*geometryTail H) := by
    refine (measure_iUnion_fintype_le uniformLine _).trans ((Finset.sum_le_sum (fun i _=>c i)).trans ?_)
    simp [nsmul_eq_mul]
  exact (measure_union_le _ _).trans (add_le_add G C)

private theorem bracket_site_surj {H : ℕ} {a x : ℤ} (l : a-(H:ℤ)≤x) (r : x<a+2*(H:ℤ)) :
    ∃ j : Fin (3*H),bracketSite H a j=x := by
  have hc : (((3*H:ℕ):ℤ))=3*(H:ℤ) := by push_cast;rfl
  let j : Fin (3*H) := ⟨(x-a+(H:ℤ)).toNat,by omega⟩
  refine ⟨j,?_⟩
  unfold bracketSite
  have c : (j.val:ℤ)=x-a+(H:ℤ) := Int.toNat_of_nonneg (by omega)
  omega

theorem native_count_mono_length (ρ : UnitRate) (a : ℤ) (u : Geometry) {n m : ℕ} (h : n≤m) :
    nativeCount ρ a n u≤nativeCount ρ a m u := by
  unfold nativeCount
  apply Finset.card_le_card_of_injOn (fun i=>Fin.castLE h i)
  · intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩
  · intro i hi j hj e
    exact Fin.ext (congrArg (fun x : Fin m=>x.val) e)

theorem actual_cell_length {ρ : Fin (R+1)→UnitRate} {H : ℕ} {a : ℤ} {u : Geometry}
    (good : u∉descendantBad ρ H a) (i : Fin (R+1)) {x l r : ℤ}
    (bl : a-(H:ℤ)≤l) (br : l<a+2*(H:ℤ))
    (cell : brackets (marker (ρ i) u) x l r) :
    (r-l).toNat≤cellBudget (ρ i) H := by
  obtain ⟨j,e⟩ := bracket_site_surj bl br
  by_contra! long
  apply good
  apply Or.inl
  apply Set.mem_iUnion.mpr
  refine ⟨i,Set.mem_iUnion.mpr ⟨j,?_⟩⟩
  rw [e]
  intro k
  exact cell.2.2.2.2 _ (by omega) (by have h:=k.isLt;omega)

/-- An actual cell that starts in the finite candidate bracket uses no
more than the budgeted true length. Its genuine next-finer starts
include the left wall and exclude the right wall. -/
theorem actual_cell_budgets {ρ : Fin (R+1)→UnitRate} {H : ℕ} {a : ℤ} {u : Geometry}
    (good : u∉descendantBad ρ H a) (i : Fin R) {x l r : ℤ}
    (bl : a-(H:ℤ)≤l) (br : l<a+2*(H:ℤ))
    (cell : brackets (marker (ρ i.succ) u) x l r) :
    (r-l).toNat≤cellBudget (ρ i.succ) H ∧
      nativeCount (ρ i.castSucc) l (r-l).toNat u<nextBudget ρ H i := by
  have len := actual_cell_length good i.succ bl br cell
  refine ⟨len,?_⟩
  obtain ⟨j,e⟩ := bracket_site_surj bl br
  have cap : nativeCount (ρ i.castSucc) l (cellBudget (ρ i.succ) H) u<nextBudget ρ H i := by
    by_contra! bad
    apply good
    apply Or.inr
    apply Set.mem_iUnion.mpr
    refine ⟨i,Set.mem_iUnion.mpr ⟨j,?_⟩⟩
    rw [e]
    exact bad
  exact (native_count_mono_length _ _ _ len).trans_lt cap

private theorem fin_le_last {R : ℕ} (i : Fin (R+1)) : i≤Fin.last R := Fin.le_last i

/-- All descendants on the enclosed top cell exist, lie inside the
actual walls, and have the budgeted lengths, without redrawing even
at the two enclosing walls. -/
theorem true_top_descendant_lengths (C : Config R) {H : ℕ} {a : ℤ} {u : Geometry}
    (top : u∈topCover C H a) (good : u∉descendantBad C.rates H a) :
    ∃ l r : ℤ, a-(H:ℤ)≤l ∧ l<a ∧ a+(H:ℤ)≤r ∧ r<a+2*(H:ℤ) ∧
      (∀ x∈Ico a (a+(H:ℤ)),rootAt C u x=some (l,r)) ∧
      (∀ (i : Fin (R+1)) x, x∈Ico l r →
        ∃ v w,brackets (marker (C.rates i) u) x v w ∧
          l≤v ∧ w≤r ∧ (w-v).toNat≤cellBudget (C.rates i) H) := by
  obtain ⟨l,r,ll,la,rr,ra,root⟩ := top_cover_exact_root C H a top
  have pp : (0:ℤ)<H := by
    have pp : (1:ℤ)≤H := by
      have kn : H≠0 := by
        intro h
        simp [h] at ll la
        omega
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr kn
    omega
  have h := cellAt_some.mp (root a ⟨le_rfl,by omega⟩)
  refine ⟨l,r,ll,la,rr,ra,root,?_⟩
  rintro i x ⟨lx,xr⟩
  let z := marker (C.rates i) u
  have ρ := C.descending i (Fin.last R) (fin_le_last i)
  have lm : z l=true := marker_shared_nested ρ u _ h.2.2.1
  have rm : z r=true := marker_shared_nested ρ u _ h.2.2.2.1
  obtain ⟨v,w,cv⟩ := brackets_of_two_rays z lx xr lm rm
  have lv : l≤v := by
    by_contra! k
    have z := cv.2.2.2.2 l k (lx.trans_lt cv.2.1)
    exact Bool.false_ne_true (z ▸ lm)
  have wr : w≤r := by
    by_contra! k
    have z := cv.2.2.2.2 r (cv.1.trans_lt xr) k
    exact Bool.false_ne_true (z ▸ rm)
  exact ⟨v,w,cv,lv,wr,actual_cell_length good i (ll.trans lv) (cv.1.trans_lt (xr.trans ra)) cv⟩

/-- Joint bound with native top coverage and all the B329 window
supplies. The descendant exclusion is on the same shared tape. -/
theorem top_typical_geometry {J : Type*} [Fintype J] (C : Config R)
    {H : ℕ} (H2 : 1<H) (a : ℤ) (w : J→ℤ) (N : J→ℕ) (S2 : 1<C.width)
    (rate : (C.rates (Fin.last R):ℝ)=1/(H:ℝ)) (rp : ∀ i,0<(C.rates i:ℝ))
    (runs : ∀ j,0<N j/(3*C.width)) :
    ENNReal.ofReal topCoverFloor -
      (∑ j,ENNReal.ofReal (1/(prefixFraction^2*((N j/(3*C.width):ℕ):ℝ)))) -
      descendantLoss R H ≤
      uniformLine ((topCover C H a \ ⋃ j,windowFailure C (w j) (N j)) \ descendantBad C.rates H a) := by
  exact (tsub_le_tsub (top_and_window_supply C H2 a w N S2 rate runs)
    (descendant_bad_probability C.rates H a rp)).trans le_measure_sdiff

/-- The normalized next/previous native marker lengths have exactly the
fixed depth ratio. This is the scale used for the child-count bound. -/
theorem native_length_ratio {H S R : ℕ} (S0 : 0<S) (SH : S≤H) (i : Fin R) :
    markerLength H S R i.succ / markerLength H S R i.castSucc =
      ((H:ℝ)/(S:ℝ))^((1:ℝ)/(R:ℝ)) := by
  have s : (0:ℝ)<S := by exact_mod_cast S0
  have h : (0:ℝ)<H := by exact_mod_cast S0.trans_le SH
  have r : (0:ℝ)<R := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
  let x : ℝ := (H:ℝ)/(S:ℝ)
  have xp : 0<x := div_pos h s
  let v : ℝ := (i.val:ℝ)/(R:ℝ)
  let w : ℝ := ((i.val:ℝ)+1)/(R:ℝ)
  have E : w-v=1/(R:ℝ) := by dsimp [w,v];ring
  have L : markerLength H S R i.succ = (S:ℝ)*x^w := by
    unfold markerLength
    simp [x,w,Fin.val_succ,Nat.cast_add]
  have M : markerLength H S R i.castSucc = (S:ℝ)*x^v := rfl
  rw [L,M,mul_div_mul_left _ _ s.ne',←Real.rpow_sub xp,E]

theorem native_cell_budget_size {H S R : ℕ} (S0 : 0<S) (SH : S≤H) (i : Fin (R+1)) :
    (cellBudget (actualThreshold S0 SH R i) H:ℝ) <
      4*Real.log (H:ℝ)*markerLength H S R i+1 := by
  have H1 : (1:ℝ)≤H := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (S0.trans_le SH).ne')
  have x := le_trans (show (0:ℝ)≤S by positivity) (markerLength_ge S0 SH i)
  change (⌈4*Real.log (H:ℝ)/(1/markerLength H S R i)⌉₊:ℝ)<_
  rw [div_div_eq_mul_div,div_one]
  exact Nat.ceil_lt_add_one (mul_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg H1)) x)

theorem native_offspring_budget_size {H S R : ℕ} (S0 : 0<S) (SH : S≤H) (i : Fin R) :
    (nextBudget (actualThreshold S0 SH R) H i:ℝ) <
      (4*Real.log (H:ℝ)*(((H:ℝ)/(S:ℝ))^((1:ℝ)/(R:ℝ)))+
        4*Real.log (H:ℝ)+1)/Real.log 2 +1 := by
  let ρ := actualThreshold S0 SH R i.castSucc
  let d := cellBudget (actualThreshold S0 SH R i.succ) H
  have H1 : (1:ℝ)≤H := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (S0.trans_le SH).ne')
  have log2 := Real.log_pos (show (1:ℝ)<2 by norm_num)
  have lg := Real.log_nonneg H1
  have dlt : (d:ℝ)<4*Real.log (H:ℝ)*markerLength H S R i.succ+1 :=
    native_cell_budget_size S0 SH i.succ
  have B : (d:ℝ)*(ρ:ℝ)≤
      4*Real.log (H:ℝ)*(((H:ℝ)/(S:ℝ))^((1:ℝ)/(R:ℝ)))+1 := by
    apply (mul_le_mul_of_nonneg_right dlt.le ρ.2.1).trans
    rw [add_mul,one_mul,show (ρ:ℝ)=1/markerLength H S R i.castSucc from rfl]
    have e : 4*Real.log (H:ℝ)*markerLength H S R i.succ*
        (1/markerLength H S R i.castSucc)=
        4*Real.log (H:ℝ)*(markerLength H S R i.succ/markerLength H S R i.castSucc) := by ring
    rw [e,native_length_ratio S0 SH i]
    exact add_le_add_right ρ.2.2 _
  change (⌈((d:ℝ)*(ρ:ℝ)+4*Real.log (H:ℝ))/Real.log 2⌉₊:ℝ)<_
  refine (Nat.ceil_lt_add_one ?_).trans_le (add_le_add_left (div_le_div_of_nonneg_right ?_ log2.le) _)
  · exact div_nonneg (add_nonneg (mul_nonneg (Nat.cast_nonneg d) ρ.2.1) (by positivity)) log2.le
  · linarith

end
end C186AY
