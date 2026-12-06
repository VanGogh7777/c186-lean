module
public import C186AM.RunDensity
public import C186AM.ActualRoot
public import C186AM.CutWidths

@[expose] public section


/-! The actual random top/bottom intersection. No independence between
top anchoring and bottom density or budget is used. -/
noncomputable section
open Classical Finset C186AL C186F
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option backward.isDefEq.respectTransparency false
namespace C186AM
variable {H S M : ℕ} {W : Type*} [Fintype W] [DecidableEq W]

def allBottom (S : ℕ) (z : StripWord H) : Finset (Strip H) :=
  univ.filter (fun i=>marker (H/S) (z i)=true)
def budgetFailure (S B : ℕ) (z : StripWord H) : ℝ :=
  if B<(allBottom S z).card then 1 else 0

theorem bottom_total_mean (hH:0<H) (hS:0<S) (dv:S∣H) :
    ex (actualBins (Strip H) H) (fun z=>((allBottom S z).card:ℝ))=(3*(H:ℝ))/(S:ℝ) := by
  have ee (z : StripWord H) : ((allBottom S z).card:ℝ)=∑ i,bitWeight (marker (H/S) (z i)) := by
    unfold allBottom
    simp only [bitWeight,←sum_filter,sum_const,nsmul_eq_mul,mul_one]
  simp_rw [ee,ex_sum]
  have h (i : Strip H) :
      ex (actualBins (Strip H) H) (fun z=>bitWeight (marker (H/S) (z i)))=1/(S:ℝ) := by
    let : Nonempty (Fin H) := ⟨⟨0,hH⟩⟩
    unfold actualBins
    rw [independent_marginal (fun (_ : Strip H)=>uniform (Fin H)) (fun _=>uniform_law) i (fun u : Fin H=>bitWeight (marker (H/S) u)),
      marker_bernoulli hH (Nat.div_le_self _ _) bitWeight,bottom_cutoff hS dv hH]
    norm_num [bitWeight]
  simp [h,sum_const,nsmul_eq_mul,Fintype.card_fin]
  ring

theorem budget_fail_bound (hH:0<H) (hS:0<S) (dv:S∣H) {B : ℕ} (hB:0<B) :
    ex (actualBins (Strip H) H) (budgetFailure S B)≤(3*(H:ℝ))/((S:ℝ)*B) := by
  have rb : (0:ℝ)<B:=by exact_mod_cast hB
  rw [div_mul_eq_div_div]
  apply (le_div_iff₀ rb).mpr
  rw [mul_comm _ (B:ℝ),←ex_mul,←bottom_total_mean hH hS dv]
  apply ex_mono (actual_bins_law hH)
  intro z
  by_cases q:B<(allBottom S z).card
  · simp only [budgetFailure,q,ite_true,mul_one]
    exact_mod_cast q.le
  · simp [budgetFailure,q]

def GeometryReady (B : ℕ) (R : W→Runs H S M) (z : StripWord H) : Prop :=
  topGood z ∧ (allBottom S z).card≤B ∧
    ∀ w,(M:ℝ)*baseChance S/2<runCount (R w) z
def geomWeight (B : ℕ) (R : W→Runs H S M) (z : StripWord H) : ℝ :=
  if GeometryReady B R z then 1 else 0

def geometryFloor (H S M K B : ℕ) : ℝ :=
  (1-1/(H:ℝ))^(3*H-2)-(3*(H:ℝ))/((S:ℝ)*B)-(K:ℝ)*(4/((M:ℝ)*baseChance S))

theorem actual_geometry_probability (hH:0<H) (hS:2≤S) (dv:S∣H) (hM:0<M)
    {B : ℕ} (hB:0<B) (R : W→Runs H S M) :
    geometryFloor H S M (Fintype.card W) B≤ex (actualBins (Strip H) H) (geomWeight B R) := by
  let f (w : W) (z : StripWord H) : ℝ := if runCount (R w) z≤(M:ℝ)*baseChance S/2 then 1 else 0
  let μ := actualBins (Strip H) H
  have w0 (w:W) (z : StripWord H) : 0≤f w z := by unfold f;split <;> norm_num
  have b0 (z : StripWord H) : 0≤budgetFailure S B z := by unfold budgetFailure;split <;> norm_num
  have h (z : StripWord H) :
      topWeight z≤geomWeight B R z+budgetFailure S B z+∑ w,f w z := by
    have e : 0≤∑ w,f w z := sum_nonneg (fun w _=>w0 w z)
    rw [top_shape]
    by_cases q:topGood z
    · rw [ite_eq_left q]
      by_cases a:GeometryReady B R z
      · unfold geomWeight
        rw [ite_eq_left a]
        linarith only [b0 z,e]
      · by_cases b:(allBottom S z).card≤B
        · have d : ∃ w,runCount (R w) z≤(M:ℝ)*baseChance S/2 := by
            by_contra x
            apply a
            exact ⟨q,b,fun w=>lt_of_not_ge (fun j=>x ⟨w,j⟩)⟩
          obtain ⟨w,c⟩:=d
          have l := single_le_sum (f:=fun w=>f w z) (fun w _=>w0 w z) (mem_univ w)
          have u : f w z=1 := by simp [f,c]
          rw [u] at l
          have n : geomWeight B R z=0 := by unfold geomWeight;rw [ite_eq_right a]
          linarith only [n,l,b0 z]
        · have n : geomWeight B R z=0 := by unfold geomWeight;rw [ite_eq_right a]
          have v : budgetFailure S B z=1 := by unfold budgetFailure;rw [ite_eq_left (lt_of_not_ge b)]
          linarith only [n,v,e]
    · have n : 0≤geomWeight B R z := by unfold geomWeight;split <;> norm_num
      rw [ite_eq_right q]
      linarith only [n,b0 z,e]
  have H1 := ex_mono (actual_bins_law hH) h
  simp only [ex_add,ex_sum,true_top_probability hH] at H1
  have H2 := budget_fail_bound hH (by omega : 0<S) dv hB
  have H3 : (∑ w,ex μ (f w))≤(Fintype.card W:ℝ)*(4/((M:ℝ)*baseChance S)) := by
    rw [←show (∑ _ : W,(4/((M:ℝ)*baseChance S)))=(Fintype.card W:ℝ)*(4/((M:ℝ)*baseChance S)) from
      by simp [sum_const,nsmul_eq_mul]]
    exact sum_le_sum (fun w _=>low_run_failure hH hS dv hM (R w))
  unfold geometryFloor
  linarith only [H1,H2,H3]

variable {B s : ℕ} {b η : ℝ}

theorem actual_ready_tree (hH:0<H) (hS:0<S) (dv:S∣H) (s0:0<s)
    (b0:0<b) (b1:b<1) (η0:0≤η) (p0:0≤1/(2:ℝ)^s) (p1:1/(2:ℝ)^s≤1)
    (R : W→Runs H S M) {z : StripWord H} (g : GeometryReady B R z) :
    ∃ a : Active (1/(2:ℝ)^s),
      (∃ l r : Strip H,∃ m : ℕ,l.val<H ∧ 2*H≤r.val ∧ l.val<r.val ∧
       marker 1 (z l)=true ∧ marker 1 (z r)=true ∧
       (∀ x : Strip H,l.val<x.val → x.val<r.val → marker 1 (z x)=false) ∧
       m+1=(insideStarts S z l r).card ∧
       a=evaluate p0 p1 b0 b1 η0 (depthOne s m (r.val-l.val) s0)) ∧
      (1/(2:ℝ)^s)*uniformRootFloor b η H B s≤a.lawFun a.oneWord := by
  obtain ⟨l,r,m,hl,hr,lr,tl,tr,gm,cm,la⟩ :=
    root_from_markers hH hS dv s0 b0 b1 η0 p0 p1 z g.1 g.2.1
  exact ⟨_,⟨l,r,m,hl,hr,lr,tl,tr,gm,cm,rfl⟩,la⟩

def acceptedAllOn (hH:0<H) (hS:0<S) (dv:S∣H) (s0:0<s)
    (b0:0<b) (b1:b<1) (η0:0≤η) (p0:0≤1/(2:ℝ)^s) (p1:1/(2:ℝ)^s≤1)
    (B : ℕ) (R : W→Runs H S M) (z : StripWord H) : ℝ :=
  if h : GeometryReady B R z then
    let a := Classical.choose (actual_ready_tree hH hS dv s0 b0 b1 η0 p0 p1 R h)
    a.lawFun a.oneWord
  else 0

theorem actual_random_root_mass (hH:0<H) (hS:2≤S) (dv:S∣H) (hM:0<M) (hB:0<B)
    (s0:0<s) (b0:0<b) (b1:b<1) (η0:0≤η)
    (p0:0≤1/(2:ℝ)^s) (p1:1/(2:ℝ)^s≤1) (R : W→Runs H S M) :
    ((1/(2:ℝ)^s)*uniformRootFloor b η H B s)*geometryFloor H S M (Fintype.card W) B≤
      ex (actualBins (Strip H) H) (acceptedAllOn hH (by omega : 0<S) dv s0 b0 b1 η0 p0 p1 B R) := by
  let p := (1/(2:ℝ)^s)*uniformRootFloor b η H B s
  have pnn : 0≤p := by unfold p uniformRootFloor;positivity
  have geom := actual_geometry_probability hH hS dv hM hB R
  refine (mul_le_mul_of_nonneg_left geom pnn).trans ?_
  rw [←ex_mul]
  apply ex_mono (actual_bins_law hH)
  intro z
  by_cases h : GeometryReady B R z
  · unfold geomWeight acceptedAllOn
    rw [ite_eq_left h,dite_eq_left h,mul_one]
    exact (Classical.choose_spec (actual_ready_tree hH (by omega : 0<S) dv s0 b0 b1 η0 p0 p1 R h)).2
  · unfold geomWeight acceptedAllOn
    rw [ite_eq_right h,dite_eq_right h,mul_zero]

end C186AM
