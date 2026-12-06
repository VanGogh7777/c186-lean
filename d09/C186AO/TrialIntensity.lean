module
public import C186AO.TailBatches
public import C186L.ExpectedLower
public import C186Q.Product

@[expose] public section


/-! A quantitatively nonzero completed-mode probability in one actual
guarded box, without identifying the full trial probability with a
single fall attempt. -/
noncomputable section
open Classical Finset C186AL C186AJ C186F C186B
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option backward.isDefEq.respectTransparency false
namespace C186AO

theorem gain_list (a b : ℝ) {B : ℕ} (x : Fin B→Bool) :
    gainWord a b x = (List.ofFn x).map (gain a b) := by
  rw [List.map_ofFn]
  rfl

theorem fixed_split_completed {B n m : ℕ} (n0:0<n) (m0:0<m) (fit:n+m+2≤B)
    (a b s : ℝ) (x : Fin B→Bool)
    (h : C186L.success (gain a b) (List.ofFn x) 1 n m s) :
    Completed a b s x := by
  refine ⟨1,n,n+m,by omega,by omega,by omega,by omega,?_⟩
  have eq : n+1-1=n := by omega
  have eq' : n+m-n=m := by omega
  rw [eq,eq',gain_list,←List.map_drop,←List.map_take,←List.map_drop,←List.map_take]
  have h' : 1+n=n+1 := by omega
  simpa only [C186L.success,C186L.chunk,C186L.total,h'] using h

theorem completed_trial_fixed_split {γ a b s : ℝ} (γ0:0≤γ) (γ1:γ≤1) {B n m : ℕ}
    (n0:0<n) (m0:0<m) (fit:n+m+2≤B) :
    C186L.pLeft (weight γ false) (gain a b) n s*
      C186L.pRight (weight γ false) (gain a b) m s≤trialProb γ a b s B := by
  let p := C186AK.kernel γ (fun _ : Fin B=>false)
  let A : Set (Fin B→Bool) := {x | C186L.success (gain a b) (List.ofFn x) 1 n m s}
  have eq : C186AL.event p A=C186L.pLeft (weight γ false) (gain a b) n s*
      C186L.pRight (weight γ false) (gain a b) m s := by
    rw [←C186L.pair_law _ _ (site_law γ0 γ1 false) 1 n m B s (by omega),C186Q.iid_vector]
    unfold C186AL.event ex p C186AK.kernel
    apply sum_congr rfl
    intro w _
    dsimp only
    by_cases h:C186L.success (gain a b) (List.ofFn w) 1 n m s
    · have z : w∈A := h
      rw [ite_eq_left z,ite_eq_left h]
    · have z : w∉A := h
      rw [ite_eq_right z,ite_eq_right h]
  rw [←eq]
  exact event_mono (physical_channel_law γ0 γ1 _) (fun x h=>fixed_split_completed n0 m0 fit a b s x h)

theorem trial_probability_unit {γ a b s : ℝ} (γ0:0≤γ) (γ1:γ≤1) (B:ℕ) :
    0≤trialProb γ a b s B ∧ trialProb γ a b s B≤1 := by
  let p := C186AK.kernel γ (fun _ : Fin B=>false)
  have hp := physical_channel_law γ0 γ1 (fun _ : Fin B=>false)
  change 0≤C186AL.event p {x | Completed a b s x} ∧ C186AL.event p {x | Completed a b s x}≤1
  refine ⟨event_nonneg hp _,?_⟩
  have c := complement_event hp {x | Completed a b s x}
  have h0 := event_nonneg hp ({x | Completed a b s x}ᶜ)
  linarith only [c,h0]

theorem exponential_batch_lower {q : ℝ} (q0:0≤q) (q1:q≤1) (m r : ℕ) :
    (1-Real.exp (-q*(m:ℝ)))^r≤(1-(1-q)^m)^r := by
  have h : 1-q≤Real.exp (-q) := by simpa only [sub_eq_add_neg,add_comm] using Real.add_one_le_exp (-q)
  have e : (1-q)^m≤Real.exp (-q*(m:ℝ)) := by
    rw [mul_comm,Real.exp_nat_mul]
    exact pow_le_pow_left₀ (sub_nonneg.mpr q1) h m
  apply pow_le_pow_left₀
  · apply sub_nonneg.mpr
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr q0) (Nat.cast_nonneg m))
  · linarith only [e]

theorem physical_crowding_from_intensity {N B r m : ℕ} (Q : GuardedBoxes (Fin r×Fin m) N B)
    {γ a b t : ℝ} (γ0:0≤γ) (γ1:γ≤1) (y : Fin N→Bool)
    (pure : ∀ j k,localWord Q y j k=false) :
    (1-Real.exp (-(trialProb γ a b (t+1) B)*(m:ℝ)))^r≤
      C186AL.event (C186AK.kernel γ y) {x | r≤countLow a b (Real.exp (-t)) x} := by
  have q := trial_probability_unit (a:=a) (b:=b) (s:=t+1) γ0 γ1 B
  have e := pure_rank_lower (a:=a) (b:=b) γ0 γ1 (Real.exp_pos (-t)).le (threshold_margin t) Q y pure
  simp only [Fintype.card_fin] at e
  exact (exponential_batch_lower q.1 q.2 m r).trans e

end C186AO
