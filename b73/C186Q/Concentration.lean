/- SPDX-License-Identifier: Apache-2.0 -/
module
public import C186Q.Product
public import C186Q.Moment
public import Mathlib.Analysis.PSeries
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

@[expose] public section

noncomputable section
namespace C186Q
open C186B C186F Filter MeasureTheory
open scoped ENNReal Topology
variable {A : Type*} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]

/-- Complete convergence for unit-oscillation triangular arrays of cylinder
statistics. The same infinite trajectory supplies the observations at all n. -/
theorem tail_fourth {P : A→ℝ} (hP : law P) (n : ℕ) (hn : 0<n)
    (F : List A→ℝ) (ho : Osc F) {ε : ℝ} (he : 0<ε) :
    seqLaw hP {ω | ε ≤ |(F (List.ofFn (word (n:=n) ω))-iid P n F)/(n:ℝ)|} ≤
      ENNReal.ofReal ((100/ε^4)*(1/(n:ℝ)^2)) := by
  classical
  let m := iid P n F
  let B := fun cs => ε ≤ |(F cs-m)/(n:ℝ)|
  let c := (ε*(n:ℝ))^4
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  have hc : 0<c := by dsimp [c]; positivity
  apply (cylinder_event hP n B).trans
  apply ENNReal.ofReal_le_ofReal
  have H := iid_mono P hP.1 n (fun cs=>c*(if B cs then 1 else 0))
    (fun cs=>(F cs-m)^4) (fun cs _=>by
      by_cases b : B cs
      · rw [ite_eq_left b,mul_one]
        change ε ≤ |(F cs-m)/(n:ℝ)| at b
        rw [abs_div,abs_of_pos hn'] at b
        have hh := pow_le_pow_left₀ (mul_nonneg he.le hn'.le) ((le_div_iff₀ hn').mp b) 4
        simpa only [c,show (4:ℕ)=2*2 by rfl,pow_mul,sq_abs] using hh
      · simp only [ite_eq_right b,mul_zero]; positivity)
  rw [iid_smul] at H
  have J := iid_fourth hP n F ho 0
  simp only [zero_add,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow] at J
  rw [mul_comm c] at H
  apply ((le_div_iff₀ hc).mpr (H.trans J)).trans
  apply le_of_eq; dsimp [c]; field_simp; ring

theorem iid_ae_centered {P : A→ℝ} (hP : law P) (F : ℕ→List A→ℝ) (ho : ∀n,Osc (F n)) :
    ∀ᵐ ω ∂seqLaw hP, Tendsto
      (fun n:ℕ => (F n (List.ofFn (word (n:=n) ω))-iid P n (F n))/(n:ℝ)) atTop (𝓝 0) := by
  let X := fun (n:ℕ) (ω:ℕ→A) => (F n (List.ofFn (word (n:=n) ω))-iid P n (F n))/(n:ℝ)
  have good (ε : ℝ) (he : 0<ε) : ∀ᵐ ω ∂seqLaw hP, ∀ᶠ n:ℕ in atTop, |X n ω|<ε := by
    let S := fun n:ℕ => {ω | ε ≤ |X n ω|}
    have sm : Summable (fun n:ℕ=>(100/ε^4)*(1/(n:ℝ)^2)) :=
      (Real.summable_one_div_nat_pow.mpr (by decide : 1<2)).mul_left _
    have H : ∀n,seqLaw hP (S n)≤ENNReal.ofReal ((100/ε^4)*(1/(n:ℝ)^2)) := by
      intro n; cases n with
      | zero =>
        have e : S 0=∅ := by ext ω; simp [S,X,he.not_ge]
        simp [e]
      | succ n => exact tail_fourth hP _ (by omega) _ (ho _) he
    have ae := ae_eventually_notMem (s:=S)
      (ne_top_of_le_ne_top sm.tsum_ofReal_ne_top (ENNReal.tsum_le_tsum H))
    filter_upwards [ae] with ω hh
    exact hh.mono fun n h=>lt_of_not_ge h
  have all := (ae_all_iff.mpr (fun k:ℕ=>good (1/((k:ℝ)+1)) (by positivity)))
  filter_upwards [all] with ω hh
  apply Metric.tendsto_nhds.mpr; intro ε he
  obtain ⟨k,hk⟩ := exists_nat_one_div_lt he
  filter_upwards [hh k] with n hn
  simpa only [X,Real.dist_eq,sub_zero] using hn.trans hk
end C186Q
