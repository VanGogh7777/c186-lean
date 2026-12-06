/- SPDX-License-Identifier: Apache-2.0 -/
module
public import C186AG.ContactRows
public import C186AG.Primary
public import Mathlib.Data.Nat.Choose.Sum

@[expose] public section
namespace C186AG.Width
open Finset C186F
variable (p : Width)
noncomputable def row (δ t s : ℝ) (i : ℕ) := flat p.n i+δ*p.spread (p.coords t s) i
theorem pair_stock {δ : ℝ} (hd : 0<δ) (p0 m d : ℝ) :
    (0≤p0+δ*((-m-d)/2) ∧ 0≤p0+δ*((-m+d)/2)) ↔ m+|d|≤2*p0/δ := by
  rw [le_div_iff₀ hd]; rcases le_total 0 d with h|h
  · rw [abs_of_nonneg h]; constructor
    · intro e; linarith only [e.1]
    · intro e; constructor <;> nlinarith only [e,mul_nonneg hd.le h]
  · rw [abs_of_nonpos h]; constructor
    · intro e; linarith only [e.2]
    · intro e; constructor <;> nlinarith only [e,mul_nonpos_of_nonneg_of_nonpos hd.le h]
theorem flat_near : flat p.n (p.site 7)=flat p.n 1 := by
  have h : p.site 7 = p.n-1 := by simp [site,n,R]; omega
  unfold flat; rw [h,Nat.choose_symm (show 1≤p.n by dsimp [n,R]; omega)]
theorem stock_criterion {δ t s : ℝ} (hd : 0<δ) :
    (0≤p.row δ t s (p.site 1) ∧ 0≤p.row δ t s (p.site 7)) ↔
    p.massR t+p.C*|s|≤p.stock/δ := by
  unfold row stock; rw [p.spread_site,p.spread_site,p.flat_near]
  change (0≤flat p.n 1+δ*((-p.massR t-p.C*s)/2) ∧ 0≤flat p.n 1+δ*((-p.massR t+p.C*s)/2)) ↔ _
  rw [pair_stock hd,abs_mul,abs_of_pos p.ratios_pos.2.2]
  rfl
theorem signs_l1 {F : V} (H : Signs F) :
    (∑ a, |F a|)=2*(sm F 0 8+sm F 2 6+sm F 3 5) - ∑ a, F a := by
  rcases H with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩
  simp [Fin.sum_univ_succ,sm,abs_of_nonneg h0,abs_of_nonpos h1,abs_of_nonneg h2,
    abs_of_nonneg h3,abs_of_nonpos h4,abs_of_nonneg h5,abs_of_nonneg h6,abs_of_nonpos h7,abs_of_nonneg h8]; ring
theorem row_l1 {δ t s b : ℝ} (hd : 0≤δ) (H : p.Face b t s) : countTV p.n (p.row δ t s) (flat p.n)=δ := by
  unfold countTV row; simp_rw [add_sub_cancel_left,abs_mul,abs_of_nonneg hd,←mul_sum]
  rw [p.spread_abs,signs_l1 (p.coord_signs H)]
  have hz := p.coords_match t s 0 (by decide); simp at hz
  rw [hz]; simp [coords,sm]; ring
theorem row_factorials (δ t s : ℝ) (l : ℕ) (hl : l≤5) :
    factorialMoment p.n (p.row δ t s) l=factorialMoment p.n (flat p.n) l := by
  have e := (factorial_iff_centered p.n (p.spread (p.coords t s)) p.R' 5).mpr
    (by intro k hk; rw [p.spread_moment]; exact p.coords_match t s k hk) l hl
  calc _ = factorialMoment p.n (flat p.n) l + δ*factorialMoment p.n (p.spread (p.coords t s)) l := by
             unfold factorialMoment row; rw [mul_sum,←sum_add_distrib]; apply sum_congr rfl; intro i _; ring
       _ = _ := by rw [e]; ring
theorem row_nonneg {δ t s : ℝ} (hd : 0<δ) (H : p.Face (p.stock/δ) t s) (i : ℕ) : 0≤p.row δ t s i := by
  have hb := p.stock_feasible.mp ⟨t,s,H⟩
  have hcap : δ≤p.cap := (le_div_iff₀ p.weights.2.1).mpr (by linarith only [(le_div_iff₀ hd).mp hb])
  have e := p.coord_signs H
  rcases e with ⟨a0,a1,a2,a3,a4,a5,a6,a7,a8⟩
  have hf (j : ℕ) : 0≤flat p.n j := by unfold flat; positivity
  have good (a : Fin 9) (h : 0≤p.coords t s a) : 0≤p.row δ t s (p.site a) := by
    unfold row; rw [p.spread_site]; exact add_nonneg (hf _) (mul_nonneg hd.le h)
  have near := (p.stock_criterion hd).mpr H.stockR
  by_cases has : ∃ a, p.site a=i
  · obtain ⟨a,rfl⟩ := has
    fin_cases a
    · exact good _ a0
    · exact near.1
    · exact good _ a2
    · exact good _ a3
    · unfold row; rw [p.spread_site]; change 0≤flat p.n p.R+δ*(p.massR t-1)
      have hR : 0≤p.massR t := add_nonneg p.weights.2.1.le (mul_nonneg p.hpos.le H.nonneg)
      nlinarith [mul_nonneg hd.le hR,p.center_room]
    · exact good _ a5
    · exact good _ a6
    · exact near.2
    · exact good _ a8
  · push_neg at has; unfold row; rw [p.spread_out has]; simpa using hf i
theorem row_law {δ t s : ℝ} (hd : 0<δ) (H : p.Face (p.stock/δ) t s) : reduced p.n 5 δ (p.row δ t s) := by
  refine ⟨⟨fun i _ => p.row_nonneg hd H i,?_⟩,p.row_factorials δ t s,(p.row_l1 hd.le H).le⟩
  have h := p.row_factorials δ t s 0 (by decide)
  simp only [factorialMoment,Nat.choose_zero_right,Nat.cast_one,mul_one] at h
  rw [h]; unfold flat; simp only [div_eq_mul_inv,←sum_mul,←Nat.cast_sum,Nat.sum_range_choose,Nat.cast_pow,Nat.cast_ofNat]
  field_simp
theorem row_end (δ t s : ℝ) : p.row δ t s 0+p.row δ t s p.n=2/(2:ℝ)^p.n+p.c*δ := by
  have a := p.spread_site (p.coords t s) 0; have b := p.spread_site (p.coords t s) 8
  change p.spread _ 0=_ at a; change p.spread _ p.n=_ at b
  unfold row; rw [a,b]; simp [flat,coords]; ring
theorem realize_face {δ t s : ℝ} (hd : 0<δ) (H : p.Face (p.stock/δ) t s) :
    ∃ q : Cube p.n → ℝ, admissible p.n 5 δ q ∧ p.pure q=2/(2:ℝ)^p.n+p.c*δ ∧
      wordTV q (uniform p.n)=δ ∧ ∀ i ≤ p.n, push q i=p.row δ t s i := by
  let P := p.row δ t s; refine ⟨lift P,lift_feasible (p.row_law hd H),?_,?_,fun i hi => push_lift _ hi⟩
  · rw [p.pure_push,push_lift _ (Nat.zero_le _),push_lift _ le_rfl]; exact p.row_end _ _ _
  · unfold wordTV; rw [←flat_is_uniform,lift_tv]; exact p.row_l1 hd.le H
end C186AG.Width
