/- SPDX-License-Identifier: Apache-2.0 -/
module
public import C186AG.Grid
public import Mathlib.Order.Fin.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases

@[expose] public section
namespace C186AG.Width
open Finset
variable (p : Width)
def site : Fin 9 → ℕ := ![0,1,p.R-(p.j+1),p.R-p.j,p.R,p.R+p.j,p.R+(p.j+1),p.R+p.r,p.n]
noncomputable def shift : Fin 9 → ℝ := ![-p.R',-p.r',-p.K,-p.J,0,p.J,p.K,p.r',p.R']
theorem site_inj : Function.Injective p.site := by
  apply StrictMono.injective; apply Fin.strictMono_iff_lt_succ.mpr
  intro i; have hr := p.radii; have hj := p.hj
  fin_cases i <;> simp [site,n,R] <;> omega
theorem site_bound (i : Fin 9) : p.site i≤p.n := by
  have hr := p.radii; have hj := p.hj
  fin_cases i <;> simp [site,n,R] <;> omega
theorem site_shift (i : Fin 9) : (p.site i:ℝ)-p.R'=p.shift i := by
  have hr := p.radii; have hj := p.hj
  have h1 : p.j+1 ≤ p.R := by dsimp [R]; omega
  have h2 : p.j ≤ p.R := by omega
  fin_cases i <;> simp [site,shift,Nat.cast_sub (show p.j≤p.r by omega),Nat.cast_sub h1,Nat.cast_sub h2,n,R,R',J,K,r'] <;> ring
noncomputable def spread (F : Fin 9 → ℝ) (i : ℕ) := ∑ a, if p.site a=i then F a else 0
theorem spread_site (F : Fin 9 → ℝ) (a : Fin 9) : p.spread F (p.site a)=F a := by
  simp [spread,p.site_inj.eq_iff]
theorem spread_out {i : ℕ} (h : ∀ a, p.site a≠i) (F : Fin 9 → ℝ) : p.spread F i=0 := by
  simp [spread,h]
theorem spread_int (F : Fin 9 → ℝ) (f : ℕ → ℝ) :
    avg p.n (p.spread F) f = ∑ a, F a*f (p.site a) := by
  unfold avg spread; simp_rw [sum_mul]; rw [sum_comm]; apply sum_congr rfl; intro a _
  simp_rw [ite_mul,zero_mul]
  simp [(show p.site a < p.n+1 by have := p.site_bound a; omega)]
theorem spread_abs (F : Fin 9 → ℝ) :
    (∑ i ∈ range (p.n+1), |p.spread F i|) = ∑ a, |F a| := by
  have eq (i : ℕ) : |p.spread F i|=p.spread (fun a => |F a|) i := by
    by_cases H : ∃ a, p.site a=i
    · obtain ⟨a,rfl⟩ := H; rw [p.spread_site,p.spread_site]
    · push_neg at H; rw [p.spread_out H,p.spread_out H,abs_zero]
  simpa [avg,←eq] using p.spread_int (fun a => |F a|) (fun _ => 1)
theorem spread_moment (F : Fin 9 → ℝ) (l : ℕ) :
    avg p.n (p.spread F) (fun i => ((i:ℝ)-p.R')^l)= ∑ a, F a*(p.shift a)^l := by
  rw [p.spread_int]; simp_rw [p.site_shift]
theorem complete_sites {d : ℕ → ℝ} (H : ∀ i ≤ p.n, d i≠0 →
    p.rad i=p.j ∨ p.rad i=p.j+1 ∨ p.rad i=p.R ∨ p.rad i=0 ∨ p.rad i=p.r)
    {i : ℕ} (hi : i≤p.n) : d i=p.spread (fun a => d (p.site a)) i := by
  by_cases hh : ∃ a, p.site a=i
  · obtain ⟨a,rfl⟩ := hh; rw [p.spread_site]
  · push_neg at hh; rw [p.spread_out hh]; by_contra hn
    have e := H i hi hn
    have h0 := hh 0; have h1 := hh 1; have h2 := hh 2; have h3 := hh 3
    have h4 := hh 4; have h5 := hh 5; have h6 := hh 6; have h7 := hh 7; have h8 := hh 8
    simp [site] at h0 h1 h2 h3 h4 h5 h6 h7 h8
    dsimp [rad,n,R] at *; omega
end C186AG.Width
