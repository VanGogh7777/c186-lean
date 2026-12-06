/- SPDX-License-Identifier: Apache-2.0 -/
module
public import C186AG.Face
public import C186AG.Sites
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.IntervalCases

@[expose] public section
namespace C186AG.Width
open Finset
variable (p : Width)
abbrev V := Fin 9 → ℝ
abbrev sm (F : V) (a b : Fin 9) := F a+F b
abbrev df (F : V) (a b : Fin 9) := F a-F b
noncomputable def coords (t s : ℝ) : V :=
  ![(p.c+s)/((2:ℕ):ℝ),(-p.massR t-p.C*s)/((2:ℕ):ℝ),(t+p.B*s)/((2:ℕ):ℝ),(1-p.c-t-p.A*s)/((2:ℕ):ℝ),p.massR t-1,
    (1-p.c-t+p.A*s)/((2:ℕ):ℝ),(t-p.B*s)/((2:ℕ):ℝ),(-p.massR t+p.C*s)/((2:ℕ):ℝ),(p.c-s)/((2:ℕ):ℝ)]
def Matched (F : V) := ∀ l ≤ 5, ∑ a, F a*(p.shift a)^l=0
theorem matched_algebra (F : V) : p.Matched F ↔
    sm F 3 5+sm F 2 6+sm F 1 7+sm F 0 8+F 4=0 ∧
    p.Odd (p.J*df F 3 5) (p.K*df F 2 6) (p.r'*df F 1 7) (p.R'*df F 0 8) ∧
    sm F 3 5*p.u+sm F 2 6*p.v+sm F 1 7*p.w+sm F 0 8*p.z=0 ∧
    sm F 3 5*p.u^2+sm F 2 6*p.v^2+sm F 1 7*p.w^2+sm F 0 8*p.z^2=0 := by
  unfold Odd; simp only [←p.real_pell]; constructor
  · intro H
    have e0:=H 0 (by decide); have e1:=H 1 (by decide); have e2:=H 2 (by decide)
    have e3:=H 3 (by decide); have e4:=H 4 (by decide); have e5:=H 5 (by decide)
    simp [Fin.sum_univ_succ,shift] at e0 e1 e2 e3 e4 e5
    simp only [sm,df,u,v,z]; refine ⟨?_,⟨?_,?_,?_⟩,?_,?_⟩
    · linear_combination e0
    · linear_combination -e1
    · linear_combination -e3
    · linear_combination -e5
    · linear_combination e2
    · linear_combination e4
  · rintro ⟨e0,⟨e1,e3,e5⟩,e2,e4⟩ l hl
    simp only [sm,df,u,v,z] at *
    interval_cases l <;> simp [Fin.sum_univ_succ,shift]
    · linear_combination e0
    · linear_combination -e1
    · linear_combination e2
    · linear_combination -e3
    · linear_combination e4
    · linear_combination -e5
theorem coords_match (t s : ℝ) : p.Matched (p.coords t s) := by
  rw [p.matched_algebra]
  have er := (p.even_kernel (1-p.c-t) t (-p.massR t)).mpr ⟨rfl,rfl⟩
  have od := (p.odd_kernel (-p.A*s) (p.B*s) (-p.C*s) s).mpr ⟨rfl,rfl,rfl⟩
  have e4 := p.even_fourth t
  simp [sm,df,coords]
  unfold Odd at *
  obtain ⟨e1,e3,e5⟩ := od; refine ⟨by ring,⟨?_,?_,?_⟩,?_,?_⟩
  · linear_combination e1
  · linear_combination e3
  · linear_combination e5
  · linear_combination er.2
  · linear_combination e4
theorem kernel_complete {F : V} (hm : p.Matched F) (endp : sm F 0 8=p.c)
    (pos : sm F 0 8+sm F 2 6+sm F 3 5=1) : F=p.coords (sm F 2 6) (df F 0 8) := by
  obtain ⟨h0,ho,h2,h4⟩ := (p.matched_algebra F).mp hm
  rw [endp] at h2
  obtain ⟨em,er⟩ := (p.even_kernel _ _ _).mp ⟨by linarith,h2⟩
  obtain ⟨ej,ek,ed⟩ := (p.odd_kernel _ _ _ _).mp ho
  simp only [sm,df] at *
  funext a; fin_cases a <;> simp [coords,sm,df] <;> linarith
def Signs (F : V) : Prop := 0≤F 0 ∧ F 1≤0 ∧ 0≤F 2 ∧ 0≤F 3 ∧ F 4≤0 ∧ 0≤F 5 ∧ 0≤F 6 ∧ F 7≤0 ∧ 0≤F 8
theorem massR_lt {t : ℝ} (ht : t≤1-p.c) : p.massR t < 1 := by
  have h0 := p.even_balance.1
  obtain ⟨hu,huv,hvw,hwz⟩ := p.four_order
  have wpos := (hu.trans huv).trans hvw
  have hv := hu.trans huv
  have h1 := (sub_pos.mpr (huv.trans (hvw.trans hwz))).ne'
  have h2 := (sub_pos.mpr (hvw.trans hwz)).ne'
  have e : p.massR (1-p.c) = U8X.rho p.v p.u p.z := by
    unfold massR h rho c U8X.tau U8X.rho U8X.cert
    rw [add_comm p.v p.u]; field_simp [wpos.ne']; ring
  have e' := (U8X.weights_interior hv hu (by rw [add_comm]; exact hwz : p.v+p.u<p.z)).2.2
  rw [←e] at e'; unfold massR at *; linarith [mul_le_mul_of_nonneg_left ht p.hpos.le]
theorem pair_pos (m d : ℝ) : (0≤(m+d)/2 ∧ 0≤(m-d)/2) ↔ |d|≤m := by
  rw [abs_le]; constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith
theorem coord_signs {b t s : ℝ} (H : p.Face b t s) : Signs (p.coords t s) := by
  obtain ⟨a,b',c⟩ := p.ratios_pos
  have hp (u : ℝ) (hu : 0≤u) : |u*s|=u*|s| := by rw [abs_mul,abs_of_nonneg hu]
  have hs := (pair_pos p.c s).mpr H.endpt
  have ht := (pair_pos t (p.B*s)).mpr (by rw [hp _ b'.le]; exact H.rise)
  have hj := (pair_pos (1-p.c-t) (p.A*s)).mpr (by rw [hp _ a.le]; exact H.down)
  have hr := (pair_pos (p.massR t) (p.C*s)).mpr (by rw [hp _ c.le]; exact H.donor)
  have he := p.massR_lt (show t≤1-p.c by linarith [H.down,mul_nonneg a.le (abs_nonneg s)])
  simp [Signs,coords]; exact ⟨hs.1,by linarith [hr.1],ht.1,hj.2,by linarith,hj.1,ht.2,by linarith [hr.2],hs.2⟩
end C186AG.Width
