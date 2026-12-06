/- SPDX-License-Identifier: Apache-2.0 -/
module
public import C186AG.Realize

@[expose] public section
namespace C186AG.Width
open Finset C186F
variable (p : Width)
theorem signs_of_contacts {d : ℕ → ℝ} (H : p.Contacts d) : Signs (fun a => d (p.site a)) := by
  have hj := p.hj; have hr := p.radii
  have pos (a : Fin 9) (h : p.rad (p.site a)≠0 ∧ p.rad (p.site a)≠p.r) : 0≤d (p.site a) := by
    by_contra! nn; rcases (H _ (p.site_bound a)).2 nn with e|e
    · exact h.1 e
    · exact h.2 e
  have neg (a : Fin 9) (h : p.rad (p.site a)≠p.j ∧ p.rad (p.site a)≠p.j+1 ∧ p.rad (p.site a)≠p.R) :
      d (p.site a)≤0 := by
    by_contra! nn; rcases (H _ (p.site_bound a)).1 nn with e|e|e
    · exact h.1 e
    · exact h.2.1 e
    · exact h.2.2 e
  refine ⟨pos 0 ?_,neg 1 ?_,pos 2 ?_,pos 3 ?_,neg 4 ?_,pos 5 ?_,pos 6 ?_,neg 7 ?_,pos 8 ?_⟩ <;>
    simp [site,rad,n,R] <;> omega
theorem signs_to_face {δ t s : ℝ} (hd : 0<δ) (hg : Signs (p.coords t s))
    (h1 : 0≤p.row δ t s (p.site 1)) (h7 : 0≤p.row δ t s (p.site 7)) : p.Face (p.stock/δ) t s := by
  obtain ⟨x0,x1,x2,x3,x4,x5,x6,x7,x8⟩ := hg
  simp [coords] at x0 x1 x2 x3 x4 x5 x6 x7 x8
  obtain ⟨hA,hB,hC⟩ := p.ratios_pos
  have ee := (pair_pos p.c s).mp ⟨x0,x8⟩
  have ej := (pair_pos (1-p.c-t) (p.A*s)).mp ⟨x5,x3⟩
  have ek := (pair_pos t (p.B*s)).mp ⟨x2,x6⟩
  have er := (pair_pos (p.massR t) (p.C*s)).mp ⟨by linarith,by linarith⟩
  simp only [abs_mul,abs_of_pos hA,abs_of_pos hB,abs_of_pos hC] at ej ek er
  exact ⟨(mul_nonneg hB.le (abs_nonneg s)).trans ek,ej,ek,er,ee,(p.stock_criterion hd).mp ⟨h1,h7⟩⟩
theorem global_face {δ : ℝ} {q : Cube p.n → ℝ} (hd : 0<δ) (HQ : admissible p.n 5 δ q) :
    p.pure q=2/(2:ℝ)^p.n+p.c*δ ↔ ∃ t s, p.Face (p.stock/δ) t s ∧
      ∀ i ≤ p.n, push q i=p.row δ t s i := by
  constructor
  · intro he
    let P := push q
    let d := fun i => p.edit P i/δ
    let F := fun a => d (p.site a)
    obtain ⟨htv,hcon⟩ := (p.equality_iff HQ).mp he
    have scaled (i : ℕ) : δ*d i = p.edit P i := by dsimp [d]; field_simp
    have H : p.Contacts d := by
      intro i hi; obtain ⟨a,b⟩ := hcon i hi
      exact ⟨fun h => a ((scaled i) ▸ mul_pos hd h),fun h => b ((scaled i) ▸ mul_neg_of_pos_of_neg hd h)⟩
    have Hs := p.signs_of_contacts H
    have E : ∀ i ≤ p.n, d i=p.spread F i := by
      apply fun i hi => p.complete_sites (d:=d) ?_ hi
      intro k hk hn; rcases lt_or_gt_of_ne hn with h|h
      · exact Or.inr (Or.inr (Or.inr ((H k hk).2 h)))
      · rcases (H k hk).1 h with e|e|e
        · exact Or.inl e
        · exact Or.inr (Or.inl e)
        · exact Or.inr (Or.inr (Or.inl e))
    have red := push_feasible HQ
    have hm : p.Matched F := by
      intro l hl; rw [←p.spread_moment]; unfold avg
      calc _ = ∑ i ∈ range (p.n+1), d i*((i:ℝ)-p.R')^l := by
              apply sum_congr rfl; intro i hi; rw [E i (by have := mem_range.mp hi; omega)]
           _ = (avg p.n (p.edit P) (fun i => ((i:ℝ)-p.R')^l))*δ⁻¹ := by
              unfold avg d; rw [sum_mul]; apply sum_congr rfl; intro i _; ring
           _ = _ := by have z : avg p.n (p.edit P) (fun i => ((i:ℝ)-p.R')^l)=0 := centered_edit red _ l hl; rw [z,zero_mul]
    have l1 : ∑ a, |F a|=2 := by
      rw [←p.spread_abs]
      have u : (∑ i ∈ range (p.n+1), |p.spread F i|) =
          (∑ i ∈ range (p.n+1), |p.edit P i|)/δ := by
        rw [div_eq_mul_inv,sum_mul]; apply sum_congr rfl; intro i hi
        rw [←E i (by have := mem_range.mp hi; omega)]; dsimp [d]; rw [abs_div,abs_of_pos hd,div_eq_mul_inv]
      rw [u,div_eq_iff hd.ne']; change (∑ i ∈ range (p.n+1), |p.edit P i|)/2=δ at htv; linarith
    have hz := hm 0 (by decide); simp at hz
    have sumpos : sm F 0 8+sm F 2 6+sm F 3 5=1 := by
      have e := signs_l1 Hs; change (∑ a, |F a|)=_ at e; rw [l1,hz] at e; linarith
    have endpoint_sum : sm F 0 8=p.c := by
      change d 0+d p.n=p.c
      have ee : p.edit P 0+p.edit P p.n=p.c*δ := by
        rw [←p.payoff_ends,p.gain_edit]
        rw [p.pure_push] at he; dsimp [P]; linarith
      apply (mul_left_cancel₀ hd.ne'); rw [mul_add,scaled,scaled,ee,mul_comm]
    let t := sm F 2 6; let s := df F 0 8
    have vec : F=p.coords t s := p.kernel_complete hm endpoint_sum sumpos
    have eqr : ∀ i ≤ p.n, P i=p.row δ t s i := by
      intro i hi; unfold row; rw [←vec,←E _ hi,scaled,edit]; ring
    have hsign : Signs F := Hs
    refine ⟨t,s,p.signs_to_face hd (vec ▸ hsign) ?_ ?_,eqr⟩ <;>
      rw [←eqr _ (p.site_bound _)] <;> exact red.1.1 _ (p.site_bound _)
  · rintro ⟨t,s,_,hh⟩; rw [p.pure_push,hh 0 (Nat.zero_le _),hh p.n le_rfl,p.row_end]
theorem saturation_iff_cap {δ : ℝ} (hd : 0<δ) :
    (∃ q : Cube p.n → ℝ, admissible p.n 5 δ q ∧ p.pure q=2/(2:ℝ)^p.n+p.c*δ) ↔ δ≤p.cap := by
  constructor
  · rintro ⟨q,H,h⟩; obtain ⟨t,s,hs,_⟩ := (p.global_face hd H).mp h
    have e := (le_div_iff₀ hd).mp (p.stock_feasible.mp ⟨t,s,hs⟩)
    exact (le_div_iff₀ p.weights.2.1).mpr (by linarith)
  · intro hc; have hb : p.rho≤p.stock/δ := (le_div_iff₀ hd).mpr (by linarith only [(le_div_iff₀ p.weights.2.1).mp hc])
    obtain ⟨t,s,hs⟩ := p.stock_feasible.mpr hb
    obtain ⟨q,H,h,_⟩ := p.realize_face hd hs
    exact ⟨q,H,h⟩
theorem strict_above_cap {δ : ℝ} {q : Cube p.n → ℝ} (hd : p.cap<δ) (H : admissible p.n 5 δ q) :
    p.pure q<2/(2:ℝ)^p.n+p.c*δ := by
  apply lt_of_le_of_ne (p.word_bound H); intro eq
  exact hd.not_ge ((p.saturation_iff_cap (p.cap_pos.trans hd)).mp ⟨q,H,eq⟩)
end C186AG.Width
