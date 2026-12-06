/- SPDX-License-Identifier: Apache-2.0 -/
module
public import C186F.RootTests
public import C186B.Prefix
public import Mathlib.Algebra.Order.BigOperators.Group.List

@[expose] public section


/-! Actual ordered, post-refresh C186F words and physical pad. The stationary
initial pair has mass cycleP(c)/(25/2) per offset, i.e. domain length-biased
by 12 or 13 and offset uniform conditional on the mark. -/
noncomputable section
namespace C186B
open Finset C186F
abbrev Mark := Cube 12 × Fin 3

def padSites (a b : ℝ) (k : Fin 3) : List ℝ :=
  if k=Fin.rev (Fin.last 2) then [] else
    [if k=Fin.castSucc (Fin.last 1) then a else -b]

/-- Canonical finite selectors retain the literal original pad-site law. -/
theorem padSites_eq_original (a b : ℝ) (k : Fin 3) :
    padSites a b k = (if k=0 then [] else [if k=1 then a else -b]) := rfl

def sites (a b : ℝ) (c : Mark) : List ℝ :=
  List.ofFn (fun i : Fin 12 => if i ∈ c.1 then -b else a) ++ padSites a b c.2

theorem sites_length (a b : ℝ) (c : Mark) :
    (sites a b c).length = if c.2=0 then 12 else 13 := by
  by_cases h : c.2=0 <;> simp [sites,padSites_eq_original,h]

theorem sites_bounds (a b : ℝ) (c : Mark) :
    12≤(sites a b c).length ∧ (sites a b c).length≤13 := by
  rw [sites_length]; split <;> decide

theorem site_upper {a b : ℝ} (hab : -b≤a) (c : Mark) {v : ℝ}
    (hv : v ∈ sites a b c) : v≤a := by
  rcases List.mem_append.mp hv with h|h
  · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
    split <;> first | exact hab | rfl
  · by_cases h0 : c.2=0 <;> by_cases h1 : c.2=1 <;> simp [padSites_eq_original,h0,h1] at h <;>
      first | exact h ▸ hab | exact le_of_eq h

theorem sites_sum (a b : ℝ) (c : Mark) : (sites a b c).sum=cycleU a b c := by
  classical
  have hc : ({i : Fin 12 | i ∉ c.1} : Finset _) = univ \ c.1 := by ext; simp
  have hw : (List.ofFn (fun i : Fin 12 => if i ∈ c.1 then -b else a)).sum = wordU a b c.1 := by
    rw [Fin.sum_ofFn,sum_ite]
    simp [hc,wordU,card_sdiff_of_subset]; ring
  rw [sites,List.sum_append,hw,cycleU]
  congr 1; rw [padSites_eq_original]; unfold padU; split_ifs <;> simp

def offsetAvg (P : Mark → ℝ) (a b : ℝ)
    (F : (c : Mark) → Fin (sites a b c).length → ℝ) : ℝ :=
  ∑ c,(P c/(25/2))*(∑ i,F c i)

theorem mean_length {Q : Cube 12 → ℝ} (hQ : law Q) {r : ℝ} (h0 : 0≤r) (h1 : r≤1)
    (a b : ℝ) : ∑c,cycleP Q r c*((sites a b c).length:ℝ)=25/2 := by
  have h := (refreshed_law hQ r h0 h1).2
  rw [Fintype.sum_prod_type]
  simp_rw [sites_length]
  norm_num [cycleP,padP,Fin.sum_univ_three] at *
  calc _ = ∑w,refreshed r Q w * (25/2) := by apply sum_congr rfl; intro w _; ring
       _ = _ := by rw [←sum_mul,h,one_mul]

theorem offset_const {Q : Cube 12 → ℝ} (hQ : law Q) {r : ℝ} (h0 : 0≤r) (h1 : r≤1)
    (a b v : ℝ) : offsetAvg (cycleP Q r) a b (fun _ _ => v)=v := by
  unfold offsetAvg; simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  calc (∑c,cycleP Q r c/(25/2)*((sites a b c).length*v)) =
        (∑c,cycleP Q r c*(sites a b c).length)*(v/(25/2)) := by
          rw [sum_mul]; apply sum_congr rfl; intro c _; ring
       _ = _ := by rw [mean_length hQ h0 h1]; ring

theorem offset_mono {P : Mark → ℝ} (hp : ∀c,0≤P c) (a b : ℝ)
    (F G : (c : Mark) → Fin (sites a b c).length → ℝ)
    (h : ∀c i,F c i≤G c i) : offsetAvg P a b F≤offsetAvg P a b G := by
  apply sum_le_sum; intro c _
  apply mul_le_mul_of_nonneg_left _ (div_nonneg (hp c) (by norm_num))
  exact sum_le_sum fun i _ => h c i

def markMoment (Q : Cube 12 → ℝ) (r a b q : ℝ) (n j : ℕ) (c : Mark) (i : ℕ) :=
  iid (cycleP Q r) n (fun cs =>
    Real.exp (q*((((sites a b c).drop i ++ cs.flatMap (sites a b)).take j).sum)))

def eqMoment (Q : Cube 12 → ℝ) (r a b q : ℝ) (n j : ℕ) :=
  offsetAvg (cycleP Q r) a b (fun c i => markMoment Q r a b q n j c i)

private theorem positive_tilt {J : Type*} [Fintype J] {P : J → ℝ}
    (hp : law P) (f : J → ℝ) : 0<∑c,P c * Real.exp (f c) := by
  have ex : ∃c, 0<P c := by
    by_contra! hz
    have hzero (c : J) : P c=0 := le_antisymm (hz c) (hp.1 c)
    have hh := hp.2
    simp only [hzero,sum_const_zero] at hh
    exact zero_ne_one hh
  obtain ⟨c,hc⟩ := ex
  exact sum_pos' (s:=univ) (f:=fun x => P x*Real.exp (f x))
    (fun x _ => mul_nonneg (hp.1 x) (Real.exp_pos _).le)
    ⟨c,mem_univ c,mul_pos hc (Real.exp_pos _)⟩

theorem physical_discount {Q : Cube 12 → ℝ} {δ r a b q : ℝ}
    (hδ : 0<δ) (hQ : primaryLaw δ Q) (ha : 0<a) (hb : a<b)
    (h0 : 0≤r) (h1 : r≤1) (hq : 0<q) (hqR : q<cycleRoot Q r a b) :
    ∃ d : ℝ, 0<d ∧ (∑c,cycleP Q r c*pay q d (sites a b c))<1 := by
  let P := cycleP Q r
  let B := cycleF Q r a b q
  have lawP := cycle_law hQ.1.1 h0 h1
  have hlt : B<1 := (root_test hδ hQ ha hb h0 h1 hq).1.mpr hqR
  have hpos : 0<B := positive_tilt lawP (fun c => cycleU a b c*q)
  let d := -Real.log B/26
  have blog := Real.log_neg hpos hlt
  have hd : 0<d := by dsimp [d]; linarith
  refine ⟨d,hd,?_⟩
  calc (∑c,P c * pay q d (sites a b c)) ≤
        ∑c,(P c*Real.exp (cycleU a b c*q))*Real.exp (d*13) := by
          apply sum_le_sum; intro c _
          rw [pay,sites_sum,mul_assoc,←Real.exp_add]
          apply mul_le_mul_of_nonneg_left _ (lawP.1 c)
          apply Real.exp_le_exp.mpr
          have hl : ((sites a b c).length:ℝ)≤13 := by exact_mod_cast (sites_bounds a b c).2
          nlinarith only [mul_le_mul_of_nonneg_left hl hd.le]
       _ = B*Real.exp (d*13) := by rw [←sum_mul]; rfl
       _ < 1 := by
         calc _ = Real.exp (Real.log B+d*13) := by rw [Real.exp_add,Real.exp_log hpos]
              _ < 1 := Real.exp_lt_one_iff.mpr (by dsimp [d]; linarith)

/-- The same constants work for all n≥j, arbitrary fixed initial cycle and
offset, and the normalized equilibrium length-biased offset mixture. -/
theorem physical_window_moment {Q : Cube 12 → ℝ} {δ r a b q : ℝ}
    (hδ : 0<δ) (hQ : primaryLaw δ Q) (ha : 0<a) (hb : a<b)
    (h0 : 0≤r) (h1 : r≤1) (hq : 0<q) (hqR : q<cycleRoot Q r a b) :
    ∃ K d : ℝ, 0<K ∧ 0<d ∧ ∀n j:ℕ,j≤n →
      (∀c i,markMoment Q r a b q n j c i ≤ K*Real.exp (-d*j)) ∧
      eqMoment Q r a b q n j ≤ K*Real.exp (-d*j) := by
  obtain ⟨d,hd,ht⟩ := physical_discount hδ hQ ha hb h0 h1 hq hqR
  let A := Real.exp (13*(q*a+d))
  have hA : 1≤A := Real.one_le_exp_iff.mpr (by positivity)
  let S := sites a b
  let P := cycleP Q r
  let K := A*A/(1-∑c,P c*pay q d (S c))
  have hK : 0<K := div_pos (mul_pos (Real.exp_pos _) (Real.exp_pos _)) (sub_pos.mpr ht)
  have hP := cycle_law hQ.1.1 h0 h1
  have edge (xs : List ℝ) (hs : xs.length≤13) (hu : ∀v∈xs,v≤a) : pay q d xs≤A := by
    apply Real.exp_le_exp.mpr
    have hh : xs.sum ≤ (xs.length:ℝ)*a := by
      simpa [nsmul_eq_mul] using xs.sum_le_length_nsmul a hu
    have hlen : (xs.length:ℝ)≤13 := by exact_mod_cast hs
    nlinarith only [mul_le_mul_of_nonneg_left hh hq.le,
      mul_le_mul_of_nonneg_right hlen (show 0≤q*a+d by positivity)]
  have hab : -b≤a := by linarith
  have hbnd (c : Mark) (i j : ℕ) : pay q d (((S c).drop i).take j)≤A := by
    apply edge
    · have H := (sites_bounds a b c).2
      simp only [List.length_take,List.length_drop]; dsimp [S]; omega
    · intro v hv; exact site_upper hab c (List.mem_of_mem_drop (List.mem_of_mem_take hv))
  refine ⟨K,d,hK,hd,?_⟩
  intro n j hj
  have H (c : Mark) (i : ℕ) : markMoment Q r a b q n j c i≤K*Real.exp (-d*j) := by
    apply finite_prefix_bound P S q d A hP.1 hP.2 (fun c => (by
      have := (sites_bounds a b c).1; dsimp [S]; omega)) hA _ ht _ (hbnd c i) hj
    intro c k; simpa using hbnd c 0 k
  refine ⟨H,?_⟩
  exact (offset_mono hP.1 a b _ _ (fun c i => H c i)).trans
    (le_of_eq (offset_const hQ.1.1 h0 h1 a b _))

end C186B
