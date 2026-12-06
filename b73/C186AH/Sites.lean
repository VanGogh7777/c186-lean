/- SPDX-License-Identifier: Apache-2.0 -/
module
public import C186AH.Roots
public import C186B.Material

@[expose] public section

noncomputable section
namespace C186AH
open Finset C186F C186B
variable {W : C186AG.Width}
def sites (a b : ℝ) (c : (Mark W.n)) : List ℝ :=
  List.ofFn (fun i : Fin W.n => if i ∈ c.1 then -b else a) ++ padSites a b c.2

theorem sites_length (a b : ℝ) (c : (Mark W.n)) :
    (sites (W:=W) a b c).length = if c.2=0 then W.n else (W.n+1) := by
  by_cases h : c.2=0 <;> simp [sites,padSites_eq_original,h,C186AG.Width.n,C186AG.Width.R,Nat.mul_add]

theorem sites_bounds (a b : ℝ) (c : (Mark W.n)) :
    1≤(sites (W:=W) a b c).length ∧ (sites (W:=W) a b c).length≤W.n+1 := by
  rw [sites_length]; split <;> dsimp [C186AG.Width.n,C186AG.Width.R] <;> omega

theorem site_upper {a b : ℝ} (hab : -b≤a) (c : (Mark W.n)) {v : ℝ}
    (hv : v ∈ sites (W:=W) a b c) : v≤a := by
  rcases List.mem_append.mp hv with h|h
  · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
    split <;> first | exact hab | rfl
  · by_cases h0 : c.2=0 <;> by_cases h1 : c.2=1 <;> simp [padSites_eq_original,h0,h1] at h <;>
      first | exact h ▸ hab | exact le_of_eq h

theorem sites_sum (a b : ℝ) (c : (Mark W.n)) : (sites (W:=W) a b c).sum=gain a b c := by
  classical
  have hc : ({i : Fin W.n | i ∉ c.1} : Finset _) = univ \ c.1 := by ext; simp
  have hw : (List.ofFn (fun i : Fin W.n => if i ∈ c.1 then -b else a)).sum = wordGain a b c.1 := by
    rw [Fin.sum_ofFn,sum_ite]
    simp [hc,wordGain,card_sdiff_of_subset]; ring
  rw [sites,List.sum_append,hw,gain]
  congr 1; rw [padSites_eq_original]; unfold padU; split_ifs <;> simp

def offsetAvg (P : (Mark W.n) → ℝ) (a b : ℝ)
    (F : (c : (Mark W.n)) → Fin (sites (W:=W) a b c).length → ℝ) : ℝ :=
  ∑ c,(P c/(((W.n:ℝ)+1/((2:ℕ):ℝ))))*(∑ i,F c i)

theorem mean_length {Q : Cube W.n → ℝ} (hQ : law Q) {r : ℝ} (h0 : 0≤r) (h1 : r≤1)
    (a b : ℝ) : ∑c,weight Q r c*((sites (W:=W) a b c).length:ℝ)=((W.n:ℝ)+1/2) := by
  have h := (refreshed_law hQ r h0 h1).2
  rw [Fintype.sum_prod_type]
  simp_rw [sites_length]
  norm_num [weight,padP,Fin.sum_univ_three] at *
  calc _ = ∑w,refreshed r Q w * (((W.n:ℝ)+1/2)) := by apply sum_congr rfl; intro w _; simp [C186AG.Width.n,C186AG.Width.R]; push_cast; ring
       _ = _ := by rw [←sum_mul,h,one_mul]; simp [C186AG.Width.n,C186AG.Width.R]

theorem offset_const {Q : Cube W.n → ℝ} (hQ : law Q) {r : ℝ} (h0 : 0≤r) (h1 : r≤1)
    (a b v : ℝ) : offsetAvg (weight Q r) a b (fun _ _ => v)=v := by
  unfold offsetAvg; simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  calc (∑c,weight Q r c/(((W.n:ℝ)+1/2))*((sites (W:=W) a b c).length*v)) =
        (∑c,weight Q r c*(sites (W:=W) a b c).length)*(v/(((W.n:ℝ)+1/2))) := by
          rw [sum_mul]; apply sum_congr rfl; intro c _; ring
       _ = _ := by rw [mean_length hQ h0 h1]; field_simp [ne_of_gt (by positivity : 0 < (W.n:ℝ)+1/2)]

theorem offset_mono {P : (Mark W.n) → ℝ} (hp : ∀c,0≤P c) (a b : ℝ)
    (F G : (c : (Mark W.n)) → Fin (sites (W:=W) a b c).length → ℝ)
    (h : ∀c i,F c i≤G c i) : offsetAvg P a b F≤offsetAvg P a b G := by
  apply sum_le_sum; intro c _
  apply mul_le_mul_of_nonneg_left _ (div_nonneg (hp c) (by positivity))
  exact sum_le_sum fun i _ => h c i

def markMoment (Q : Cube W.n → ℝ) (r a b q : ℝ) (n j : ℕ) (c : (Mark W.n)) (i : ℕ) :=
  iid (weight Q r) n (fun cs =>
    Real.exp (q*((((sites (W:=W) a b c).drop i ++ cs.flatMap (sites (W:=W) a b)).take j).sum)))

def eqMoment (Q : Cube W.n → ℝ) (r a b q : ℝ) (n j : ℕ) :=
  offsetAvg (weight Q r) a b (fun c i => markMoment Q r a b q n j c i)


end C186AH
