module
public import C186Factorial.BK
public import C186Intensity.Challenge

@[expose] public section

/-! The true observed native conditional product and literal three-bin
tests. Flipping bits makes the inverse band event increasing. -/
noncomputable section
namespace C186Factorial
open Classical Finset C186F C186AL C186AO C186Pivot C186Intensity C186B
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option linter.unusedSimpArgs false

def flip {n : ℕ} (x : Word n) : Word n := fun i=> !x i

theorem flip_flip {n : ℕ} (x : Word n) : flip (flip x)=x := by
  funext i
  simp [flip]

def flipEquiv (n : ℕ) : Word n ≃ Word n :=
  ⟨flip,flip,flip_flip,flip_flip⟩

def heads {n : ℕ} (γ : ℝ) (y : Word n) (i : Fin n) : ℝ :=
  C186AJ.lowProb γ (y i)

theorem heads_nonneg {n : ℕ} (γ : ℝ) (γ0 : 0≤γ) (γ1 : γ≤1) (y : Word n) (i : Fin n) :
    0≤heads γ y i := by
  exact (C186AJ.site_law γ0 γ1 (y i)).1 false

theorem heads_le_one {n : ℕ} (γ : ℝ) (γ0 : 0≤γ) (γ1 : γ≤1) (y : Word n) (i : Fin n) :
    heads γ y i≤1 := by
  have h := (C186AJ.site_law γ0 γ1 (y i)).1 true
  change 0≤1-heads γ y i at h
  linarith

theorem native_expect_flip {n : ℕ} (γ : ℝ) (y : Word n) (A : Word n→Prop) :
    ex (C186AK.kernel γ y) (fun x=>indicator (A (flip x))) = prob (heads γ y) A := by
  unfold ex prob C186AL.event independent C186AK.kernel
  rw [←(flipEquiv n).sum_comp]
  apply sum_congr rfl
  intro z _
  change (∏ i,C186AJ.weight γ (y i) (flip z i))*indicator (A (flip (flip z))) =
    (∏ i,bern (heads γ y) i (z i))*(if A z then (1:ℝ) else 0)
  rw [flip_flip]
  unfold indicator
  congr 1
  apply prod_congr rfl
  intro i _
  cases hi : z i <;> simp [bern,heads,C186AJ.weight,flip,hi]

abbrev Tag := ℕ × ℕ

def test {n : ℕ} (u v τ : ℝ) (w : ℕ→ℝ) (j : Tag) (z : Word n) : Prop :=
  labelFires (diagonal u v (flip z)) (Real.exp (-τ)) w j

private theorem diagonal_decrease {n : ℕ} {u v : ℝ} (h : -v ≤ u)
    {x y : Word n} (xy : below x y) (i : ℕ) :
    diagonal u v (flip y) i ≤ diagonal u v (flip x) i := by
  by_cases fit : i<n
  · rw [diagonal_on_word u v _ fit,diagonal_on_word u v _ fit]
    apply Real.exp_le_exp.mpr
    have z := xy ⟨i,fit⟩
    change x ⟨i,fit⟩=true → y ⟨i,fit⟩=true at z
    cases ex : x ⟨i,fit⟩ <;> cases ey : y ⟨i,fit⟩ <;>
      simp [flip,ex,ey,C186AJ.gain] at z ⊢
    linarith only [h]
  · have nx : (gainWord u v (flip x)).length=n := by simp [gainWord]
    have ny : (gainWord u v (flip y)).length=n := by simp [gainWord]
    have hx : (gainWord u v (flip x)).length ≤ i := by omega
    have hy : (gainWord u v (flip y)).length ≤ i := by omega
    unfold diagonal hop
    rw [List.getElem?_eq_none hx,List.getElem?_eq_none hy]

private theorem side_increases {n : ℕ} {u v τ : ℝ} (h : -v≤u)
    {x y : Word n} (xy : below x y) (row : Bool) (e i : ℕ) :
    sideMass (diagonal u v (flip x)) (Real.exp (-τ)) row e i ≤
      sideMass (diagonal u v (flip y)) (Real.exp (-τ)) row e i := by
  unfold sideMass
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  unfold C186B.ent
  by_cases le : lowerEnd row e i≤upperEnd row e i
  · rw [ite_eq_left le,ite_eq_left le,U8V.abs_inverse_tail,U8V.abs_inverse_tail]
    apply one_div_le_one_div_of_le
    · exact prod_pos (fun _ _=>abs_pos.mpr (Real.exp_ne_zero _))
    · apply Finset.prod_le_prod₀
      · exact fun j _=>abs_nonneg _
      · intro j _
        have hz (z : Word n) (k : ℕ) : 0<diagonal u v (flip z) k := by
          unfold diagonal hop
          exact Real.exp_pos _
        rw [abs_of_pos (hz _ _),abs_of_pos (hz _ _)]
        exact diagonal_decrease h xy _
  · rw [ite_eq_right le,ite_eq_right le]

theorem native_test_increasing {n : ℕ} {u v : ℝ} (h : -v≤u)
    (τ : ℝ) (w : ℕ→ℝ) (j : Tag) : increasing (@test n u v τ w j) := by
  intro x y xy H
  obtain ⟨row,e,es,hs⟩ := H
  refine ⟨row,e,es,hs.trans_le ?_⟩
  unfold bandMass
  exact sum_le_sum (fun i _=>side_increases h xy row e i)

theorem label_probability {n : ℕ} (γ u v τ : ℝ) (y : Word n) (w : ℕ→ℝ) (a : Tag) :
    prob (heads γ y) (test u v τ w a) = nativeLabelProb γ u v τ y w a.1 a.2 := by
  rw [←native_expect_flip]
  unfold nativeLabelProb test
  simp only [flip_flip,Prod.eta]

/-- The physical observed word, not a latent flag or an independently
assigned noise value per candidate label. -/
def nativeDisjoint {n : ℕ} (u v τ : ℝ) (w : ℕ→ℝ) (S : Finset Tag) (x : Word n) : Prop :=
  allOcc (test u v τ w) S (flip x)

/-- Realized disjoint forcing hulls in the one native conditional law. -/
theorem native_disjoint_label_product {n : ℕ} {γ u v : ℝ} (γ0 : 0≤γ) (γ1 : γ≤1)
    (h : -v≤u) (τ : ℝ) (y : Word n) (w : ℕ→ℝ) (S : Finset Tag) :
    ex (C186AK.kernel γ y) (fun x=>indicator (nativeDisjoint u v τ w S x)) ≤
      ∏ a∈S,nativeLabelProb γ u v τ y w a.1 a.2 := by
  unfold nativeDisjoint
  rw [native_expect_flip]
  simp_rw [←label_probability]
  exact allOcc_product _ (heads_nonneg _ γ0 γ1 _) (heads_le_one _ γ0 γ1 _)
    _ (native_test_increasing h τ w) _

end C186Factorial
