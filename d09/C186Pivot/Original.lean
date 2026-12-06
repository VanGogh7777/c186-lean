module
public import C186Pivot.ActualCount
import Mathlib.Algebra.Field.GeomSum

@[expose] public section

/-! Specialize the witness theorem to the exact original dyadic
weights and actual finite observed-chain word. -/
noncomputable section
namespace C186Pivot
open Classical Finset C186B C186AO U8V
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2700000

/-- Original w_L = cδ min(L/τ,τ/L)^δ for L=2^k. This explicit cδ
budgets two geometric tails evenly and works at every τ>0. -/
def originalWeights (δ τ : ℝ) (k : ℕ) : ℝ :=
  ((1-(2:ℝ)^(-δ))/4)*(min (((2:ℝ)^k)/τ) (τ/((2:ℝ)^k)))^δ

private theorem dyadic_ratio {a b : ℕ} (ab : a ≤ b) (δ : ℝ) :
    (((2:ℝ)^a)/((2:ℝ)^b))^δ=((2:ℝ)^(-δ))^(b-a) := by
  let n := b-a
  have nn : a+n=b := by omega
  have eq : ((2:ℝ)^a)/((2:ℝ)^b)=((2:ℝ)^n)⁻¹ := by
    rw [←nn,pow_add]
    field_simp
  rw [eq,Real.inv_rpow (by positivity),←Real.rpow_neg (by positivity),
    ←Real.rpow_natCast (2:ℝ) n,←Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
  rw [←Real.rpow_natCast ((2:ℝ)^(-δ)) n,←Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
  congr 1
  ring

/-- Both tails of the source weights are truly summable, with the
stated uniform budget. In particular no admissibility premise is
added to the original physical-word endpoint. -/
theorem original_weights_admissible (N : ℕ) {δ τ : ℝ} (δp : 0 < δ) (τp : 0 < τ) :
    admissibleWeights N (originalWeights δ τ) := by
  let q := (2:ℝ)^(-δ)
  have q0 : 0 < q := Real.rpow_pos_of_pos (by norm_num) _
  have q1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr δp)
  let c := (1-q)/4
  have cp : 0 < c := by dsimp [c]; linarith
  let f : ℕ→ℝ := fun k=>(min (((2:ℝ)^k)/τ) (τ/((2:ℝ)^k)))^δ
  have fpos (k : ℕ) : 0 < f k := by unfold f; positivity
  let P := fun k : ℕ=>τ ≤ (2:ℝ)^k
  have bd : ∃ k,P k := by
    obtain ⟨k,h⟩ := pow_unbounded_of_one_lt τ (show 1 < (2:ℝ) by norm_num)
    exact ⟨k,h.le⟩
  let m := Nat.find bd
  have hm : τ ≤ (2:ℝ)^m := Nat.find_spec bd
  have lo {k : ℕ} (km : k < m) : f k ≤ q^(m-1-k) := by
    have pr : m-1 < m := by omega
    have ht : (2:ℝ)^(m-1) ≤ τ := le_of_lt (lt_of_not_ge (Nat.find_min bd pr))
    have m1 : k ≤ m-1 := by omega
    unfold f
    apply (Real.rpow_le_rpow (by positivity)
      ((min_le_left _ _).trans (div_le_div_of_nonneg_left (by positivity) (by positivity) ht)) δp.le).trans_eq
    exact dyadic_ratio m1 δ
  have hi {k : ℕ} (km : m ≤ k) : f k ≤ q^(k-m) := by
    unfold f
    apply (Real.rpow_le_rpow (by positivity)
      ((min_le_right _ _).trans (div_le_div_of_nonneg_right hm (by positivity))) δp.le).trans_eq
    exact dyadic_ratio km δ
  let A := (scales N).filter (fun k=>k < m)
  let B := (scales N).filter (fun k=>¬k < m)
  have geo (n : ℕ) : (∑ j∈Finset.range n,q^j) ≤ 1/(1-q) := by
    rw [geom_sum_eq q1.ne]
    have e : (q^n-1)/(q-1)=(1-q^n)/(1-q) := by
      rw [show q^n-1=-(1-q^n) by ring,show q-1=-(1-q) by ring]
      exact neg_div_neg_eq _ _
    rw [e]
    exact div_le_div_of_nonneg_right (by linarith only [pow_nonneg q0.le n]) (by linarith)
  have lb : (∑ k∈A,f k) ≤ 1/(1-q) := by
    let shift := fun k=>m-1-k
    have inj : Set.InjOn shift A := by
      intro k hk l hl eq
      have a := (Finset.mem_filter.mp hk).2
      have b := (Finset.mem_filter.mp hl).2
      dsimp [shift] at eq
      omega
    have sub : A.image shift⊆Finset.range m := by
      intro a ha
      obtain ⟨k,km,rfl⟩ := Finset.mem_image.mp ha
      have n := (Finset.mem_filter.mp km).2
      apply Finset.mem_range.mpr
      dsimp [shift]
      omega
    calc
      _ ≤ ∑ k∈A,q^(shift k) := Finset.sum_le_sum fun k kA=>lo (Finset.mem_filter.mp kA).2
      _=∑ j∈A.image shift,q^j := (Finset.sum_image inj).symm
      _ ≤ ∑ j∈Finset.range m,q^j := Finset.sum_le_sum_of_subset_of_nonneg sub
        (fun n _ _=>pow_nonneg q0.le n)
      _ ≤ _ := geo m
  have ub : (∑ k∈B,f k) ≤ 1/(1-q) := by
    let shift := fun k=>k-m
    have inj : Set.InjOn shift B := by
      intro k hk l hl eq
      have a := (Finset.mem_filter.mp hk).2
      have b := (Finset.mem_filter.mp hl).2
      dsimp [shift] at eq
      omega
    have sub : B.image shift⊆Finset.range (Nat.log 2 N+1) := by
      intro a ha
      obtain ⟨k,km,rfl⟩ := Finset.mem_image.mp ha
      have n := (Finset.mem_filter.mp km).1
      unfold scales at n
      have l := Finset.mem_range.mp n
      apply Finset.mem_range.mpr
      dsimp [shift]
      omega
    calc
      _ ≤ ∑ k∈B,q^(shift k) := Finset.sum_le_sum fun k kB=>hi (by have q:=(Finset.mem_filter.mp kB).2;omega)
      _=∑ j∈B.image shift,q^j := (Finset.sum_image inj).symm
      _ ≤ ∑ j∈Finset.range (Nat.log 2 N+1),q^j := Finset.sum_le_sum_of_subset_of_nonneg sub
        (fun n _ _=>pow_nonneg q0.le n)
      _ ≤ _ := geo _
  refine ⟨fun k _=>mul_pos cp (fpos k),?_⟩
  change (∑ k∈scales N,c*f k) ≤ 1/2
  rw [←Finset.mul_sum]
  have sum : (∑ k∈scales N,f k)=(∑ k∈A,f k)+(∑ k∈B,f k) := by
    exact (Finset.sum_filter_add_sum_filter_not (scales N) (fun k=>k < m) f).symm
  rw [sum]
  refine (mul_le_mul_of_nonneg_left (add_le_add lb ub) cp.le).trans_eq ?_
  unfold c
  field_simp
  ring

def diagonal {N : ℕ} (u v : ℝ) (x : Fin N→Bool) : ℕ→ℝ :=
  hop (gainWord u v x)

theorem diagonal_on_word {N : ℕ} (u v : ℝ) (x : Fin N→Bool) {j : ℕ} (hj : j < N) :
    diagonal u v x j=Real.exp (-(C186AJ.gain u v (x ⟨j,hj⟩))) := by
  unfold diagonal hop gainWord
  simp only [List.getElem?_ofFn, dite_eq_left hj,Option.getD_some]

/-- Original §03B deterministic certificate for the literal observed
open-chain spectral count. Distinct dyadic labels have disjoint
forcing hulls inside the observed word, even if their three-bin tests
overlap or extend past N. No probabilistic BK assertion here. -/
theorem actual_countLow_original_disjoint_witnesses {N : ℕ} (u v : ℝ) (x : Fin N→Bool)
    {δ τ : ℝ} (δp : 0 < δ) (τp : 0 < τ) :
    let t := Real.exp (-τ)
    let w := originalWeights δ τ
    ∃ L : List Witness,
      countLow u v t x ≤ L.length ∧
      L.Pairwise (fun c d=>Disjoint c.hull d.hull ∧ c.label≠d.label ∧ c.pivot≠d.pivot) ∧
      ∀ c∈L,WitnessValid (diagonal u v x) t w N c ∧ c.last < N ∧ c.pivot < N ∧
        ∀ y : Fin N→Bool,
          (∀ j∈c.hull,∀ hj : j < N,x ⟨j,hj⟩=y ⟨j,hj⟩) →
          labelFires (diagonal u v y) t w c.label := by
  dsimp only
  let h := diagonal u v x
  let t := Real.exp (-τ)
  let w := originalWeights δ τ
  have hn (j : ℕ) : h j≠0 := Real.exp_ne_zero _
  obtain ⟨L,rank,disjoint,actual⟩ := deterministic_count_disjoint_witnesses h hn
    (Real.exp_pos (-τ)) w N (original_weights_admissible N δp τp)
  refine ⟨L,rank,disjoint,?_⟩
  intro c hc
  obtain ⟨V,last,pi,force⟩ := actual c hc
  refine ⟨V,last,pi,?_⟩
  intro y agree
  apply force (diagonal u v y)
  intro j hj
  have l := (Finset.mem_Ico.mp hj).2
  have q : j < N := by omega
  change diagonal u v x j=diagonal u v y j
  rw [diagonal_on_word u v x q,diagonal_on_word u v y q,agree j hj q]

end C186Pivot
