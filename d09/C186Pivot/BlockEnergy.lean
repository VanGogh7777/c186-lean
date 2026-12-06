module
public import C186Pivot.Bands

@[expose] public section

/-! A safe original open block is coercive. Keeping the same rows
and putting zero on input pivots removes cross-block terms exactly. -/
noncomputable section
namespace C186Pivot
open Classical Finset C186B C186L U8V
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

def out (h x : ℕ→ℝ) (i : ℕ) : ℝ :=
  h i*x i+(if 0 < i then x (i-1) else 0)

def energyRange (a n : ℕ) (x : ℕ→ℝ) : ℝ :=
  ∑ i∈Finset.range n,(x (a+i))^2

theorem energyRange_eq {a n : ℕ} {x y : ℕ→ℝ}
    (h : ∀ i, a ≤ i → i < a+n → x i=y i) :
    energyRange a n x=energyRange a n y := by
  unfold energyRange
  apply Finset.sum_congr rfl
  intro i hi
  rw [h _ (by omega) (by have b:=Finset.mem_range.mp hi;omega)]

theorem energyRange_split (a n m : ℕ) (x : ℕ→ℝ) :
    energyRange a (n+1+m) x =
      energyRange a n x+(x (a+n))^2+energyRange (a+n+1) m x := by
  unfold energyRange
  rw [Finset.sum_range_add,Finset.sum_range_succ]
  simp only [←add_assoc]

/-- Schur on the actual inverse of the local open block. The argument
works on norms without counting or discarding any inverse columns. -/
theorem open_block_schur {g : ℕ→ℝ} (hh : ∀ i,g i≠0) {n : ℕ}
    {t : ℝ} (t0 : 0 < t)
    (row : ∀ i : Fin n,∑ j : Fin n,t*|ent g i j| ≤ 1/2)
    (col : ∀ j : Fin n,∑ i : Fin n,t*|ent g i j| ≤ 1/2)
    (x : BoxE n) :
    4*t^2*‖x‖^2 ≤ ‖boxD g n x‖^2 := by
  let y := boxD g n x
  let s := 2*t
  have s0 : 0 ≤ s := by dsimp [s];positivity
  let w (i j : Fin n) := s*|ent g i j|
  have rowW (i : Fin n) : ∑ j,w i j ≤ 1 := by
    have e (j : Fin n) : w i j=2*(t*|ent g i j|) := by dsimp [w,s];ring
    simp_rw [e]
    rw [←Finset.mul_sum]
    linarith only [row i]
  have colW (j : Fin n) : ∑ i,w i j ≤ 1 := by
    have e (i : Fin n) : w i j=2*(t*|ent g i j|) := by dsimp [w,s];ring
    simp_rw [e]
    rw [←Finset.mul_sum]
    linarith only [col j]
  have term (i j : Fin n) : 2*s^2*x i*(ent g i j*y j) ≤ w i j*((s*x i)^2+(y j)^2) := by
    calc
      _ ≤ |2*s^2*x i*(ent g i j*y j)| := le_abs_self _
      _=w i j*(2*|s*x i| * |y j|) := by
        simp only [w,abs_mul,abs_pow,abs_of_nonneg s0,abs_of_nonneg (show (0:ℝ) ≤ 2 by norm_num)]
        ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg s0 (abs_nonneg _))
        nlinarith only [sq_nonneg (|s*x i|-|y j|),sq_abs (s*x i),sq_abs (y j)]
  have iSum (i : Fin n) : (∑j : Fin n,2*s^2*x i*(ent g i j*y j))=2*(s*x i)^2 := by
    rw [←Finset.mul_sum,←C186G.inverse_rows g hh x]
    ring
  have sum := Finset.sum_le_sum (s:=Finset.univ) (fun i _=>Finset.sum_le_sum (s:=Finset.univ)
    (fun j _=>term i j))
  simp only [iSum,mul_add,Finset.sum_add_distrib] at sum
  rw [←Finset.mul_sum] at sum
  have rhsR : (∑ i : Fin n,∑ j : Fin n,w i j*(s*x i)^2) ≤ ∑ i : Fin n,(s*x i)^2 := by
    apply Finset.sum_le_sum
    intro i _
    rw [←Finset.sum_mul]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (rowW i) (sq_nonneg (s*x i))
  have rhsC : (∑ i : Fin n,∑ j : Fin n,w i j*(y j)^2) ≤ ∑ j : Fin n,(y j)^2 := by
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro j _
    rw [←Finset.sum_mul]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (colW j) (sq_nonneg (y j))
  have all : 2*(∑ i : Fin n,(s*x i)^2) ≤ (∑ i : Fin n,(s*x i)^2)+(∑ j : Fin n,(y j)^2) :=
    sum.trans (add_le_add rhsR rhsC)
  have eqY : (∑j : Fin n,y j^2)=‖boxD g n x‖^2 := box_energy y
  have eqX : (∑i : Fin n,(s*x i)^2)=s^2*‖x‖^2 := by
    simp only [mul_pow,←Finset.mul_sum]
    rw [←box_energy x]
    rfl
  rw [eqY,eqX] at all
  dsimp [s] at all
  nlinarith only [all]

/-- Energy on a true safe interval, with precisely the single preceding
zero needed at an internal cut. Neither rows nor columns are padded. -/
theorem safe_block_energy {h : ℕ→ℝ} (hh : ∀i,h i≠0) {t : ℝ} (t0 : 0 < t)
    {w : ℕ→ℝ} {N a n : ℕ} (hn : n ≤ N) (budget : admissibleWeights N w)
    (ok : safe h t w N a n) (x : ℕ→ℝ) (boundary : 0 < a → x (a-1)=0) :
    4*t^2*energyRange a n x ≤ energyRange a n (out h x) := by
  let g := fun k=>h (a+k)
  let v : BoxE n := WithLp.toLp 2 (fun i : Fin n=>x (a+i.val))
  let y := boxD g n v
  obtain ⟨rows,cols⟩ := safe_row_column hn budget ok
  have curl := open_block_schur (g:=g) (fun i=>hh (a+i)) t0 rows cols v
  have yEq (i : Fin n) : y i=out h x (a+i.val) := by
    change h (a+i.val)*x (a+i.val)+(if 0 < i.val then x (a+(i.val-1)) else 0)=_
    unfold out
    by_cases ip : 0 < i.val
    · rw [ite_eq_left ip,ite_eq_left (by omega : 0 < a+i.val)]
      rw [show a+(i.val-1)=a+i.val-1 by omega]
    · have iz : i.val=0 := by omega
      rw [ite_eq_right ip,iz]
      simp only [add_zero]
      by_cases ap : 0 < a
      · rw [ite_eq_left ap,boundary ap,add_zero]
      · rw [ite_eq_right ap,add_zero]
  have vx : ‖v‖^2=energyRange a n x := by
    rw [←box_energy]
    unfold energyRange
    exact Fin.sum_univ_eq_sum_range (fun i : ℕ=>x (a+i)^2) n
  have vy : ‖y‖^2=energyRange a n (out h x) := by
    rw [←box_energy]
    simp_rw [yEq]
    unfold energyRange
    exact Fin.sum_univ_eq_sum_range (fun i : ℕ=>out h x (a+i)^2) n
  change 4*t^2*‖v‖^2 ≤ ‖y‖^2 at curl
  rwa [vx,vy] at curl

end C186Pivot
