/- SPDX-License-Identifier: Apache-2.0 -/
module
public import C186L.Trap

@[expose] public section


noncomputable section
namespace C186L
open C186B U8V Finset Module
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- A successful set of spatial traps inside a *single* finite box forces one
actual positive singular level per success, including the energy endpoint.
The only separation is spatial (one spacer cell); no orthogonality hypothesis. -/
theorem separated_count {N : ℕ} (G : ℕ → ℝ) (l j r : I → ℕ) {s t : ℝ}
    (hl : ∀k,l k≤j k) (hr : ∀k,j k≤r k) (hN : ∀k,r k<N)
    (sep : ∀k k', k≠k' → r k+1<l k' ∨ r k'+1<l k)
    (left : ∀k,s≤G (j k+1)-G (l k)) (right : ∀k,s≤G (j k+1)-G (r k+1))
    (ht : 0≤t) (hs : 2*Real.exp (-s)^2≤t^2) :
    Fintype.card I ≤ svCount (boxD (diag G) N) t := by
  classical
  let V := fun (k : I) => vec N G (l k) (j k) (r k)
  let T := boxD (diag G) N
  let J : (I→ℝ)→ₗ[ℝ]BoxE N := ∑k,(LinearMap.proj k).smulRight (V k)
  have val (c : I→ℝ) (i : Fin N) : J c i = ∑k,c k*bump G (l k) (j k) (r k) i := by
    change ((PiLp.projₗ 2 (fun _ : Fin N => ℝ) i) : BoxE N →ₗ[ℝ] ℝ) (J c)=_
    simp only [J,LinearMap.sum_apply,map_sum,LinearMap.smulRight_apply,
      LinearMap.proj_apply,map_smul,smul_eq_mul]; rfl
  have rowval (c : I→ℝ) (i : Fin N) : T (J c) i=∑k,c k*row G (l k) (j k) (r k) i := by
    change ((PiLp.projₗ 2 (fun _ : Fin N => ℝ) i) : BoxE N →ₗ[ℝ] ℝ) (T (J c))=_
    simp only [J,LinearMap.sum_apply,map_sum,LinearMap.smulRight_apply,
      LinearMap.proj_apply,map_smul,smul_eq_mul]; rfl
  have inside (k k' : I) (hd : k≠k') : ¬(l k'≤j k ∧ j k≤r k') := by
    rcases sep k k' hd with h|h <;> have := hl k <;> have := hr k <;> omega
  have inj : Function.Injective J := by
    apply LinearMap.ker_eq_bot.mp; apply LinearMap.ker_eq_bot'.mpr
    intro c hc; funext k
    let i : Fin N := ⟨j k,lt_of_le_of_lt (hr k) (hN k)⟩
    have h := congrArg (fun v : BoxE N => v i) hc
    rw [val,Finset.sum_eq_single k] at h
    · have nz : bump G (l k) (j k) (r k) i ≠ 0 := by
        simp [i,bump,hl k,hr k,wave]
      apply (mul_eq_zero.mp (show c k * _=0 from h)).resolve_right nz
    · intro k' _ hne
      simp [i,bump,inside k k' hne.symm]
    · simp
  have disB (k k' : I) (hk : k≠k') (i : Fin N) :
      bump G (l k) (j k) (r k) i=0 ∨ bump G (l k') (j k') (r k') i=0 := by
    by_cases h : l k≤ i.val ∧ i.val≤r k
    · right; have q := sep k k' hk
      simp [bump,show ¬(l k'≤ i.val ∧ i.val≤r k') by omega]
    · left; simp [bump,h]
  have disR (k k' : I) (hk : k≠k') (i : Fin N) :
      row G (l k) (j k) (r k) i=0 ∨ row G (l k') (j k') (r k') i=0 := by
    have q := sep k k' hk; have lr := (hl k).trans (hr k); have lr' := (hl k').trans (hr k')
    by_cases h : i.val=l k ∨ i.val=r k+1
    · right; exact row_else G lr' (by omega) (by omega)
    · left; exact row_else G lr (by omega) (by omega)
  have H := actual_K_lower T t ht J inj (by
    intro c
    rw [←box_energy,←box_energy]
    simp_rw [rowval,val]
    apply trial_space_energy _ _ _ disB disR
    intro k
    exact (barrier_energy G (hl k) (hr k) (lt_of_le_of_lt (hr k) (hN k)) (left k) (right k)).trans
      (mul_le_mul_of_nonneg_right hs (sum_nonneg fun _ _ => sq_nonneg _)))
  simpa only [finrank_pi] using H

theorem potential_diff (xs : List ℝ) (i m : ℕ) (h : i+m≤xs.length) :
    potential xs (i+m)-potential xs i = ((xs.drop i).take m).sum := by
  rw [sum_take_drop _ _ _ h]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ,←ih (by omega)]
    change potential xs (i+m)+xs[i+m]?.getD 0-potential xs i=_
    ring

/-- Physical inverse-log input, not an arbitrary auxiliary operator. The event
is evaluated directly on contiguous site lists and the count is the true box count. -/
theorem site_count (xs : List ℝ) {N : ℕ} (hsize : N≤xs.length)
    (l j r : I → ℕ) {s t : ℝ}
    (hl : ∀k,l k≤j k) (hr : ∀k,j k≤r k) (hN : ∀k,r k<N)
    (sep : ∀k k', k≠k' → r k+1<l k' ∨ r k'+1<l k)
    (left : ∀k,s≤((xs.drop (l k)).take (j k+1-l k)).sum)
    (right : ∀k,((xs.drop (j k+1)).take (r k-j k)).sum ≤ -s)
    (ht : 0≤t) (hs : 2*Real.exp (-s)^2≤t^2) :
    Fintype.card I ≤ svCount (boxD (hop xs) N) t := by
  rw [←physical_diag]
  apply separated_count _ l j r hl hr hN sep _ _ ht hs
  · intro k
    have e := potential_diff xs (l k) (j k+1-l k) (by have := hl k; have := hr k; have := hN k; omega)
    rw [show l k+(j k+1-l k)=j k+1 by have := hl k; omega] at e
    simpa only [e] using left k
  · intro k
    have e := potential_diff xs (j k+1) (r k-j k) (by have := hr k; have := hN k; omega)
    rw [show j k+1+(r k-j k)=r k+1 by have := hr k; omega] at e
    linarith only [right k,e]

end C186L
