/- SPDX-License-Identifier: Apache-2.0 -/
module
public import C186L.Trap

@[expose] public section


noncomputable section
namespace C186T
open C186B C186L U8V Finset Module

abbrev Low {N : ℕ} (T : BoxE N→ₗ[ℝ]BoxE N) (t : ℝ) :=
  {i : SI (BoxE N) // T.singularValues i ≤ t}

def lowRead {N : ℕ} (T : BoxE N→ₗ[ℝ]BoxE N) (t : ℝ) : BoxE N→ₗ[ℝ](Low T t → ℝ) :=
  LinearMap.pi fun i => (PiLp.projₗ 2 (fun _ : SI (BoxE N) => ℝ) i.1).comp
    (svFrame T).repr.toLinearEquiv.toLinearMap

private theorem gap {N : ℕ} (T : BoxE N→ₗ[ℝ]BoxE N) {t : ℝ} (ht : 0≤t)
    (x : BoxE N) (van : lowRead T t x=0) (hx : x≠0) : t^2*‖x‖^2<‖T x‖^2 := by
  by_contra! h
  rw [singular_energy,←frame_norm T x] at h
  have z := no_low_coordinates _ _ _ ht h (fun i hi => congrFun van (⟨i,hi⟩ : Low T t))
  apply hx; apply (svFrame T).repr.injective; rw [map_zero]; ext i
  exact z i

def pick {n k : ℕ} (f : Fin k→Fin n) : BoxE n→ₗ[ℝ]BoxE k where
  toFun x := WithLp.toLp 2 (fun i => x (f i))
  map_add' x y := by ext i; rfl
  map_smul' c x := by ext i; rfl

private theorem norm_cut (m n : ℕ) (x : BoxE (m+n)) :
    ‖x‖^2=‖pick (Fin.castAdd n) x‖^2+‖pick (Fin.natAdd m) x‖^2 := by
  simp only [←box_energy,energy]
  rw [Fin.sum_univ_add]; rfl

private theorem row_left (h : ℕ→ℝ) (m n : ℕ) (x : BoxE (m+n)) :
    pick (Fin.castAdd n) (boxD h (m+n) x) = boxD h m (pick (Fin.castAdd n) x) := by
  rfl

private theorem row_right (h : ℕ→ℝ) {m : ℕ} (hm : 0<m) (n : ℕ) (x : BoxE (m+n))
    (hz : x ⟨m-1,by omega⟩=0) :
    pick (Fin.natAdd m) (boxD h (m+n) x) =
      boxD (fun j => h (m+j)) n (pick (Fin.natAdd m) x) := by
  ext i
  change h (m+i.val)*x _ + (if 0 < m+i.val then x _ else 0)=
    h (m+i.val)*x _ + (if 0 < i.val then x _ else 0)
  rw [ite_eq_left (by omega : 0<m+i.val)]
  by_cases hi : 0 < i.val
  · rw [ite_eq_left hi]
    apply congrArg (fun y : ℝ => h (m+i.val)*x (Fin.natAdd m i) + y); apply congrArg (fun j : Fin (m+n) => x j)
    apply Fin.ext; change m+i.val-1=m+(i.val-1); omega
  · rw [ite_eq_right hi]
    have e : (⟨m+i.val-1,by omega⟩ : Fin (m+n))=⟨m-1,by omega⟩ := by apply Fin.ext; simp; omega
    apply congrArg (fun y : ℝ => h (m+i.val)*x (Fin.natAdd m i) + y); change x ⟨m+i.val-1,by omega⟩=0
    rw [e,hz]

/-- One deleted subdiagonal entry costs at most one additional singular level.
The cut is at a deterministic cell, not a regeneration time. The two pieces
need not be independent. This one-sided inequality suffices for Fekete. -/
theorem cut_upper (h : ℕ→ℝ) (m n : ℕ) {t : ℝ} (ht : 0≤t) :
    svCount (boxD h (m+n)) t ≤
      svCount (boxD h m) t + svCount (boxD (fun j => h (m+j)) n) t + 1 := by
  classical
  by_cases hm : m=0
  · subst m; rw [Nat.zero_add]; simp only [Nat.zero_add]; change svCount (boxD h n) t ≤ svCount (boxD h 0) t + svCount (boxD h n) t + 1; omega
  have hm' : 0<m := Nat.pos_of_ne_zero hm
  let L := boxD h m
  let R := boxD (fun j => h (m+j)) n
  let pL := pick (Fin.castAdd n : Fin m→Fin (m+n))
  let pR := pick (Fin.natAdd m : Fin n→Fin (m+n))
  let cut : BoxE (m+n)→ₗ[ℝ] ℝ := PiLp.projₗ 2 (fun _ : Fin (m+n) => ℝ) (⟨m-1,by omega⟩ : Fin (m+n))
  let P := (((lowRead L t).comp pL).prod ((lowRead R t).comp pR)).prod cut
  have H := actual_K_upper (boxD h (m+n)) t P (by
    intro x hx hP
    have hl : lowRead L t (pL x)=0 := congrArg (fun p => p.1.1) hP
    have hr : lowRead R t (pR x)=0 := congrArg (fun p => p.1.2) hP
    have hz : x ⟨m-1,by omega⟩=0 := congrArg Prod.snd hP
    rw [norm_cut m n x,norm_cut m n (boxD h (m+n) x),row_left,row_right h hm' n x hz,mul_add]
    change _*‖pL x‖^2+_*‖pR x‖^2<‖L (pL x)‖^2+‖R (pR x)‖^2
    by_cases zl : pL x=0
    · have nz : pR x≠0 := by
        intro zr
        have e := norm_cut m n x
        change ‖x‖^2=‖pL x‖^2+‖pR x‖^2 at e
        simp only [zl,zr,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,add_zero] at e
        exact hx (norm_eq_zero.mp (by nlinarith))
      simpa only [zl,map_zero,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,zero_add] using gap R ht (pR x) hr nz
    · apply add_lt_add_of_lt_of_le (gap L ht (pL x) hl zl)
      by_cases zr : pR x=0
      · simp [zr]
      · exact (gap R ht (pR x) hr zr).le)
  simpa only [Module.finrank_prod,Module.finrank_pi,Module.finrank_self,svCount,Low,L,R] using H

def K (n : ℕ) (t : ℝ) (xs : List ℝ) : ℝ := svCount (boxD (hop xs) n) t

theorem box_congr (N : ℕ) {h g : ℕ→ℝ} (hh : ∀i<N,h i=g i) : boxD h N=boxD g N := by
  ext x i
  change h i*_+_=g i*_+_
  rw [hh i i.isLt]

theorem count_cut (m n : ℕ) {t : ℝ} (ht : 0≤t) (xs : List ℝ) :
    K (m+n) t xs ≤ K m t xs+K n t (xs.drop m)+1 := by
  have he : (fun j => hop xs (m+j))=hop (xs.drop m) := by
    funext j; simp [hop,List.getElem?_drop]
  have H := cut_upper (hop xs) m n ht
  rw [he] at H
  unfold K; exact_mod_cast H
end C186T
