/- SPDX-License-Identifier: Apache-2.0 -/
module
public import C186G.Upper
public import C186T.Limit

@[expose] public section

noncomputable section
namespace C186Q
open C186B C186L C186T U8V Finset Module
private theorem gap {N : ℕ} (T : BoxE N→ₗ[ℝ]BoxE N) {t : ℝ} (ht : 0≤t)
    (x : BoxE N) (van : lowRead T t x=0) (hx : x≠0) : t^2*‖x‖^2<‖T x‖^2 := by
  by_contra! h
  rw [singular_energy,←frame_norm T x] at h
  have z := no_low_coordinates _ _ _ ht h (fun i hi => congrFun van (⟨i,hi⟩ : Low T t))
  apply hx; apply (svFrame T).repr.injective; rw [map_zero]; ext i
  exact z i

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


private def lowPut {N : ℕ} (T : BoxE N →ₗ[ℝ] BoxE N) (t : ℝ) :
    (Low T t → ℝ) →ₗ[ℝ] BoxE N := by
  classical
  exact (svFrame T).repr.symm.toLinearEquiv.toLinearMap.comp
    ((WithLp.linearEquiv 2 ℝ (SI (BoxE N) → ℝ)).symm.toLinearMap.comp
    (zeroExtend (fun i : SI (BoxE N) => T.singularValues i ≤ t)))

private theorem put_coord {N : ℕ} (T : BoxE N →ₗ[ℝ] BoxE N) (t : ℝ)
    (z : Low T t → ℝ) (i : SI (BoxE N)) : (svFrame T).repr (lowPut T t z) i =
    if h:T.singularValues i ≤ t then z ⟨i,h⟩ else 0 := by
  unfold lowPut; simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toLinearEquiv, LinearIsometryEquiv.apply_symm_apply]; rfl

private theorem put_inj {N : ℕ} (T : BoxE N →ₗ[ℝ] BoxE N) (t : ℝ) (z : Low T t → ℝ)
    (hz : lowPut T t z=0) : z=0 := by
  funext i; have H := put_coord T t z i.1
  rw [hz,map_zero,dite_eq_left i.2] at H; exact H.symm

private theorem put_energy {N : ℕ} (T : BoxE N →ₗ[ℝ] BoxE N) (t : ℝ) (_ht : 0≤t)
    (z : Low T t → ℝ) : ‖T (lowPut T t z)‖^2 ≤ t^2*‖lowPut T t z‖^2 := by
  rw [singular_energy,←frame_norm T (lowPut T t z)]
  apply pure_low_energy (I:=SI (BoxE N)) _ _ _ (fun i=>T.singularValues_nonneg i)
  intro i hi; rw [put_coord,dite_eq_right (not_le_of_gt hi)]

private def glue {m n : ℕ} : BoxE m × BoxE n →ₗ[ℝ] BoxE (m+n) where
  toFun v := WithLp.toLp 2 (Fin.addCases (fun i=>v.1 i) (fun j=>v.2 j))
  map_add' x y := by ext i; refine Fin.addCases ?_ ?_ i <;> intro j <;> simp
  map_smul' c x := by ext i; refine Fin.addCases ?_ ?_ i <;> intro j <;> simp

private theorem glue_left {m n : ℕ} (x : BoxE m) (y : BoxE n) :
    pick (Fin.castAdd n) (glue (x,y))=x := by ext i; simp [pick,glue]

private theorem glue_right {m n : ℕ} (x : BoxE m) (y : BoxE n) :
    pick (Fin.natAdd m) (glue (x,y))=y := by ext i; simp [pick,glue]

/-- Repair a cut at a price of one level in the reverse direction as well.
The threshold is inclusive: no exclusion of cutoff atoms. -/
theorem cut_lower (h : ℕ→ℝ) (m n : ℕ) {t : ℝ} (ht : 0≤t) :
    svCount (boxD h m) t + svCount (boxD (fun j => h (m+j)) n) t ≤
    svCount (boxD h (m+n)) t + 1 := by
  classical
  by_cases hm : m=0
  · subst m
    have hz : svCount (boxD h 0) t=0 := by
      apply Nat.le_zero.mp
      apply (Fintype.card_subtype_le _).trans
      simp [BoxE]
    rw [hz,Nat.zero_add,Nat.zero_add]; simp
  let L := boxD h m
  let R := boxD (fun j => h (m+j)) n
  let T := boxD h (m+n)
  let J := glue.comp ((lowPut L t).prodMap (lowPut R t))
  let cut : BoxE (m+n)→ₗ[ℝ] ℝ := PiLp.projₗ 2 (fun _ : Fin (m+n) => ℝ) ⟨m-1,by omega⟩
  let P := ((lowRead T t).prod cut).comp J
  have inj : Function.Injective P := by
    apply LinearMap.ker_eq_bot.mp; apply LinearMap.ker_eq_bot'.mpr
    intro z hz
    let x := J z
    have hl : pick (Fin.castAdd n) x=lowPut L t z.1 := glue_left _ _
    have hr : pick (Fin.natAdd m) x=lowPut R t z.2 := glue_right _ _
    have h0 : lowRead T t x=0 := congrArg Prod.fst hz
    have hc : x ⟨m-1,by omega⟩=0 := congrArg Prod.snd hz
    have hx : x=0 := by
      by_contra hn
      have contra := gap T ht x h0 hn
      change t^2*‖x‖^2 < ‖boxD h (m+n) x‖^2 at contra
      rw [norm_cut m n x,norm_cut m n (boxD h (m+n) x),row_left,
        row_right h (by omega) n x hc,hl,hr,mul_add] at contra
      exact (not_lt_of_ge (add_le_add (put_energy L t ht z.1) (put_energy R t ht z.2))) contra
    rw [hx,map_zero] at hl hr
    exact Prod.ext (put_inj L t _ hl.symm) (put_inj R t _ hr.symm)
  simpa only [finrank_prod,finrank_pi,finrank_self,Low,svCount,L,R,T] using
    LinearMap.finrank_le_finrank_of_injective (f:=P) inj

theorem K_cap (N : ℕ) (t : ℝ) (xs : List ℝ) : 0 ≤ K N t xs ∧ K N t xs ≤ N := by
  constructor
  · exact Nat.cast_nonneg _
  · unfold K; exact_mod_cast (show svCount (boxD (hop xs) N) t ≤ N from
      (Fintype.card_subtype_le _).trans (by simp [BoxE]))

theorem count_defect (m n : ℕ) {t : ℝ} (ht : 0≤t) (xs : List ℝ) :
    |K (m+n) t xs - (K m t xs+K n t (xs.drop m))| ≤ 1 := by
  have h := cut_lower (hop xs) m n ht
  have he : (fun j => hop xs (m+j))=hop (xs.drop m) := by
    funext j; simp [hop,List.getElem?_drop]
  rw [he] at h
  have e : K m t xs+K n t (xs.drop m) ≤ K (m+n) t xs+1 := by
    unfold K; exact_mod_cast h
  exact abs_le.mpr ⟨by linarith, by linarith [count_cut m n ht xs]⟩
end C186Q
