module
public import C186AW.Activation

@[expose] public section


/-! A genuinely sampled finite shared-threshold cylinder with one
enclosing top root and any requested number of complete consecutive
prefixes. Its finite lower is not the typical large-horizon exponent. -/
namespace C186AW
open Set MeasureTheory ProbabilityTheory C186AR C186AL C186AS C186AT
open scoped Classical ENNReal BigOperators C186AR C186AS
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 6700000
local instance stripPrimeTwo : Fact (Nat.Prime 2) := ⟨by decide⟩

def firstLevel {R : ℕ} (d : 0<R) : Fin (R+1) := ⟨1,by omega⟩

def stripBand (C : Config R) (d : 0<R) (n k : ℕ) : Set ℝ :=
  if k=0 ∨ k=n*C.width then Icc 0 (C.rates (Fin.last R):ℝ)
  else if C.width∣k then Ioc (C.rates (firstLevel d):ℝ) (C.rates 0:ℝ)
  else Ioc (C.rates 0:ℝ) 1

def stripGeometry (C : Config R) (d : 0<R) (n : ℕ) : Set Geometry :=
  {u | ∀ k : Fin (n*C.width+1),u (k.val:ℤ)∈stripBand C d n k.val}

private theorem strip_band_meas (C : Config R) (d : 0<R) (n k : ℕ) :
    MeasurableSet (stripBand C d n k) := by
  unfold stripBand
  split <;> first | exact measurableSet_Icc | split <;> exact measurableSet_Ioc

theorem strip_geometry_meas (C : Config R) (d : 0<R) (n : ℕ) :
    MeasurableSet (stripGeometry C d n) := by
  have e : stripGeometry C d n=⋂ k : Fin (n*C.width+1),
      (fun u : Geometry=>u (k.val:ℤ)) ⁻¹' stripBand C d n k.val := by
    ext u
    simp [stripGeometry]
  rw [e]
  exact MeasurableSet.iInter fun k=>(measurable_pi_apply (k.val:ℤ)) (strip_band_meas C d n k.val)

private theorem all_le_unit (ρ : UnitRate) : Icc 0 (ρ:ℝ) ⊆ Icc (0:ℝ) 1 :=
  fun _ h=>⟨h.1,h.2.trans ρ.2.2⟩

private theorem band_in_unit (C : Config R) (d : 0<R) (n k : ℕ) :
    stripBand C d n k⊆Icc 0 1 := by
  unfold stripBand
  split
  · exact all_le_unit _
  · split
    · exact fun _ h=>⟨(C.rates (firstLevel d)).2.1.trans h.1.le,h.2.trans (C.rates 0).2.2⟩
    · exact fun _ h=>⟨(C.rates 0).2.1.trans h.1.le,h.2⟩

/-- The original shared uniforms give one product over sites, never
an independent product over the nested levels at a site. -/
theorem actual_strip_geometry_mass (C : Config R) (d : 0<R) (n : ℕ) :
    uniformLine (stripGeometry C d n)=∏ k : Fin (n*C.width+1),volume (stripBand C d n k.val) := by
  let t := n*C.width
  let f (k : Fin (t+1)) : ℤ := k.val
  have inj : Function.Injective f := by
    intro i j e
    apply Fin.ext
    change (i.val:ℤ)=(j.val:ℤ) at e
    exact_mod_cast e
  let F (u : Geometry) (k : Fin (t+1)) : ℝ := u (f k)
  let A : Set (Fin (t+1)→ℝ) := Set.univ.pi (fun k=>stripBand C d n k.val)
  have mF : Measurable F := Measurable.of_eval (fun _=>measurable_pi_apply _)
  have mA : MeasurableSet A := MeasurableSet.pi Set.countable_univ (fun _ _=>strip_band_meas _ _ _ _)
  have e : F ⁻¹' A=stripGeometry C d n := by
    ext u
    simp [F,f,A,stripGeometry,t]
  rw [←e,←Measure.map_apply mF mA]
  change ((iid ℤ unitUniform).map (fun u k=>u (f k))) A=_
  rw [iid_read unitUniform inj,iid,Measure.infinitePi_eq_pi]
  unfold A
  rw [Measure.pi_pi (fun _=>unitUniform)]
  apply Finset.prod_congr rfl
  intro k _
  rw [unitUniform,Measure.restrict_apply (strip_band_meas _ _ _ _),inter_eq_left.mpr (band_in_unit _ _ _ _)]

theorem actual_strip_geometry_pos (C : Config R) (d : 0<R) (n : ℕ)
    (gap : (C.rates (firstLevel d):ℝ)<(C.rates 0:ℝ)) (top : (C.rates 0:ℝ)<1) :
    0<uniformLine (stripGeometry C d n) := by
  rw [actual_strip_geometry_mass]
  rw [pos_iff_ne_zero,Finset.prod_ne_zero_iff]
  intro k _
  apply ne_of_gt
  unfold stripBand
  split
  · rw [Real.volume_Icc,sub_zero,ENNReal.ofReal_pos]
    exact C.topPositive
  · split
    · rw [Real.volume_Ioc,ENNReal.ofReal_pos]
      exact sub_pos.mpr gap
    · rw [Real.volume_Ioc,ENNReal.ofReal_pos]
      exact sub_pos.mpr top

def stripStart (S n : ℕ) (i : Fin n) : ℤ := (i.val*S:ℕ)

private theorem strip_start_inj (S n : ℕ) (hs : 0<S) : Function.Injective (stripStart S n) := by
  intro i j e
  apply Fin.ext
  change ((i.val*S:ℕ):ℤ)=((j.val*S:ℕ):ℤ) at e
  have h : i.val*S=j.val*S := by exact_mod_cast e
  exact Nat.eq_of_mul_eq_mul_right hs h

private theorem marker_supplies_table (C : Config R) (d : 0<R) (n : ℕ)
    {u : Geometry} (g : u∈stripGeometry C d n) (k : ℕ) (hk : k≤n*C.width) (j : Fin (R+1)) :
    marker (C.rates j) u (k:ℤ)=
      decide (k=0 ∨ k=n*C.width ∨ j=0 ∧ C.width∣k) := by
  have h := g ⟨k,by omega⟩
  change u (k:ℤ)∈stripBand C d n k at h
  by_cases endp : k=0 ∨ k=n*C.width
  · rw [stripBand,ite_eq_left endp] at h
    have le : u (k:ℤ)≤(C.rates j:ℝ) := h.2.trans (C.descending j (Fin.last R) (Fin.le_last j))
    have yes : k=0 ∨ k=n*C.width ∨ j=0 ∧ C.width∣k := endp.elim Or.inl (fun h=>Or.inr (Or.inl h))
    simp only [marker,le,yes,decide_true]
  · rw [stripBand,ite_eq_right endp] at h
    by_cases divs : C.width∣k
    · rw [ite_eq_left divs] at h
      by_cases j0 : j=0
      · subst j
        simp [marker,h.2,endp,divs]
      · have jd : firstLevel d≤j := by
          change 1≤j.val
          have e : j.val≠0 := fun e=>j0 (Fin.ext e)
          omega
        have no : ¬u (k:ℤ)≤(C.rates j:ℝ) :=
          not_le_of_gt ((C.descending (firstLevel d) j jd).trans_lt h.1)
        rcases not_or.mp endp with ⟨kl,kr⟩
        simp [marker,no,kl,kr,j0]
    · rw [ite_eq_right divs] at h
      have no : ¬u (k:ℤ)≤(C.rates j:ℝ) :=
        not_le_of_gt ((C.descending 0 j (Fin.zero_le j)).trans_lt h.1)
      rcases not_or.mp endp with ⟨kl,kr⟩
      simp [marker,no,kl,kr,divs]

private theorem strips_same_shape (C : Config R) (d : 0<R) (n : ℕ)
    {u v : Geometry} (g : u∈stripGeometry C d n) (g' : v∈stripGeometry C d n) :
    shapeOf C.rates u 0 ((n*C.width:ℕ):ℤ)=shapeOf C.rates v 0 ((n*C.width:ℕ):ℤ) := by
  have t : (((n*C.width:ℕ):ℤ)-0).toNat=n*C.width := by rw [sub_zero,Int.toNat_natCast]
  unfold shapeOf
  rw [t]
  unfold shapeAt
  congr 1
  funext j k
  rw [zero_add,marker_supplies_table C d n g _ (Nat.le_of_lt_succ k.isLt),
    marker_supplies_table C d n g' _ (Nat.le_of_lt_succ k.isLt)]

private theorem strip_prefix_fits (C : Config R) (d : 0<R) (n : ℕ)
    {u : Geometry} (g : u∈stripGeometry C d n) (i : Fin n) :
    CompletePrefix C u (stripStart C.width n i) ∧
      rootAt C u (stripStart C.width n i)=some ((0:ℤ),((n*C.width:ℕ):ℤ)) := by
  let S := C.width
  let s := i.val*S
  let T := n*S
  have sn : s<T := Nat.mul_lt_mul_of_pos_right i.isLt C.positiveWidth
  have send : s+S≤T := by
    change i.val*S+S≤n*S
    rw [←Nat.succ_mul]
    exact Nat.mul_le_mul_right _ i.isLt
  have dp : S ∣ s := ⟨i.val,by dsimp [s];ring⟩
  have start : bottomMark C u (s:ℤ)=true := by
    change marker (C.rates 0) u (s:ℤ)=true
    rw [marker_supplies_table C d n g _ sn.le]
    change C.width∣s at dp
    simp [dp]
  have inside_off (z : ℤ) (zz : z∈Ioo (s:ℤ) ((s:ℤ)+(S:ℤ))) :
      bottomMark C u z=false := by
    have z0 : 0≤z := (Int.natCast_nonneg _).trans zz.1.le
    have ze : (z.toNat:ℤ)=z := Int.toNat_of_nonneg z0
    have zn : z.toNat<T := by
      exact_mod_cast (show (z.toNat:ℤ)<(T:ℤ) from ze.symm ▸ (zz.2.trans_le (by exact_mod_cast send)))
    have no : ¬S∣z.toNat := by
      rintro ⟨j,hj⟩
      have le : i.val<j := by
        by_contra! ne
        have b := Nat.mul_le_mul_right S ne
        rw [Nat.mul_comm j S,←hj] at b
        have b' : (z.toNat:ℤ)≤(s:ℤ) := by exact_mod_cast b
        exact zz.1.not_ge (ze ▸ b')
      have b := Nat.mul_le_mul_right S le
      rw [Nat.succ_mul,Nat.mul_comm j S,←hj] at b
      have b' : (((s+S):ℕ):ℤ)≤(z.toNat:ℤ) := by exact_mod_cast b
      rw [ze,Nat.cast_add] at b'
      exact zz.2.not_ge b'
    have nz : z.toNat≠0 := by
      have q : (0:ℤ)<z := (Int.natCast_nonneg _).trans_lt zz.1
      omega
    change marker (C.rates 0) u z=false
    rw [←ze,marker_supplies_table C d n g _ zn.le]
    change ¬C.width∣z.toNat at no
    have neq : z.toNat≠n*C.width := zn.ne
    simp [no,nz,neq]
  have top_ne : (Fin.last R : Fin (R+1))≠0 := fun z=>by
    have n := congrArg Fin.val z
    change R=0 at n
    omega
  have root : rootAt C u (s:ℤ)=some (0,(T:ℤ)) := by
    apply cellAt_some.mpr
    refine ⟨Int.natCast_nonneg _,by exact_mod_cast sn,?_,?_,?_⟩
    · change marker (C.rates (Fin.last R)) u ((0:ℕ):ℤ)=true
      rw [marker_supplies_table C d n g _ (Nat.zero_le _)]
      simp
    · rw [marker_supplies_table C d n g _ (show T≤n*C.width from le_rfl)]
      simp [T,S]
    · intro z zl zr
      have ze : (z.toNat:ℤ)=z := Int.toNat_of_nonneg zl.le
      have zt : z.toNat<T := by exact_mod_cast (show (z.toNat:ℤ)<(T:ℤ) from ze.symm ▸ zr)
      have z0 : z.toNat≠0 := by omega
      rw [←ze,marker_supplies_table C d n g _ zt.le]
      simp [zt.ne,z0,top_ne,T,S] 
  exact ⟨⟨start,inside_off⟩,root⟩

/-- Concrete physical positive-mass native geometry and arbitrary
depth activation on an entire true sampled enclosing root. Every
requested prefix is its actual physical marked output. -/
theorem actual_sparse_strip_activation (C : Config R) (d : 0<R) (n : ℕ)
    (gap : (C.rates (firstLevel d):ℝ)<(C.rates 0:ℝ)) (top : (C.rates 0:ℝ)<1)
    {q : ℕ} (hq : 0<q) (hS : C.width=2^q) (bit : BinaryRead q) (hb : bit≠0)
    {E : Set (Fin n→Bool)} (mE : MeasurableSet E) :
    ∃ c : Shape R,0<(shapeActive C c).certified ∧
      let a := actualFields q hq C.width hS
      let μ := sparseLaw C (flaggedWordLaw a bit) (unflaggedCodeLaw a bit)
      (ENNReal.ofReal ((shapeActive C c).certified*flagP C.s) *
          (Measure.pi (fun _ : Fin n=>startCoin (pureUnit C.width C.positiveWidth))) E) *
        (∏ k : Fin (n*C.width+1),volume (stripBand C d n k.val)) ≤
        μ {z | (fun i=>prefixObserved C z (stripStart C.width n i))∈E} := by
  let G := stripGeometry C d n
  have p : 0<uniformLine G := actual_strip_geometry_pos C d n gap top
  have gn : G.Nonempty := by
    by_contra! no
    rw [no,measure_empty] at p
    exact (lt_irrefl _ p)
  obtain ⟨v,vg⟩ := gn
  let c := shapeOf C.rates v 0 ((n*C.width:ℕ):ℤ)
  refine ⟨c,(shapeActive C c).positive,?_⟩
  dsimp only
  rw [←actual_strip_geometry_mass C d n]
  exact native_geometry_sparse_prefix_lower C hq hS bit hb
    (strip_start_inj C.width n C.positiveWidth) 0 (n*C.width:ℕ) (strip_geometry_meas C d n)
    (fun u gu i=>(strip_prefix_fits C d n gu i).1)
    (fun u gu i=>(strip_prefix_fits C d n gu i).2)
    (fun u gu=>by rw [strips_same_shape C d n gu vg]) mE

private theorem original_first_threshold_gap {H S R : ℕ} (S0 : 0<S) (SH : S<H) (d : 0<R) :
    (actualThreshold S0 SH.le R (firstLevel d):ℝ) <
      (actualThreshold S0 SH.le R 0:ℝ) := by
  rw [actualThreshold_bottom]
  apply one_div_lt_one_div_of_lt (show (0:ℝ)<S by exact_mod_cast S0)
  unfold markerLength
  have base : (1:ℝ)<(H:ℝ)/(S:ℝ) := (lt_div_iff₀ (by exact_mod_cast S0)).mpr (by
    rw [one_mul]
    exact_mod_cast SH)
  have exp : 0<((firstLevel d).val:ℝ)/(R:ℝ) := by
    rw [show (firstLevel d).val=1 from rfl,Nat.cast_one]
    exact div_pos one_pos (by exact_mod_cast d)
  exact lt_mul_of_one_lt_right (by exact_mod_cast S0) (Real.one_lt_rpow base exp)

/-- In the literal original parameterization, an arbitrary finite
number of adjacent complete physical sparse prefixes can all be
nontransparent zero with positive probability. No favorable random
geometry or positive activation probability is assumed in this result. -/
theorem original_sparse_all_zero_strict {H S R s q : ℕ} (S2 : 1<S) (SH : S<H)
    (d : 0<R) (s0 : 0<s) (δ : UnitRate) (hp : flagP s=(δ:ℝ)/(S:ℝ)^3)
    {b η : ℝ} (b0 : 0<b) (b1 : b<1) (η0 : 0≤η)
    (hq : 0<q) (hS : S=2^q) (n : ℕ) :
    let C := originalConfig H S R s (by omega) SH.le s0 δ hp b η b0 b1 η0
    let M := originalEightMarked C q hq hS (nativeBinaryRead q hq)
    0<M.law {z | ∀ i : Fin n,prefixObserved C z (stripStart S n i)=true} := by
  dsimp only
  let C := originalConfig H S R s (by omega) SH.le s0 δ hp b η b0 b1 η0
  let bit := nativeBinaryRead q hq
  let a := actualFields q hq C.width hS
  let E : Set (Fin n→Bool) := {f | ∀ i,f i=true}
  have mE : MeasurableSet E := (Set.toFinite E).measurableSet
  have cc : (C.rates 0:ℝ)<1 := by
    rw [C.bottom]
    change 1/(S:ℝ)<1
    apply (div_lt_one (show (0:ℝ)<S by exact_mod_cast C.positiveWidth)).mpr
    exact_mod_cast S2
  have g : (C.rates (firstLevel d):ℝ)<(C.rates 0:ℝ) :=
    original_first_threshold_gap C.positiveWidth SH d
  obtain ⟨shape,sh,lower⟩ := actual_sparse_strip_activation C d n g cc hq hS bit
    (nativeBinaryRead_nonzero q hq) mE
  have mass : 0<(Measure.pi (fun _ : Fin n=>startCoin (pureUnit C.width C.positiveWidth))) E := by
    have e : E=Set.univ.pi (fun _ : Fin n=>({true}:Set Bool)) := by
      ext f
      simp [E]
    rw [e,Measure.pi_pi (fun _=>startCoin (pureUnit C.width C.positiveWidth)),Finset.prod_const]
    have p : 0<(startCoin (pureUnit C.width C.positiveWidth)) {true} := by
      have Q := startCoin_true (pureUnit C.width C.positiveWidth)
      have width_pos_real : 0 < (C.width : ℝ) := by exact_mod_cast C.positiveWidth
      have pr : 0<(1:ℝ)/(2*(C.width:ℝ)) := by positivity
      exact lt_of_not_ge fun no=>by
        have zz : startCoin (pureUnit C.width C.positiveWidth) {true}=0 :=
          le_antisymm no bot_le
        change ((startCoin (pureUnit C.width C.positiveWidth)) {true}).toReal =
          1/(2*(C.width:ℝ)) at Q
        rw [zz,ENNReal.toReal_zero] at Q
        exact pr.ne' Q.symm
    exact pos_iff_ne_zero.mpr (pow_ne_zero _ p.ne')
  have gg : 0<∏ k : Fin (n*C.width+1),volume (stripBand C d n k.val) := by
    rw [←actual_strip_geometry_mass C d n]
    exact actual_strip_geometry_pos C d n g cc
  have r : 0<ENNReal.ofReal ((shapeActive C shape).certified*flagP C.s) :=
    ENNReal.ofReal_pos.mpr (mul_pos sh (by unfold flagP;positivity))
  have product (x y : ℝ≥0∞) (xp : 0<x) (yp : 0<y) : 0<x*y :=
    pos_iff_ne_zero.mpr (mul_ne_zero xp.ne' yp.ne')
  exact (product _ _ (product _ _ r mass) gg).trans_le lower

end
end C186AW
