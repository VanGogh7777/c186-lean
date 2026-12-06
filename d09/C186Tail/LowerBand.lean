module
public import C186Tail.Separated

@[expose] public section

/-! The lower environmental threshold for the original calibrated
material. One true mixing defect is paid per physically separated
finite block, never multiplied as though the masks were iid. -/
noncomputable section
namespace C186Tail
open Classical Finset MeasureTheory C186AT C186DenseCost C186BD C186Pivot
open scoped ENNReal C186AR C186AS
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3900000

private def groupEvent (a : ℤ) (k g j : ℕ) (t s : ℝ) : Set BinaryLine :=
  {y | s<groupFraction a k g j t y}

private theorem group_event_reads {a : ℤ} {k g j : ℕ} {t s : ℝ}
    (y z : BinaryLine) (eq : ∀ x∈groupSites a k g j,y x=z x) :
    y∈groupEvent a k g j t s↔z∈groupEvent a k g j t s := by
  have E : (fun x : groupSites a k g j=>y x.val)=(fun x : groupSites a k g j=>z x.val) :=
    funext fun x=>eq x.val x.property
  change s<groupFraction a k g j t y↔s<groupFraction a k g j t z
  rw [←group_response_exact a k g j t y,←group_response_exact a k g j t z,E]

private theorem gap_before_group {k g D i j : ℕ} (gg : 2≤g)
    (gap : D≤(g-2)*labelWidth k) (apart : i+2≤j) :
    ((i+1)*g+2)*labelWidth k+D≤j*g*labelWidth k := by
  have t : ((i+1)*g+2)+(g-2)=(i+2)*g := by
    calc
      _ = (i+1)*g+g := by omega
      _ = (Nat.succ (i+1))*g := (Nat.succ_mul _ _).symm
      _ = _ := rfl
  have r := Nat.mul_le_mul_right (labelWidth k) (Nat.mul_le_mul_right g apart)
  rw [←t,Nat.add_mul] at r
  omega

private theorem native_heavy_set_cost {b₀ bstar ξ : ℝ}
    (b0 : 0<b₀) (b1 : b₀<1) (ξ1 : 1≤ξ) (bs : bstar∈Set.Icc (0:ℝ) 1)
    {N k g D c : ℕ} {a : ℤ} {t s p : ℝ} (kM : k∈scales N)
    (gp : 2≤g) (D0 : 0<D) (sep : D≤(g-2)*labelWidth k)
    (p0 : 0≤p) (p1 : p≤1)
    (one : ∀ j∈fullColors N k g c,
      (denseMixedMaterial b0 b1 ξ1 bs).real (groupEvent a k g j t s)≤p)
    (U : Finset ℕ) (sub : U⊆fullColors N k g c) :
    (denseMixedMaterial b0 b1 ξ1 bs).real (⋂ j∈U,groupEvent a k g j t s)≤
      p^U.card+(U.card:ℝ)*mixCharge b₀ bstar ξ D := by
  let μ := denseMixedMaterial b0 b1 ξ1 bs
  let A (j : ℕ) := groupEvent a k g j t s
  let C := mixCharge b₀ bstar ξ D
  have c0 : 0≤C := by have hb := bs.1; unfold C mixCharge C186Mixed.gain; positivity
  have AM (j : ℕ) (jc : j∈fullColors N k g c) : MeasurableSet (A j) := by
    unfold A groupEvent
    rw [group_fraction_is_many_bad (by omega : 0<g) (full_color_fit jc)]
    exact pad_event_measurable (one_scale_pad_support a N k t s _ kM)
  change μ.real (⋂ j∈U,A j)≤p^U.card+(U.card:ℝ)*C
  revert sub
  induction U using Finset.induction_on_max with
  | empty =>
    intro _
    simp
  | insert j U top ih =>
    intro sub
    have Usub : U⊆fullColors N k g c := fun _ hu=>sub (Finset.mem_insert_of_mem hu)
    have js := sub (Finset.mem_insert_self j U)
    have jm := AM j js
    let Sold := ⋂ i∈U,A i
    have mSold : MeasurableSet Sold := MeasurableSet.iInter (fun i=>
      MeasurableSet.iInter (fun hi=>AM i (Usub hi)))
    have nv : j∉U := fun jU=>(lt_irrefl _ (top j jU)).elim
    let cut : ℤ := a+((j*g*labelWidth k:ℕ):ℤ)-(D:ℤ)
    have l : readsLeft cut Sold := by
      intro y z hyz
      change (y∈⋂ i∈U,A i)↔(z∈⋂ i∈U,A i)
      simp only [Set.mem_iInter]
      constructor <;> intro h i hi
      · refine (group_event_reads y z ?_).1 (h i hi)
        intro x hx
        apply hyz
        have aI := (Finset.mem_filter.mp (Usub hi)).2
        have aJ := (Finset.mem_filter.mp js).2
        have lt := top i hi
        have G := gap_before_group gp sep (by omega : i+2≤j)
        have P := (group_support_bounds a x hx).2
        have Gz : ((((i+1)*g+2)*labelWidth k:ℕ):ℤ)+(D:ℤ)≤((j*g*labelWidth k:ℕ):ℤ) := by exact_mod_cast G
        dsimp only [cut]
        omega
      · refine (group_event_reads z y ?_).1 (h i hi)
        intro x hx
        apply (hyz x ?_).symm
        have aI := (Finset.mem_filter.mp (Usub hi)).2
        have aJ := (Finset.mem_filter.mp js).2
        have lt := top i hi
        have G := gap_before_group gp sep (by omega : i+2≤j)
        have P := (group_support_bounds a x hx).2
        have Gz : ((((i+1)*g+2)*labelWidth k:ℕ):ℤ)+(D:ℤ)≤((j*g*labelWidth k:ℕ):ℤ) := by exact_mod_cast G
        dsimp only [cut]
        omega
    have r : readsRight (cut+(D:ℤ)) (A j) := by
      intro y z hyz
      apply group_event_reads
      intro x hx
      apply hyz
      have P := (group_support_bounds a x hx).1
      dsimp only [cut]
      omega
    have E : (⋂ i∈insert j U,A i)=Sold∩A j := by
      ext y
      simp [Sold,Finset.mem_insert,and_comm]
    have H := native_fixed_material_rectangle b0 b1 ξ1 bs D0 mSold jm l r
    rw [E,Finset.card_insert_of_notMem nv,Nat.cast_succ,pow_succ]
    apply H.trans
    have B := ih Usub
    have E1 : μ.real (A j)≤p := one j js
    have aa := mul_le_mul B E1 measureReal_nonneg (by positivity : 0≤p^U.card+(U.card:ℝ)*C)
    have bb : ((U.card:ℝ)*C)*p≤(U.card:ℝ)*C := by
      apply mul_le_of_le_one_right (by positivity) p1
    nlinarith only [aa,bb]

theorem original_one_scale_lower_band {b₀ bstar ξ : ℝ} (b0 : 0<b₀) (b1 : b₀<1)
    (bs : bstar∈Set.Icc (0:ℝ) 1) (ξ1 : 1≤ξ)
    {D N k g q K : ℕ} {a : ℤ} {t s v : ℝ} (D0 : 0<D)
    (g2 : 2≤g) (dist : D≤(g-2)*labelWidth k)
    (hk : k∈scales N) (qt : 0<q) (lt : 0<Real.log t)
    (gap : 0<(labelWidth k:ℝ)/Real.log t-2*(q:ℝ))
    (sp : 0<s) (rem : ((labelCount N k%g:ℕ):ℝ)≤s*(labelCount N k:ℝ)/2)
    (pack : (K:ℝ)≤s*(labelCount N k/g:ℕ)/8)
    (vp : 0<v) (base : 27*(g:ℝ)/(labelWidth k:ℝ)^2≤v)
    (fit : 2*v*(meshColors k q).card≤(s/8)*(g:ℝ)*
      (((labelWidth k:ℝ)/Real.log t-2*(q:ℝ))/(labelWidth k:ℝ))^4)
    (p1 : (meshColors k q).card*((g:ℝ)*108^2/v^2)≤1) :
    let μ := denseMixedMaterial b0 b1 ξ1 bs
    let p := (meshColors k q).card*((g:ℝ)*108^2/v^2)
    μ.real {y | s<badFraction a N k t y} ≤
      2*((labelCount N k/g:ℕ):ℝ)^K*(p^K+(K:ℝ)*mixCharge b₀ bstar ξ D) := by
  let μ := denseMixedMaterial b0 b1 ξ1 bs
  let p := (meshColors k q).card*((g:ℝ)*108^2/v^2)
  let C := mixCharge b₀ bstar ξ D
  let V (c : ℕ) := (fullColors N k g c).powersetCard K
  let A (U : Finset ℕ) := ⋂ j∈U,groupEvent a k g j t (s/8)
  let E (c : ℕ) := ⋃ U∈V c,A U
  have p0 : 0≤p := by unfold p; positivity
  have c0 : 0≤C := by have hb := bs.1; unfold C mixCharge C186Mixed.gain; positivity
  have fair : C186AJ.FairK μ 8 := (native_material_stationary_eight b0 b1
    (zero_le_one.trans ξ1) bs (zero_le_one.trans ξ1) originalDensePayload originalDensePayload_eight).2
  have each (c j : ℕ) (jc : j∈fullColors N k g c) :
      μ.real (groupEvent a k g j t (s/8))≤p := by
    have fits := full_color_fit jc
    have ca : (groupLabels g j).card=g := by
      rw [groupLabels,Nat.card_Ico,Nat.succ_mul,Nat.add_sub_cancel_left]
    have r := exact_eight_site_quartic_label_tail μ fair (a:=a) (N:=N) (k:=k) (t:=t) (s:=s/8)
      (groupLabels g j) qt lt gap vp (ca.symm ▸ base) (ca.symm ▸ fit)
    unfold groupEvent
    rw [group_fraction_is_many_bad (by omega : 0<g) fits]
    simpa only [ca,p] using r
  have some (c : ℕ) :
      μ.real (E c)≤((labelCount N k/g:ℕ):ℝ)^K*(p^K+(K:ℝ)*C) := by
    calc
      _ ≤ ∑ U∈V c,μ.real (A U) := measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _U∈V c,(p^K+(K:ℝ)*C) := by
        apply Finset.sum_le_sum
        intro U hU
        obtain ⟨us,sz⟩:=Finset.mem_powersetCard.mp hU
        have R := native_heavy_set_cost b0 b1 ξ1 bs hk g2 D0 dist p0 p1 (each c) U us
        simpa only [sz,C] using R
      _ = ((V c).card:ℝ)*(p^K+(K:ℝ)*C)  := by simp only [Finset.sum_const,nsmul_eq_mul]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have sz : (fullColors N k g c).card≤labelCount N k/g :=
          (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)
        have u : (V c).card≤(labelCount N k/g)^K := by
          unfold V
          rw [Finset.card_powersetCard]
          exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left sz _)
        exact_mod_cast u
  have cover : {y | s<badFraction a N k t y}⊆E 0∪E 1 := by
    intro y yy
    obtain ⟨c,cc,U,uv,all⟩ := original_many_bad_forces_heavy_groups y (by omega) sp.le rem pack yy
    have Y : y∈E c := Set.mem_iUnion₂.mpr ⟨U,uv,by
      simp only [A,Set.mem_iInter]
      exact all⟩
    have e : c=0∨c=1 := by omega
    rcases e with l|r
    · subst c; exact Or.inl Y
    · subst c; exact Or.inr Y
  calc
    _ ≤ μ.real (E 0∪E 1) := measureReal_mono (μ:=μ) cover (measure_ne_top μ _)
    _ ≤ μ.real (E 0)+μ.real (E 1) := measureReal_union_le _ _
    _ ≤ _ := (add_le_add (some 0) (some 1)).trans_eq (by ring)

end C186Tail
