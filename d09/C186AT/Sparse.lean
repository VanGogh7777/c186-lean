module
public import C186AT.Leaf

@[expose] public section


/-! Walsh cancellation for B251's actual stationary marked sparse field.
Only the leaf innovations factor given the native root flags. Across
roots flags factor; within a root only the one/two laws are used. -/
namespace C186AT
open Set Finset Filter MeasureTheory ProbabilityTheory C186AR C186AS C186AQ
open scoped Classical ENNReal C186AR C186AS
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 6100000

local instance sparsePrimeTwo : Fact (Nat.Prime 2) := ⟨by decide⟩

theorem same_root_right {C : Config D} {u : Geometry} {x y l r s : ℤ}
    (hx : rootAt C u x=some (l,r)) (hy : rootAt C u y=some (l,s)) : r=s := by
  obtain ⟨lx,xr,_,mr,rx⟩:=cellAt_some.mp hx
  obtain ⟨ly,ys,_,ms,ry⟩:=cellAt_some.mp hy
  rcases lt_trichotomy r s with e|e|e
  · have z := ry r (by omega) e
    rw [mr] at z
    contradiction
  · exact e
  · have z := rx s (by omega) e
    rw [ms] at z
    contradiction

theorem shapeRoute_distinct_marks (C : Config D) {c : Shape D} (ok : admissible c) {i j : ℕ}
    (hi : i < c.1) (hj : j < c.1) (hm : table c 0 i=true) (hn : table c 0 j=true) (ne : i≠j) :
    shapeRoute C.s C.s0 c i hi≠shapeRoute C.s C.s0 c j hj := by
  let p := parsedShape C.s C.s0 c ok
  have E : p.route i (Nat.zero_le _) hi≠p.route j (Nat.zero_le _) hj := by
    intro H
    apply ne
    have ii:=marker_leaf_starts_at_own_offset p (Nat.zero_le _) hi hm
    have jj:=marker_leaf_starts_at_own_offset p (Nat.zero_le _) hj hn
    exact ii.symm.trans ((congrArg p.left H).trans jj)
  have eqH (x : ℕ) (hx : x<c.1) :
      HEq (shapeRoute C.s C.s0 c x hx) (p.route x (Nat.zero_le _) hx) := by
    unfold shapeRoute shapeTree
    simp only [dite_eq_left ok,id_eq]
    exact cast_heq _ _
  intro H
  apply E
  exact eq_of_heq ((eqH i hi).symm.trans ((heq_of_eq H).trans (eqH j hj)))

theorem actual_bottom_on_table (C : Config D) {u : Geometry} {x l r : ℤ}
    (h : rootAt C u x=some (l,r)) (mx : bottomMark C u x=true) :
    table (shapeOf C.rates u l r) 0 (offset x l)=true := by
  have p := offset_lt_cell h
  have v := (cellAt_some.mp h).1
  rw [table_inside (Nat.zero_lt_succ D) (p.trans (Nat.lt_succ_self _))]
  have E : l+(offset x l:ℤ)=x := by unfold offset;omega
  change marker (C.rates 0) u (l+(offset x l:ℤ))=true
  rw [E]
  exact mx

theorem anchored_single_mean (C : Config D) {u : Geometry} {x l r : ℤ}
    (h : rootAt C u x=some (l,r)) (f : Bool → ℝ) :
    (∫ w,f (anchoredFlag C u w x) ∂tapedRoots C)=bmean (flagP C.s) f := by
  let c:=shapeOf C.rates u l r
  let F:=fun w : RootField C=>readTapeAt C w l c (offset x l)
  have E (w : RootField C) : anchoredFlag C u w x=F w := by simp [anchoredFlag,h,F,c]
  have mF : Measurable F := (measurable_of_finite (readRegister C c (offset x l))).comp
    ((measurable_pi_apply c).comp (measurable_pi_apply l))
  simp_rw [E]
  rw [←integral_map mF.aemeasurable (measurable_of_finite f).aestronglyMeasurable]
  have p : (tapedRoots C).map F=startCoin (flagRateUnit C) :=
    register_flag_law C l c _ (offset_lt_cell h)
  rw [p,coin_bmean]
  rfl

theorem anchored_pair_mean (C : Config D) {u : Geometry} {x y l r a b : ℤ}
    (hx : rootAt C u x=some (l,r)) (hy : rootAt C u y=some (a,b))
    (mx : bottomMark C u x=true) (my : bottomMark C u y=true) (ne : x≠y) (f g : Bool → ℝ) :
    (∫ w,f (anchoredFlag C u w x)*g (anchoredFlag C u w y) ∂tapedRoots C)=
      bmean (flagP C.s) f*bmean (flagP C.s) g := by
  by_cases h : l=a
  · subst a
    have E := same_root_right hx hy
    subst b
    let c:=shapeOf C.rates u l r
    let F:=fun w : RootRegister C c=>f (readRegister C c (offset x l) w)*g (readRegister C c (offset y l) w)
    have e (w : RootField C) : f (anchoredFlag C u w x)*g (anchoredFlag C u w y)=F (w l c) := by
      simp [anchoredFlag,hx,hy,F,c,readTapeAt]
    have m : Measurable (fun w : RootField C=>w l c) :=
      (measurable_pi_apply c).comp (measurable_pi_apply l)
    simp_rw [e]
    rw [←integral_map m.aemeasurable (measurable_of_finite F).aestronglyMeasurable,register_exact]
    have ne' : offset x l≠offset y l := by
      have ha := (cellAt_some.mp hx).1
      have hb := (cellAt_some.mp hy).1
      unfold offset
      omega
    have dis:=shapeRoute_distinct_marks C
      (actual_shape_admissible C.rates C.descending (cellAt_some.mp hx))
      (offset_lt_cell hx) (offset_lt_cell hy)
      (actual_bottom_on_table C hx mx) (actual_bottom_on_table C hy my) ne'
    exact rootRegister_pair_means C c (offset_lt_cell hx) (offset_lt_cell hy) dis f g
  · let c:=shapeOf C.rates u l r
    let d:=shapeOf C.rates u a b
    let F:=fun w : RootTape C=>f (readRegister C c (offset x l) (w c))
    let G:=fun w : RootTape C=>g (readRegister C d (offset y a) (w d))
    have i : iIndepFun (fun k (w : RootField C)=>w k) (tapedRoots C) :=
      iIndepFun_infinitePi (X:=fun _ (v : RootTape C)=>v) (fun _=>measurable_id)
    have mf : Measurable F := (measurable_of_finite (fun t=>f (readRegister C c (offset x l) t))).comp
      (measurable_pi_apply c)
    have mg : Measurable G := (measurable_of_finite (fun t=>g (readRegister C d (offset y a) t))).comp
      (measurable_pi_apply d)
    have o := (i.indepFun h).comp mf mg
    have e (w : RootField C) : F (w l)=f (anchoredFlag C u w x) := by
      simp [F,c,anchoredFlag,hx,readTapeAt]
    have e' (w : RootField C) : G (w a)=g (anchoredFlag C u w y) := by
      simp [G,d,anchoredFlag,hy,readTapeAt]
    have mF := (mf.comp (measurable_pi_apply l)).aestronglyMeasurable
      (μ:=tapedRoots C)
    have mG := (mg.comp (measurable_pi_apply a)).aestronglyMeasurable
      (μ:=tapedRoots C)
    have O := o.integral_mul_eq_mul_integral mF mG
    change (∫ w,F (w l)*G (w a) ∂tapedRoots C)=
      (∫ w,F (w l) ∂tapedRoots C)*(∫ w,G (w a) ∂tapedRoots C) at O
    simp_rw [e,e'] at O
    rw [O,anchored_single_mean C hx,anchored_single_mean C hy]

theorem maskedWalsh_integral_from_sparse_world (C : Config D)
    (Q₁ Q₀ : Measure (Grain C.width)) [IsProbabilityMeasure Q₁] [IsProbabilityMeasure Q₀] (s : Finset ℤ) :
    (∫ z,maskedWalsh s z ∂sparseLaw C Q₁ Q₀)=
      ∫ u,∫ v,maskedWalsh s (renderSparse C (u,v)) ∂innovationLaw C Q₁ Q₀ ∂uniformLine := by
  have M := (maskedWalsh_measurable s).comp (renderSparse_measurable C)
  have I : Integrable (fun w=>maskedWalsh s (renderSparse C w)) (sparseWorldLaw C Q₁ Q₀) := by
    apply Integrable.of_bound (C:=1) M.aestronglyMeasurable
    exact ae_of_all _ (fun w=>by
      change ‖maskedWalsh s (renderSparse C w)‖≤1
      rw [Real.norm_eq_abs,maskedWalsh,Finset.abs_prod]
      simpa using Finset.prod_le_prod₀ (s:=s)
        (f:=fun x=>|markSign (renderSparse C w x)|) (g:=fun _=>1)
        (fun _ _=>abs_nonneg _) (fun x _=>markSign_abs (renderSparse C w x)))
  unfold sparseLaw
  rw [integral_map (renderSparse_measurable C).aemeasurable (maskedWalsh_measurable s).aestronglyMeasurable]
  exact integral_prod _ I

theorem measured_sparse_conditional_groups (C : Config D)
    (Q₁ Q₀ : Measure (Grain C.width)) [IsProbabilityMeasure Q₁] [IsProbabilityMeasure Q₀]
    (u : Geometry) (s : Finset ℤ)
    (root : ∀ k : ℤ,∃ l r,rootAt C u k=some (l,r))
    (hn : s.Nonempty) (h8 : s.card ≤ 8)
    (small : ∀ (A : Finset (Fin C.width)),A.Nonempty → A.card ≤ 3 → ∀ f,leafMean C Q₁ Q₀ A f=0)
    (zero : ∀ (A : Finset (Fin C.width)),A.Nonempty → A.card ≤ 8 → bmean (flagP C.s) (leafMean C Q₁ Q₀ A)=0) :
    (∫ v,maskedWalsh s (renderSparse C (u,v)) ∂innovationLaw C Q₁ Q₀)=0 := by
  by_cases no : ∃ x∈s,geomLatest C x u=none
  · obtain ⟨x,hx,ex⟩:=no
    have e (v : Innovations C) : maskedWalsh s (renderSparse C (u,v))=0 := by
      apply Finset.prod_eq_zero hx
      unfold renderSparse paintZ
      change markSign (match geomLatest C x u with | none=>none | some k=>_)=0
      rw [ex]
      rfl
    simp_rw [e,integral_zero]
  · let own := fun x=>firstCandidate C x u
    have owner (x : ℤ) (hx : x∈s) : geomLatest C x u=some (own x) := by
      cases q : geomLatest C x u with
      | none => exact (no ⟨x,hx,q⟩).elim
      | some k => simp [own,firstCandidate,q]
    have actual (k : ℤ) (hk : k∈s.image own) : bottomMark C u k=true := by
      obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hk
      exact (latest_spec (owner x hx)).2.1
    have loc (x : ℤ) (hx : x∈s) : (own x) ≤ x ∧ x < own x+C.width :=
      mem_sleeve.mp (latest_spec (owner x hx)).1
    let idx (x : ℤ) : Fin C.width :=
      if H : offset x (own x) < C.width then ⟨offset x (own x),H⟩ else ⟨0,C.positiveWidth⟩
    have iv (x : ℤ) (hx : x∈s) : (idx x).val=offset x (own x) := by
      have h := loc x hx
      have H : offset x (own x) < C.width := by unfold offset;omega
      simp [idx,H]
    let I := s.image own
    let fibers (k : ℤ) := s.filter (fun x=>own x=k)
    let positions (k : ℤ) := (fibers k).image idx
    have inj (k : ℤ) : Set.InjOn idx (fibers k:Set ℤ) := by
      intro x hx y hy eq
      obtain ⟨hx,xk⟩:=Finset.mem_filter.mp hx
      obtain ⟨hy,yk⟩:=Finset.mem_filter.mp hy
      have H := congrArg Fin.val eq
      rw [iv x hx,iv y hy,xk,yk] at H
      have a := loc x hx
      have b := loc y hy
      unfold offset at H
      omega
    have count (k : ℤ) : (positions k).card=(fibers k).card :=
      Finset.card_image_of_injOn (inj k)
    have cc : (∑ k∈I,(positions k).card)=s.card := by
      simp_rw [count]
      symm
      exact Finset.card_eq_sum_card_fiberwise (fun i hi=>Finset.mem_image_of_mem _ hi)
    have ne (k : ℤ) (hk : k∈I) : (positions k).Nonempty := by
      obtain ⟨x,hx,hk'⟩:=Finset.mem_image.mp hk
      exact ⟨idx x,Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hx,hk'⟩)⟩
    have c8 (k : ℤ) : (positions k).card ≤ s.card := by
      rw [count];exact Finset.card_filter_le _ _
    have E (v : Innovations C) : maskedWalsh s (renderSparse C (u,v))=
        ∏ k∈I,leafRawWalsh (positions k) (anchoredFlag C u v.1 k) (v.2 k) := by
      unfold maskedWalsh
      rw [←Finset.prod_fiberwise_of_maps_to (t:=I) (g:=own)
        (fun i hi=>Finset.mem_image_of_mem _ hi)]
      apply Finset.prod_congr rfl
      intro k hk
      let flag := anchoredFlag C u v.1 k
      let sample := v.2 k
      change (∏ x∈fibers k,markSign (renderSparse C (u,v) x))=
        leafRawWalsh (positions k) flag sample
      have P (x : ℤ) (hx : x∈fibers k) :
          markSign (renderSparse C (u,v) x)=
            if flag||sample.1 then sign ((if flag then sample.2.1 else sample.2.2) (idx x)) else 0 := by
        obtain ⟨hx,xk⟩:=Finset.mem_filter.mp hx
        have O : geomLatest C x u=some k := by rw [←xk];exact owner x hx
        have b := iv x hx
        rw [xk] at b
        have hL : offset x k < C.width := by rw [←b];exact (idx x).isLt
        unfold renderSparse paintZ
        change markSign (match geomLatest C x u with
          | none=>none | some q=> if codeAt C (u,v) q then some (payloadAt C (u,v) q (offset x q)) else none)=_
        rw [O]
        unfold codeAt payloadAt
        by_cases f : flag || sample.1
        · have eqFin : (⟨offset x k,hL⟩:Fin C.width)=idx x := Fin.ext b.symm
          simp [flag,sample,f,markSign,valueAt,hL,eqFin]
        · simp [flag,sample,f,markSign]
      unfold leafRawWalsh
      by_cases f : flag||sample.1
      · rw [ite_eq_left f,ws,Finset.prod_image (inj k)]
        exact Finset.prod_congr rfl (fun x hx=>by rw [P x hx,ite_eq_left f])
      · rw [ite_eq_right f]
        obtain ⟨x,hx,hx'⟩:=Finset.mem_image.mp (ne k hk).choose_spec
        exact Finset.prod_eq_zero hx (by rw [P x hx,ite_eq_right f])
    have IV : Integrable (fun v : Innovations C=>maskedWalsh s (renderSparse C (u,v)))
        (innovationLaw C Q₁ Q₀) := by
      apply Integrable.of_bound (C:=1) (((maskedWalsh_measurable s).comp (renderSparse_measurable C)).comp
        (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      exact ae_of_all _ (fun v=>by
        change ‖maskedWalsh s (renderSparse C (u,v))‖≤1
        rw [Real.norm_eq_abs,maskedWalsh,Finset.abs_prod]
        simpa using Finset.prod_le_prod₀ (s:=s)
          (f:=fun x=>|markSign (renderSparse C (u,v) x)|) (g:=fun _=>1)
          (fun _ _=>abs_nonneg _) (fun x _=>markSign_abs (renderSparse C (u,v) x)))
    unfold innovationLaw at IV ⊢
    rw [integral_prod _ IV]
    simp_rw [E]
    have leaf (w : RootField C) :
      (∫ v,∏ k∈I,leafRawWalsh (positions k) (anchoredFlag C u w k) (v k)
          ∂leafFieldLaw C Q₁ Q₀)=
        ∏ k∈I,leafMean C Q₁ Q₀ (positions k) (anchoredFlag C u w k) := by
      unfold leafFieldLaw
      rw [iid_finite_coordinate_moments _ _ _ (fun _=>measurable_of_finite _)]
      simp_rw [leafRaw_mean]
    simp_rw [leaf]
    apply sparse_grouped_outer_cancel (tapedRoots C) I (fun k=>(positions k).card)
      (fun w k=>anchoredFlag C u w k) (fun k=>leafMean C Q₁ Q₀ (positions k))
      (hn.image own) (cc ▸ h8)
    · exact fun j jI h b=>small (positions j) (ne j jI) h b
    · intro j jI
      obtain ⟨l,r,h⟩:=root j
      rw [anchored_single_mean C h]
      exact zero (positions j) (ne j jI) ((c8 j).trans h8)
    · intro k hk j hj hne
      obtain ⟨l,r,h₁⟩:=root k
      obtain ⟨a,b,h₂⟩:=root j
      rw [anchored_pair_mean C h₁ h₂ (actual k hk) (actual j hj) hne,
        zero (positions k) (ne k hk) ((c8 k).trans h8),zero_mul]

theorem actual_sparse_eight_marked (C : Config D) (q : ℕ) (hq : 0 < q) (hS : C.width=2^q)
    (bit : BinaryRead q) (hb : bit≠0) (hp : flagP C.s=(C.delta:ℝ)/(C.width:ℝ)^3) :
    MarkWalsh8 (originalEightMarked C q hq hS bit).law := by
  let a:=actualFields q hq C.width hS
  intro s hn h8
  change (∫ z,maskedWalsh s z ∂sparseLaw C (flaggedWordLaw a bit) (unflaggedCodeLaw a bit))=0
  rw [maskedWalsh_integral_from_sparse_world]
  apply integral_eq_zero_of_ae
  filter_upwards [native_all_cells_finite (fun _ : Unit=>C.rates (Fin.last D)) (fun _=>C.topPositive)] with u hu
  have H (k : ℤ) : ∃ l r,rootAt C u k=some (l,r) := by
    obtain ⟨l,r,h⟩:=hu () k
    exact ⟨l,r,cellAt_some.mpr h⟩
  exact measured_sparse_conditional_groups C _ _ u s H hn h8
    (fun A=>native_leaf_conditioned_three C a bit hb A)
    (fun A h n=>native_leaf_reference_eight C a bit hb A h n hq hS hp)

end
end C186AT
