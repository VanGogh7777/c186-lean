module
public import C186Environment.OffContact
public import C186DenseCost.DenseChoice

@[expose] public section

/-! Actual off-contact pair fairness and spin-sum variance. This is
conditional on the original frozen source masks and not on their payloads. -/
noncomputable section
namespace C186Environment
open Set Finset MeasureTheory ProbabilityTheory C186AR C186AS C186AT C186AV C186BD C186Mixed C186DenseCost
open scoped Classical ENNReal C186AR C186AS
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5500000

private theorem moment_read_1 {S : ℕ} (Q : Measure (Grain S))
    (h : ∀ z : Fin S,∫ w,sign (w z) ∂Q=0) {i : ℕ} (hi : i<S) :
    ∫ w,sign (w i) ∂(Q.map cellPayload)=0 := by
  have m : Measurable (fun w : PhysicalPayload=>sign (w i)) :=
    (measurable_of_finite sign).comp (measurable_pi_apply i)
  rw [integral_map (measurable_of_finite (cellPayload (S:=S))).aemeasurable
    m.aestronglyMeasurable]
  simpa only [Function.comp_apply,cellPayload,valueAt,dite_eq_left hi] using h (⟨i,hi⟩:Fin S)

private theorem moment_read_2 {S : ℕ} (Q : Measure (Grain S))
    (h : ∀ i j : Fin S,i≠j→∫ w,sign (w i)*sign (w j) ∂Q=0)
    {i j : ℕ} (hi : i<S) (hj : j<S) (ne : i≠j) :
    ∫ w,sign (w i)*sign (w j) ∂(Q.map cellPayload)=0 := by
  have m (l : ℕ) : Measurable (fun w : PhysicalPayload=>sign (w l)) :=
    (measurable_of_finite sign).comp (measurable_pi_apply l)
  have mv : Measurable (fun w : PhysicalPayload=>sign (w i)*sign (w j)) :=
    (m i).mul (m j)
  rw [integral_map (measurable_of_finite (cellPayload (S:=S))).aemeasurable
    mv.aestronglyMeasurable]
  simpa only [Function.comp_apply,cellPayload,valueAt,dite_eq_left hi,dite_eq_left hj] using
    h (⟨i,hi⟩:Fin S) (⟨j,hj⟩:Fin S) (fun e=>ne (congrArg Fin.val e))

private theorem dense_source_1 (j : ℕ) (x : Fin (denseWidth j)) :
    ∫ w,sign (w x) ∂originalDensePayload j=0 := by
  simpa [moment,ws] using originalDensePayload_eight j ({x}:Finset (Fin (denseWidth j)))
    (by simp) (by simp)

private theorem dense_source_2 (j : ℕ) (x y : Fin (denseWidth j)) (ne : x≠y) :
    ∫ w,sign (w x)*sign (w y) ∂originalDensePayload j=0 := by
  simpa [moment,ws,Finset.prod_pair ne] using
    originalDensePayload_eight j ({x,y}:Finset (Fin (denseWidth j)))
      (by simp) (by simp [ne])

section
variable {b₀ ξ : ℝ} (b0 : 0<b₀) (b1 : b₀<1)
local instance : Fact (Nat.Prime 2) := ⟨by decide⟩

private def nativeLeafBranch (m : MaskGrid b0 b1 ξ) (j : ℕ×ℕ) (k : ℤ) :=
  if frozenFlag (sparseC b0 b1 ξ j) (m.2 j) k then sparseUpper b0 b1 ξ j else sparseLower b0 b1 ξ j

private theorem native_leaf_measure (m : MaskGrid b0 b1 ξ) (j : ℕ×ℕ) (k : ℤ) :
    leafOwnerLaw b0 b1 m j k=(nativeLeafBranch b0 b1 m j k).map cellPayload := by
  let C := sparseC b0 b1 ξ j
  let s := frozenFlag C (m.2 j) k
  let Q := sparseUpper b0 b1 ξ j
  let V := sparseLower b0 b1 ξ j
  change ((Q.prod V).map (cellPayload ∘ choosePayload s)) = (if s then Q else V).map cellPayload
  by_cases f : s
  · have A : choosePayload (S:=C.width) s=Prod.fst := by funext p; exact ite_eq_left f
    rw [A,ite_eq_left f,←Measure.map_map (measurable_of_finite cellPayload) measurable_fst,
      Measure.map_fst_prod,measure_univ,one_smul]
  · have A : choosePayload (S:=C.width) s=Prod.snd := by funext p; exact ite_eq_right f
    rw [A,ite_eq_right f,←Measure.map_map (measurable_of_finite cellPayload) measurable_snd,
      Measure.map_snd_prod,measure_univ,one_smul]

private theorem leaf_source_1 (m : MaskGrid b0 b1 ξ) (j : ℕ×ℕ) (k : ℤ)
    (x : Fin (sparseC b0 b1 ξ j).width) :
    ∫ w,sign (w x) ∂nativeLeafBranch b0 b1 m j k=0 := by
  let a := leafFields b0 b1 ξ j
  let bit := nativeBinaryRead (nativeDegree j.1) (native_degree_pos j.1)
  have h := native_frozen_leaf_walsh a bit (nativeBinaryRead_nonzero _ _)
    (frozenFlag (sparseC b0 b1 ξ j) (m.2 j) k) {x} (by simp) (by simp)
  change (∫ w,ws {x} w ∂nativeLeafBranch b0 b1 m j k)=0 at h
  simpa [ws] using h

private theorem leaf_source_2 (m : MaskGrid b0 b1 ξ) (j : ℕ×ℕ) (k : ℤ)
    (x y : Fin (sparseC b0 b1 ξ j).width) (ne : x≠y) :
    ∫ w,sign (w x)*sign (w y) ∂nativeLeafBranch b0 b1 m j k=0 := by
  exact native_short_frozen_pair_mean (leafFields b0 b1 ξ j)
    (nativeBinaryRead (nativeDegree j.1) (native_degree_pos j.1)) (nativeBinaryRead_nonzero _ _)
    (frozenFlag (sparseC b0 b1 ξ j) (m.2 j) k) ne

private theorem source_one (m : MaskGrid b0 b1 ξ) (D : ℕ) (x : ℤ) (o : Owner)
    (pos : OwnerPhysical b0 b1 (ξ:=ξ) D x o) :
    ∫ w,sign (w (physicalOffset o x)) ∂ownerLaw b0 b1 m o=0 := by
  rcases o with k|⟨j,k⟩|⟨j,k⟩
  · change ∫ w,sign (w 0) ∂(fairCoin.map pointPayload)=_
    have m : Measurable (fun w : PhysicalPayload=>sign (w 0)) :=
      (measurable_of_finite sign).comp (measurable_pi_apply 0)
    rw [integral_map (measurable_of_finite pointPayload).aemeasurable m.aestronglyMeasurable]
    change ∫ b,sign b ∂startCoin ⟨1/2,by norm_num,by norm_num⟩ = _
    rw [coin_bmean]
    norm_num [bmean,sign]
  · obtain ⟨_,lo,hi⟩:=pos
    have h : offset x k<denseWidth j := by unfold offset;omega
    exact moment_read_1 (originalDensePayload j) (dense_source_1 j) h
  · obtain ⟨_,lo,hi⟩:=pos
    have h : offset x k<(sparseC b0 b1 ξ j).width := by unfold offset;omega
    change ∫ w,sign (w (offset x k)) ∂leafOwnerLaw b0 b1 m j k=_
    rw [native_leaf_measure]
    exact moment_read_1 _ (leaf_source_1 b0 b1 m j k) h

private theorem source_two (m : MaskGrid b0 b1 ξ) (D : ℕ) (x y : ℤ) (o : Owner) (ne : x≠y)
    (h : OwnerPhysical b0 b1 (ξ:=ξ) D x o) (k : OwnerPhysical b0 b1 (ξ:=ξ) D y o) :
    ∫ w,sign (w (physicalOffset o x))*sign (w (physicalOffset o y)) ∂ownerLaw b0 b1 m o=0 := by
  rcases o with s|⟨j,s⟩|⟨j,s⟩
  · exact (ne (h.symm.trans k)).elim
  · obtain ⟨_,lo,hi⟩:=h
    obtain ⟨_,lo',hi'⟩:=k
    have hx : offset x s<denseWidth j := by unfold offset;omega
    have hy : offset y s<denseWidth j := by unfold offset;omega
    have g : offset x s≠offset y s := by unfold offset;omega
    exact moment_read_2 (originalDensePayload j) (dense_source_2 j) hx hy g
  · obtain ⟨_,lo,hi⟩:=h
    obtain ⟨_,lo',hi'⟩:=k
    have hx : offset x s<(sparseC b0 b1 ξ j).width := by unfold offset;omega
    have hy : offset y s<(sparseC b0 b1 ξ j).width := by unfold offset;omega
    have g : offset x s≠offset y s := by unfold offset;omega
    change ∫ w,sign (w (offset x s))*sign (w (offset y s)) ∂leafOwnerLaw b0 b1 m j s=_
    rw [native_leaf_measure]
    exact moment_read_2 _ (leaf_source_2 b0 b1 m j s) hx hy g

def offSpin (D : ℕ) (m : MaskGrid b0 b1 ξ) (x : ℤ) (w : FrozenFill b0 b1 ξ) : ℝ :=
  sign (materialCut b0 b1 ξ D false (frozenOldWorld b0 b1 m w) x)

def ownerSpin (D : ℕ) (m : MaskGrid b0 b1 ξ) (x : ℤ) (w : Owner→PhysicalPayload) : ℝ :=
  let o := windowOwner b0 b1 D m x
  sign (w o (physicalOffset o x))

theorem owner_spin_measurable (D : ℕ) (m : MaskGrid b0 b1 ξ) (x : ℤ) :
    Measurable (ownerSpin b0 b1 D m x) :=
  (measurable_of_finite sign).comp ((measurable_pi_apply _).comp (measurable_pi_apply _))

theorem off_spin_exact {D M : ℕ} {a x : ℤ} {m : MaskGrid b0 b1 ξ}
    (off : m∉nativeLongMaskEvent b0 b1 D a M) (lo : a≤x) (hi : x<a+(M:ℤ)) :
    offSpin b0 b1 D m x=ownerSpin b0 b1 D m x ∘ packOwners b0 b1 m := by
  funext w
  unfold offSpin ownerSpin
  rw [native_final_off_contact_owner b0 b1 off lo hi,read_owner_exact]
  rfl

private theorem owner_spin_mean {D M : ℕ} {a x : ℤ} {m : MaskGrid b0 b1 ξ}
    (off : m∉nativeLongMaskEvent b0 b1 D a M) (lo : a≤x) (hi : x<a+(M:ℤ)) :
    ∫ w,ownerSpin b0 b1 D m x w ∂Measure.infinitePi (ownerLaw b0 b1 m)=0 := by
  let o := windowOwner b0 b1 D m x
  let s := fun w : PhysicalPayload=>sign (w (physicalOffset o x))
  have ms : Measurable s := (measurable_of_finite sign).comp (measurable_pi_apply _)
  change ∫ w,s (w o) ∂Measure.infinitePi (ownerLaw b0 b1 m)=_
  rw [←integral_map (measurable_pi_apply o).aemeasurable ms.aestronglyMeasurable,
    Measure.infinitePi_map_eval]
  exact source_one b0 b1 m D x o (actual_stage_owner_physical b0 b1 off lo hi _)

theorem native_off_contact_spin_mean {D M : ℕ} {a x : ℤ} {m : MaskGrid b0 b1 ξ}
    (off : m∉nativeLongMaskEvent b0 b1 D a M) (lo : a≤x) (hi : x<a+(M:ℤ)) :
    ∫ w,offSpin b0 b1 D m x w ∂frozenFillLaw b0 b1 (ξ:=ξ)=0 := by
  let P := native_frozen_owner_chart b0 b1 m
  rw [off_spin_exact b0 b1 off lo hi]
  change ∫ w,ownerSpin b0 b1 D m x (packOwners b0 b1 m w) ∂frozenFillLaw b0 b1 (ξ:=ξ)=_
  rw [←integral_map P.measurable.aemeasurable
    (owner_spin_measurable b0 b1 D m x).aestronglyMeasurable,P.map_eq]
  exact owner_spin_mean b0 b1 off lo hi

theorem native_off_contact_distinct_spin_product {D M : ℕ} {a x y : ℤ} {m : MaskGrid b0 b1 ξ}
    (off : m∉nativeLongMaskEvent b0 b1 D a M) (ne : x≠y)
    (lo : a≤x) (hi : x<a+(M:ℤ)) (ly : a≤y) (hy : y<a+(M:ℤ)) :
    ∫ w,offSpin b0 b1 D m x w*offSpin b0 b1 D m y w ∂frozenFillLaw b0 b1 (ξ:=ξ)=0 := by
  let μ := Measure.infinitePi (ownerLaw b0 b1 m)
  let P := native_frozen_owner_chart b0 b1 m
  let o := windowOwner b0 b1 D m x
  let p := windowOwner b0 b1 D m y
  let s := fun w : PhysicalPayload=>sign (w (physicalOffset o x))
  let t := fun w : PhysicalPayload=>sign (w (physicalOffset p y))
  have ms : Measurable s := (measurable_of_finite sign).comp (measurable_pi_apply _)
  have mt : Measurable t := (measurable_of_finite sign).comp (measurable_pi_apply _)
  rw [off_spin_exact b0 b1 off lo hi,off_spin_exact b0 b1 off ly hy]
  change ∫ w,s (packOwners b0 b1 m w o)*t (packOwners b0 b1 m w p)
      ∂frozenFillLaw b0 b1 (ξ:=ξ) = _
  have mf : Measurable (fun w : Owner→PhysicalPayload=>s (w o)*t (w p)) :=
    (ms.comp (measurable_pi_apply o)).mul (mt.comp (measurable_pi_apply p))
  rw [←integral_map P.measurable.aemeasurable mf.aestronglyMeasurable,P.map_eq]
  change ∫ w,s (w o)*t (w p) ∂μ=_
  by_cases e : o=p
  · have hX := actual_stage_owner_physical b0 b1 off lo hi (D+2)
    have hY := actual_stage_owner_physical b0 b1 off ly hy (D+2)
    change OwnerPhysical b0 b1 D y p at hY
    rw [←e] at hY
    have id : (fun w : Owner→PhysicalPayload=>s (w o)*t (w p)) =
        (fun w : Owner→PhysicalPayload=>
          sign (w o (physicalOffset o x))*sign (w o (physicalOffset o y))) := by
      funext w
      dsimp only [s,t]
      rw [←e]
    let v := fun w : PhysicalPayload=>sign (w (physicalOffset o x))*sign (w (physicalOffset o y))
    have mp (i : ℕ) : Measurable (fun w : PhysicalPayload=>sign (w i)) :=
      (measurable_of_finite sign).comp (measurable_pi_apply i)
    have mv : Measurable v := (mp (physicalOffset o x)).mul (mp (physicalOffset o y))
    rw [id]
    change ∫ w,v (w o) ∂Measure.infinitePi (ownerLaw b0 b1 m)=_
    rw [←integral_map (measurable_pi_apply o).aemeasurable mv.aestronglyMeasurable,
      Measure.infinitePi_map_eval]
    exact source_two b0 b1 m D x y o ne hX hY
  · have I : iIndepFun (fun i (w : Owner→PhysicalPayload)=>w i) μ :=
      iIndepFun_infinitePi (X:=fun _ (w : PhysicalPayload)=>w) (fun _=>measurable_id)
    let g : (Owner→PhysicalPayload)→ℝ := s ∘ (fun w=>w o)
    let h : (Owner→PhysicalPayload)→ℝ := t ∘ (fun w=>w p)
    have H : IndepFun g h μ := (I.indepFun e).comp ms mt
    change (∫ w,(g*h) w ∂μ)=0
    rw [H.integral_mul_eq_mul_integral (ms.comp (measurable_pi_apply o)).aestronglyMeasurable
      (mt.comp (measurable_pi_apply p)).aestronglyMeasurable]
    change (∫ w,ownerSpin b0 b1 D m x w ∂μ)*(∫ w,ownerSpin b0 b1 D m y w ∂μ)=0
    rw [owner_spin_mean b0 b1 off lo hi,zero_mul]

/-- The spin sum over any finite physical subinterval has exactly its
fair variance, the length of that subinterval, given the off-contact
original masks. No eighth-moment claim is made on this section. -/
theorem native_off_contact_spin_second_moment {D M : ℕ} {a : ℤ} {m : MaskGrid b0 b1 ξ}
    (off : m∉nativeLongMaskEvent b0 b1 D a M) (A : Finset ℤ)
    (inside : ∀ x∈A,a≤x ∧ x<a+(M:ℤ)) :
    ∫ w,(∑ x∈A,offSpin b0 b1 D m x w)^2 ∂frozenFillLaw b0 b1 (ξ:=ξ) = (A.card:ℝ) := by
  let μ := frozenFillLaw b0 b1 (ξ:=ξ)
  let F := offSpin b0 b1 D m
  have meas (x : ℤ) (hx : x∈A) : Measurable (F x) := by
    have h := inside x hx
    rw [show F x=ownerSpin b0 b1 D m x ∘ packOwners b0 b1 m from off_spin_exact b0 b1 off h.1 h.2]
    exact (owner_spin_measurable b0 b1 D m x).comp (native_frozen_owner_chart b0 b1 m).measurable
  have it (x : ℤ) (hx : x∈A) (y : ℤ) (hy : y∈A) :
      Integrable (fun w=>F x w*F y w) μ := by
    apply Integrable.of_bound (C:=1) ((meas x hx).mul (meas y hy)).aestronglyMeasurable
    exact ae_of_all _ fun w=>by
      change ‖F x w*F y w‖≤1
      unfold F offSpin
      rw [Real.norm_eq_abs,abs_mul,sign_abs,sign_abs,one_mul]
  have go (x : ℤ) (hx : x∈A) (y : ℤ) (hy : y∈A) :
      (∫ w,F x w*F y w ∂μ)=(if x=y then (1:ℝ) else 0) := by
    by_cases same : x=y
    · subst y
      rw [ite_eq_left rfl]
      have h (w : FrozenFill b0 b1 ξ) : F x w*F x w=1 := by
        unfold F offSpin
        cases materialCut _ _ _ _ _ _ _ <;> norm_num [sign]
      simp_rw [h,integral_const,probReal_univ,one_smul]
    · rw [ite_eq_right same]
      exact native_off_contact_distinct_spin_product b0 b1 off same
        (inside x hx).1 (inside x hx).2 (inside y hy).1 (inside y hy).2
  change ∫ w,(∑ x∈A,F x w)^2 ∂μ=_
  simp_rw [pow_two,Finset.sum_mul_sum]
  rw [integral_finsetSum A (fun x hx=>integrable_finsetSum _ (fun y hy=>it x hx y hy))]
  calc
    _ = ∑ x∈A,∑ y∈A,(if x=y then (1:ℝ) else 0) := by
      refine Finset.sum_congr rfl fun x hx=>?_
      rw [integral_finsetSum A (fun y hy=>it x hx y hy)]
      exact Finset.sum_congr rfl (go x hx)
    _ = _ := by
      rw [show (∑ x∈A,∑ y∈A,(if x=y then (1:ℝ) else 0)) = ∑ _x∈A,(1:ℝ) from by
        refine Finset.sum_congr rfl (fun x hx=>?_); simp [hx]]
      simp

end
end C186Environment
