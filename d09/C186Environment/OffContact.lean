module
public import C186Environment.ShortGeometry
public import C186Environment.OwnerLaw

@[expose] public section

/-! Independence of whole physically separated blocks of the actual
off-contact readout. The proof disjoins physical owners, never bits
within a common native BCH leaf. -/
noncomputable section
namespace C186Environment
open Set Finset MeasureTheory ProbabilityTheory C186AR C186AS C186AT C186AV C186BD C186Mixed
open scoped Classical ENNReal C186AR C186AS
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5500000

section
variable {b₀ bstar ξ : ℝ} (b0 : 0<b₀) (b1 : b₀<1)
  (bs : bstar∈Icc (0:ℝ) 1) (hξ : 0≤ξ)

instance frozen_fill_prob : IsProbabilityMeasure (frozenFillLaw b0 b1 (ξ:=ξ)) := by
  unfold frozenFillLaw
  infer_instance

theorem native_full_frozen_chart :
    MeasurePreserving (fun x : MaskGrid b0 b1 ξ×FrozenFill b0 b1 ξ=>frozenOldWorld b0 b1 x.1 x.2)
      ((maskGridLaw b0 b1 bs hξ).prod (frozenFillLaw b0 b1 (ξ:=ξ)))
      (cutWorldLaw b0 b1 bs hξ) := by
  let B := iid ℤ fairCoin
  let M := maskGridLaw b0 b1 bs hξ
  let P := payloadGridLaw b0 b1 (ξ:=ξ)
  have a : MeasurePreserving
      (fun w : MaskGrid b0 b1 ξ×FrozenFill b0 b1 ξ=>(w.2.1,(w.1,w.2.2)))
      (M.prod (B.prod P)) (B.prod (M.prod P)) :=
    (measurePreserving_prodAssoc B M P).comp
      ((Measure.measurePreserving_swap (μ:=M) (ν:=B)).prod (MeasurePreserving.id P) |>.comp
        ((measurePreserving_prodAssoc M B P).symm MeasurableEquiv.prodAssoc))
  exact (native_full_raw_mask_payload_chart b0 b1 bs hξ).comp a

def nativeFrozenBlock (D : ℕ) (m : MaskGrid b0 b1 ξ) (A : Finset ℤ)
    (w : FrozenFill b0 b1 ξ) (x : A) : Bool :=
  materialCut b0 b1 ξ D false (frozenOldWorld b0 b1 m w) x

include bs hξ in
theorem native_frozen_block_measurable (D : ℕ) (m : MaskGrid b0 b1 ξ) (A : Finset ℤ) :
    Measurable (nativeFrozenBlock b0 b1 D m A) := by
  let chart := fun w : FrozenFill b0 b1 ξ=>(w.1,(m,w.2))
  have h : Measurable chart :=
    measurable_fst.prodMk (measurable_const.prodMk measurable_snd)
  apply Measurable.of_eval
  intro i
  exact (measurable_pi_apply (i:ℤ)).comp
    ((material_cut_measurable b0 b1 ξ D false).comp
      ((native_full_raw_mask_payload_chart b0 b1 bs hξ).measurable.comp h))

def windowOwner (D : ℕ) (m : MaskGrid b0 b1 ξ) (x : ℤ) : Owner :=
  stageOwner b0 b1 m x (D+2)

def chosenBlockReading (D : ℕ) (m : MaskGrid b0 b1 ξ) (A : Finset ℤ)
    (p : ↥(A.image (windowOwner b0 b1 D m))→PhysicalPayload) (x : A) : Bool :=
  let k := windowOwner b0 b1 D m x
  p ⟨k,Finset.mem_image_of_mem _ x.property⟩ (physicalOffset k x)

theorem chosen_block_reading_measurable (D : ℕ) (m : MaskGrid b0 b1 ξ) (A : Finset ℤ) :
    Measurable (chosenBlockReading b0 b1 D m A) := by
  apply Measurable.of_eval
  intro x
  exact (measurable_pi_apply (physicalOffset (windowOwner b0 b1 D m x) x)).comp
    (measurable_pi_apply
       (⟨windowOwner b0 b1 D m x,Finset.mem_image_of_mem _ x.property⟩ :
         ↥(A.image (windowOwner b0 b1 D m))))

theorem exact_off_block_reading {D M : ℕ} {a : ℤ} {m : MaskGrid b0 b1 ξ}
    (off : m∉nativeLongMaskEvent b0 b1 D a M) (A : Finset ℤ)
    (within : ∀ x∈A,a≤x ∧ x<a+(M:ℤ)) :
    nativeFrozenBlock b0 b1 D m A = chosenBlockReading b0 b1 D m A ∘
      (fun p : FrozenFill b0 b1 ξ=>fun k=>packOwners b0 b1 m p k) := by
  funext w x
  have h := within (x:ℤ) x.property
  exact (native_final_off_contact_owner b0 b1 off h.1 h.2 w).trans
    (read_owner_exact b0 b1 m w x (windowOwner b0 b1 D m x))

theorem native_off_contact_blocks_independent {D M : ℕ} {a : ℤ} {m : MaskGrid b0 b1 ξ}
    (off : m∉nativeLongMaskEvent b0 b1 D a M) (D0 : 0<D)
    (A B : Finset ℤ) (aIn : ∀ x∈A,a≤x ∧ x<a+(M:ℤ)) (bIn : ∀ x∈B,a≤x ∧ x<a+(M:ℤ))
    (sep : ∀ x∈A,∀ y∈B,x+(D:ℤ)≤y ∨ y+(D:ℤ)≤x) :
    IndepFun (nativeFrozenBlock b0 b1 D m A) (nativeFrozenBlock b0 b1 D m B)
      (frozenFillLaw b0 b1 (ξ:=ξ)) := by
  let P := A.image (windowOwner b0 b1 D m)
  let Q := B.image (windowOwner b0 b1 D m)
  let ownerμ := Measure.infinitePi (ownerLaw b0 b1 m)
  let fx := fun (w : Owner→PhysicalPayload)=>chosenBlockReading b0 b1 D m A (fun k : P=>w k)
  let gy := fun (w : Owner→PhysicalPayload)=>chosenBlockReading b0 b1 D m B (fun k : Q=>w k)
  have dis : Disjoint P Q := by
    rw [Finset.disjoint_left]
    intro k kP kQ
    obtain ⟨x,hx,e⟩:=Finset.mem_image.mp kP
    obtain ⟨y,hy,f⟩:=Finset.mem_image.mp kQ
    have z := aIn x hx
    have q := bIn y hy
    have X := actual_stage_owner_physical b0 b1 off z.1 z.2 (D+2)
    have Y := actual_stage_owner_physical b0 b1 off q.1 q.2 (D+2)
    change OwnerPhysical b0 b1 D x (windowOwner b0 b1 D m x) at X
    change OwnerPhysical b0 b1 D y (windowOwner b0 b1 D m y) at Y
    rw [e] at X
    rw [f] at Y
    have dd : (0:ℤ)<D := by exact_mod_cast D0
    rcases owner_shared_implies_near b0 b1 D x y k X Y with r|⟨r,s⟩ <;>
      rcases sep x hx y hy with z|z <;> omega
  have I : iIndepFun (fun k (w : Owner→PhysicalPayload)=>w k) ownerμ :=
    iIndepFun_infinitePi (X:=fun _ (p : PhysicalPayload)=>p) (fun _=>measurable_id)
  have J := I.indepFun_finset P Q dis (fun i=>measurable_pi_apply i)
  have K : IndepFun fx gy ownerμ := J.comp (chosen_block_reading_measurable b0 b1 D m A)
    (chosen_block_reading_measurable b0 b1 D m B)
  have mx : Measurable fx := (chosen_block_reading_measurable b0 b1 D m A).comp
    (Measurable.of_eval fun k=>measurable_pi_apply k.val)
  have my : Measurable gy := (chosen_block_reading_measurable b0 b1 D m B).comp
    (Measurable.of_eval fun k=>measurable_pi_apply k.val)
  let U := native_frozen_owner_chart b0 b1 m
  have ea : nativeFrozenBlock b0 b1 D m A=fx ∘ packOwners b0 b1 m :=
    exact_off_block_reading b0 b1 off A aIn
  have eb : nativeFrozenBlock b0 b1 D m B=gy ∘ packOwners b0 b1 m :=
    exact_off_block_reading b0 b1 off B bIn
  rw [ea,eb]
  apply (indepFun_iff_map_prod_eq_prod_map_map
    (mx.comp U.measurable).aemeasurable (my.comp U.measurable).aemeasurable).2
  have eq : (fun w : FrozenFill b0 b1 ξ=>((fx ∘ packOwners b0 b1 m) w,(gy ∘ packOwners b0 b1 m) w)) =
      (fun w=>(fx w,gy w)) ∘ packOwners b0 b1 m := rfl
  rw [eq,←Measure.map_map (mx.prodMk my) U.measurable,
    ←Measure.map_map mx U.measurable,←Measure.map_map my U.measurable,U.map_eq]
  exact K.map_prod_eq_prod_map_map mx.aemeasurable my.aemeasurable


/-- Full finite-family independence, not pairwise independence only.
The same physical D-separation covers each block and the union of all
other blocks in the original fixed-mask section. -/
theorem native_off_contact_block_family {ι : Type*} {D M : ℕ} {a : ℤ} {m : MaskGrid b0 b1 ξ}
    (off : m∉nativeLongMaskEvent b0 b1 D a M) (D0 : 0<D)
    (W : ι→Finset ℤ) (hW : ∀ i,∀ x∈W i,a≤x ∧ x<a+(M:ℤ))
    (sep : ∀ i j,i≠j→∀ x∈W i,∀ y∈W j,x+(D:ℤ)≤y ∨ y+(D:ℤ)≤x) :
    iIndepFun (fun i=>nativeFrozenBlock b0 b1 D m (W i)) (frozenFillLaw b0 b1 (ξ:=ξ)) := by
  apply iIndepFun_iff_measure_inter_preimage_eq_mul.2
  intro s targets
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s he ih =>
    intro ht
    let A := W i
    let B := s.biUnion W
    let f (j : ι) := nativeFrozenBlock b0 b1 D m (W j)
    let g := nativeFrozenBlock b0 b1 D m B
    let proj (j : s) (z : B→Bool) (k : W j.val) :=
      z ⟨k,Finset.mem_biUnion.mpr ⟨j,j.property,k.property⟩⟩
    let U : Set (B→Bool) := ⋂ (j : s),(proj j) ⁻¹' targets j
    have mp (j : s) : Measurable (proj j) := by
      apply Measurable.of_eval
      intro k
      exact measurable_pi_apply
        (⟨k,Finset.mem_biUnion.mpr ⟨j,j.property,k.property⟩⟩ : B)
    have hU : MeasurableSet U := MeasurableSet.iInter (fun j : s=>
      mp j (ht j (Finset.mem_insert_of_mem j.property)))
    have E : g ⁻¹' U=⋂ j∈s,f j ⁻¹' targets j := by
      ext x
      simp only [U,Set.mem_iInter,Set.mem_preimage]
      exact ⟨fun q j hj=>q ⟨j,hj⟩,fun q j=>q j j.property⟩
    have I : IndepFun (f i) g (frozenFillLaw b0 b1 (ξ:=ξ)) := by
      apply native_off_contact_blocks_independent b0 b1 off D0 A B (hW i)
      · intro y hy
        obtain ⟨j,_,hy⟩:=Finset.mem_biUnion.mp hy
        exact hW j y hy
      · intro x hx y hy
        obtain ⟨j,hj,ky⟩:=Finset.mem_biUnion.mp hy
        exact sep i j (fun eq=>he (eq.symm ▸ hj)) x hx y ky
    have r := I.measure_inter_preimage_eq_mul (targets i) U (ht i (Finset.mem_insert_self _ _)) hU
    rw [E] at r
    rw [show (⋂ j∈insert i s,f j ⁻¹' targets j) =
      (f i ⁻¹' targets i)∩(⋂ j∈s,f j ⁻¹' targets j) from by
      ext x; simp only [Set.mem_iInter,Finset.mem_insert,Set.mem_inter_iff,forall_eq_or_imp],
      r,Finset.prod_insert he,ih (fun j hj=>ht j (Finset.mem_insert_of_mem hj))]

end
end C186Environment
