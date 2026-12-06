module
public import C186Environment.Section

@[expose] public section

/-! Short sparse conditional tape: frozen masks give exact finite-sleeve
support without conditioning on either pre-existing payload. -/
noncomputable section
namespace C186Environment
open Set Finset MeasureTheory ProbabilityTheory C186AR C186AS C186AT
open scoped Classical ENNReal C186AR C186AS
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2700000

def oldPayloadTape {S : ℕ} (flag : BinaryLine) (w : ℤ→Grain S×Grain S) : ℤ→Grain S :=
  fun k=>choosePayload (flag k) (w k)

def shortTapeLaw {S : ℕ} (flag : BinaryLine) (Q₁ Q₀ : Measure (Grain S)) :
    Measure (ℤ→Grain S) :=
  Measure.infinitePi (fun k=>if flag k then Q₁ else Q₀)

theorem native_frozen_short_payload_law {S : ℕ} (flag : BinaryLine)
    (Q₁ Q₀ : Measure (Grain S)) [IsProbabilityMeasure Q₁] [IsProbabilityMeasure Q₀] :
    ((iid ℤ (Q₁.prod Q₀))).map (oldPayloadTape flag)=shortTapeLaw flag Q₁ Q₀ := by
  unfold shortTapeLaw oldPayloadTape iid
  rw [Measure.infinitePi_map_pi _ (fun k=>measurable_of_finite (choosePayload (flag k)))]
  congr 1
  funext k
  cases h : flag k
  · change (Q₁.prod Q₀).map Prod.snd=Q₀
    rw [Measure.map_snd_prod,measure_univ,one_smul]
  · change (Q₁.prod Q₀).map Prod.fst=Q₁
    rw [Measure.map_fst_prod,measure_univ,one_smul]

def sourceSleeves (S : ℕ) (A : Finset ℤ) : Finset ℤ := A.biUnion (sleeve S)

theorem native_short_source_disjoint {S D : ℕ} (hSD : S≤D)
    {A B : Finset ℤ} (sep : ∀ x∈A,∀ y∈B,x+(D:ℤ)≤y ∨ y+(D:ℤ)≤x) :
    Disjoint (sourceSleeves S A) (sourceSleeves S B) := by
  rw [Finset.disjoint_left]
  intro k ak bk
  obtain ⟨x,xA,hx⟩:=Finset.mem_biUnion.mp ak
  obtain ⟨y,yB,hy⟩:=Finset.mem_biUnion.mp bk
  have hx' := mem_sleeve.mp hx
  have hy' := mem_sleeve.mp hy
  have d : (S:ℤ)≤D := by exact_mod_cast hSD
  rcases sep x xA y yB with h|h <;> omega

private def sleeveFill {S : ℕ} (A : Finset ℤ) (p : ↥(sourceSleeves S A)→Grain S)
    (k : ℤ) : Grain S :=
  if h : k∈sourceSleeves S A then p ⟨k,h⟩ else fun _=>false

private theorem sleeve_fill_measurable {S : ℕ} (A : Finset ℤ) : Measurable (sleeveFill (S:=S) A) := by
  apply Measurable.of_eval
  intro k
  by_cases h : k∈sourceSleeves S A
  · simpa [sleeveFill,h] using (measurable_pi_apply (⟨k,h⟩:↥(sourceSleeves S A)))
  · simp [sleeveFill,h]

private theorem visible_reads_own_sleeves {S : ℕ} (z a : BinaryLine) (A : Finset ℤ)
    (x : A) (w : ℤ→Grain S) :
    frozenMaskPaint z a (sleeveFill (S:=S) A (fun k=>w k)) x =
      frozenMaskPaint z a w x := by
  unfold frozenMaskPaint paintZ
  cases e : latest S z x with
  | none => rfl
  | some k =>
    have mk : k∈sourceSleeves S A :=
      Finset.mem_biUnion.mpr ⟨x,x.property,(latest_spec e).1⟩
    simp [sleeveFill,mk]

/-- Exactly independent frozen native windows of a single short sleeve
tape. This is not an independence assertion about unconditional words. -/
theorem native_short_frozen_sleeves_independent {S D : ℕ} (hSD : S≤D)
    (z active flag : BinaryLine) (Q₁ Q₀ : Measure (Grain S))
    [IsProbabilityMeasure Q₁] [IsProbabilityMeasure Q₀]
    (A B : Finset ℤ)
    (sep : ∀ x∈A,∀ y∈B,x+(D:ℤ)≤y ∨ y+(D:ℤ)≤x) :
    IndepFun (fun (w : ℤ→Grain S) (x : A)=>frozenMaskPaint z active w x)
      (fun (w : ℤ→Grain S) (x : B)=>frozenMaskPaint z active w x)
      (shortTapeLaw flag Q₁ Q₀) := by
  let μ (k : ℤ) := if flag k then Q₁ else Q₀
  let _ (k : ℤ) : IsProbabilityMeasure (μ k) := by unfold μ; split <;> infer_instance
  have I : iIndepFun (fun k (w : ℤ→Grain S)=>w k) (Measure.infinitePi μ) :=
    iIndepFun_infinitePi (X:=fun _ (w : Grain S)=>w) (fun _=>measurable_id)
  have P := I.indepFun_finset (sourceSleeves S A) (sourceSleeves S B)
    (native_short_source_disjoint hSD sep) (fun k=>measurable_pi_apply k)
  let rd (F : Finset ℤ) := fun (w : ↥(sourceSleeves S F)→Grain S) (x : F) =>
    frozenMaskPaint z active (sleeveFill F w) x
  have mr (F : Finset ℤ) : Measurable (rd F) := Measurable.of_eval fun x=>
    (measurable_pi_apply (x:ℤ)).comp
      ((frozen_mask_paint_measurable z active).comp (sleeve_fill_measurable F))
  have E (F : Finset ℤ) : (fun (w : ℤ→Grain S) (x : F)=>frozenMaskPaint z active w x) =
      rd F ∘ (fun (w : ℤ→Grain S) (x : ↥(sourceSleeves S F))=>w x) := by
    funext w x
    exact (visible_reads_own_sleeves z active F x w).symm
  rw [E A,E B]
  exact P.comp (mr A) (mr B)

end C186Environment
