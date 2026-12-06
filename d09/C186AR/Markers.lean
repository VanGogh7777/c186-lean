module
public import C186AR.Dense
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section


/-! Native shared-threshold marker geometry on the entire line. Levels use
one uniform per site rather than independent levels. There is no
left-root anchor and no assumption of unbounded support. -/
namespace C186AR
open Set MeasureTheory Filter Finset
open scoped Classical ENNReal Topology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

def unitUniform : Measure ℝ := volume.restrict (Icc 0 1)

instance unitUniform_prob : IsProbabilityMeasure unitUniform := by
  constructor
  unfold unitUniform
  rw [Measure.restrict_apply_univ,Real.volume_Icc]
  norm_num

def uniformLine : Measure (ℤ→ℝ) := iid ℤ unitUniform

def marker (ρ : UnitRate) (u : ℤ→ℝ) (k : ℤ) : Bool := decide (u k≤(ρ:ℝ))

theorem marker_measurable (ρ : UnitRate) : Measurable (marker ρ) := by
  apply Measurable.of_eval
  intro k
  apply measurable_to_countable'
  intro b
  cases b with
  | true =>
    have h : MeasurableSet ((fun u : ℤ→ℝ=>u k) ⁻¹' Iic (ρ:ℝ)) :=
      (measurable_pi_apply k) measurableSet_Iic
    convert h using 1
    ext u
    simp [marker]
  | false =>
    have h : MeasurableSet ((fun u : ℤ→ℝ=>u k) ⁻¹' Ioi (ρ:ℝ)) :=
      (measurable_pi_apply k) measurableSet_Ioi
    convert h using 1
    ext u
    simp [marker]

theorem marker_shared_nested {s t : UnitRate} (h : (s:ℝ)≤(t:ℝ)) (u : ℤ→ℝ) (x : ℤ) :
    marker s u x=true→marker t u x=true := by
  simp only [marker,decide_eq_true_eq]
  exact fun g=>g.trans h

theorem marker_field_stationary (ρ : ι→UnitRate) :
    stationary (uniformLine.map (fun (u : ℤ→ℝ) (x : ℤ) (i : ι)=>marker (ρ i) u x)) := by
  intro a
  have m : Measurable (fun (u : ℤ→ℝ) (x : ℤ) (i : ι)=>marker (ρ i) u x) := by
    apply Measurable.of_eval; intro x
    exact Measurable.of_eval (fun i=>(measurable_pi_apply x).comp (marker_measurable (ρ i)))
  rw [Measure.map_map (shift_measurable _) m]
  let f := fun (u : ℤ→ℝ) (x : ℤ) (i : ι)=>marker (ρ i) u x
  change uniformLine.map (shift a ∘ f)=uniformLine.map f
  have e : shift a ∘ f=f ∘ shift a := rfl
  rw [e,←Measure.map_map m (shift_measurable _)]
  change ((iid ℤ unitUniform).map (shift a)).map f=_
  rw [iid_stationary _ a]
  rfl

theorem unitUniform_noMarker (ρ : UnitRate) :
    unitUniform (Ioi (ρ:ℝ))=ENNReal.ofReal (1-(ρ:ℝ)) := by
  unfold unitUniform
  rw [Measure.restrict_apply measurableSet_Ioi]
  have e : Ioi (ρ:ℝ)∩Icc 0 1=Ioc (ρ:ℝ) 1 := by
    ext u
    simp only [Set.mem_inter_iff,Set.mem_Ioi,Set.mem_Icc,Set.mem_Ioc]
    exact ⟨fun h=>⟨h.1,h.2.2⟩,fun h=>⟨h.1,ρ.property.1.trans h.1.le,h.2⟩⟩
  rw [e,Real.volume_Ioc]

theorem native_finite_noMarker (ρ : UnitRate) {n : ℕ} {f : Fin n→ℤ} (inj : Function.Injective f) :
    uniformLine {u | ∀ i,marker ρ u (f i)=false}=(ENNReal.ofReal (1-(ρ:ℝ)))^n := by
  let A : Set (Fin n→ℝ) := Set.univ.pi (fun _=>Ioi (ρ:ℝ))
  let g : (ℤ→ℝ)→Fin n→ℝ := fun u i=>u (f i)
  have m : MeasurableSet A := MeasurableSet.pi Set.countable_univ (fun _ _=>measurableSet_Ioi)
  have mg : Measurable g := Measurable.of_eval (fun _=>measurable_pi_apply _)
  have e : g ⁻¹' A={u | ∀ i,marker ρ u (f i)=false} := by
    ext u
    simp [A,g,marker,not_le]
  rw [←e,←Measure.map_apply mg m]
  change ((iid ℤ unitUniform).map (fun u i=>u (f i))) A=_
  rw [iid_read unitUniform inj,iid,Measure.infinitePi_eq_pi]
  unfold A
  rw [Measure.pi_pi (fun _=>unitUniform)]
  simp [unitUniform_noMarker]

theorem native_ray_marker (ρ : UnitRate) (hρ : 0<(ρ:ℝ)) {f : ℕ→ℤ} (inj : Function.Injective f) :
    ∀ᵐ u ∂uniformLine,∃ i,marker ρ u (f i)=true := by
  rw [ae_iff]
  have B (n : ℕ) :
      uniformLine {u | ¬∃ i,marker ρ u (f i)=true}≤(ENNReal.ofReal (1-(ρ:ℝ)))^n := by
    rw [←native_finite_noMarker ρ (f:=fun i : Fin n=>f i.val) (inj.comp Fin.val_injective)]
    apply measure_mono
    intro u hu i
    cases z : marker ρ u (f i.val) with
    | false => rfl
    | true => exact (hu ⟨i.val,z⟩).elim
  have hlt : ENNReal.ofReal (1-(ρ:ℝ))<1 := by
    rw [←ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by linarith)
  exact le_antisymm (ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hlt) B) bot_le

def brackets (z : ℤ→Bool) (x l r : ℤ) : Prop :=
  l≤x ∧ x<r ∧ z l=true ∧ z r=true ∧
    (∀ k,l<k→k<r→z k=false)

theorem brackets_of_two_rays (z : ℤ→Bool) {x p q : ℤ} (hp : p≤x) (hq : x<q)
    (hl : z p=true) (hr : z q=true) : ∃ l r,brackets z x l r := by
  let L : ℕ := (x-p+1).toNat
  let R : ℕ := (q-x).toNat
  have hL : (L:ℤ)=x-p+1 := Int.toNat_of_nonneg (by omega)
  have hR : (R:ℤ)=q-x := Int.toNat_of_nonneg (by omega)
  let zr := fun i=>z (-i)
  have al : p∈liveStarts L z x :=
    Finset.mem_filter.mpr ⟨mem_sleeve.mpr ⟨hp,by omega⟩,hl⟩
  have ar : -q∈liveStarts R zr (-x-1) :=
    Finset.mem_filter.mpr ⟨mem_sleeve.mpr ⟨by omega,by omega⟩,by simp [zr,hr]⟩
  obtain ⟨l,pl⟩ : ∃ l, latest L z x=some l := by
    unfold latest
    rw [dite_eq_left ⟨p,al⟩]
    exact ⟨_,rfl⟩
  obtain ⟨v,pr⟩ : ∃ v, latest R zr (-x-1)=some v := by
    unfold latest
    rw [dite_eq_left ⟨-q,ar⟩]
    exact ⟨_,rfl⟩
  obtain ⟨lm,lz,lmax⟩:=latest_spec pl
  obtain ⟨rm,rz,rmax⟩:=latest_spec pr
  obtain ⟨l1,l2⟩:=mem_sleeve.mp lm
  obtain ⟨r1,r2⟩:=mem_sleeve.mp rm
  refine ⟨l,-v,l1,by omega,lz,rz,?_⟩
  intro k kl kr
  cases w : z k with
  | false => rfl
  | true =>
    exfalso
    by_cases kx : k≤x
    · exact (not_le_of_gt kl) (lmax k (mem_sleeve.mpr ⟨kx,by omega⟩) w)
    · have ww : zr (-k)=true := by simp [zr,w]
      have hh := rmax (-k) (mem_sleeve.mpr ⟨by omega,by omega⟩) ww
      omega

theorem native_all_cells_finite (ρ : ι→UnitRate) [Countable ι] (hρ : ∀ i,0<(ρ i:ℝ)) :
    ∀ᵐ u ∂uniformLine,∀ i x,∃ l r,brackets (marker (ρ i) u) x l r := by
  rw [ae_all_iff]
  intro i
  rw [ae_all_iff]
  intro x
  have inj₁ : Function.Injective (fun n : ℕ=>x-(n:ℤ)) := by
    intro a b h
    change x-(a:ℤ)=x-(b:ℤ) at h
    omega
  have inj₂ : Function.Injective (fun n : ℕ=>x+(n:ℤ)+1) := by
    intro a b h
    change x+(a:ℤ)+1=x+(b:ℤ)+1 at h
    omega
  filter_upwards [native_ray_marker (ρ i) (hρ i) inj₁,native_ray_marker (ρ i) (hρ i) inj₂] with u hl hr
  obtain ⟨p,hp⟩:=hl
  obtain ⟨q,hq⟩:=hr
  exact brackets_of_two_rays _ (by omega) (by omega) hp hq

theorem native_nested_cell {s t : UnitRate} (hy : (s:ℝ)≤(t:ℝ)) {u : ℤ→ℝ} {x l r v w : ℤ}
    (hs : brackets (marker s u) x l r) (ht : brackets (marker t u) x v w) :
    Set.Ico v w⊆Set.Ico l r := by
  obtain ⟨l1,r1,lz,rz,_⟩:=hs
  obtain ⟨v1,w1,_,_,f⟩:=ht
  have lv : l≤v := by
    by_contra! h
    have h₁:=f l h (by omega)
    rw [marker_shared_nested hy _ _ lz] at h₁
    contradiction
  have wr : w≤r := by
    by_contra! h
    have h₁:=f r (by omega) h
    rw [marker_shared_nested hy _ _ rz] at h₁
    contradiction
  exact fun _ hz=>⟨lv.trans hz.1,hz.2.trans_le wr⟩

end
end C186AR
