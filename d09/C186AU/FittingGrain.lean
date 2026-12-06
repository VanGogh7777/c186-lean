module
public import C186AU.PhysicalCover

@[expose] public section


/-! Actual full tiles inside a native fixed window. The fair orientation
count is taken after the all-flag event, without claiming that the
conditioned grain is eight-wise. -/
namespace C186AU
open Finset MeasureTheory ProbabilityTheory C186AR C186AT C186AS
open scoped Classical ENNReal C186AR C186AS
noncomputable section
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000

theorem independent_flag_slice (n : ℕ) (p : UnitRate) :
    sliceMeasure n (countAtom n p) (fun _=>countAtom_nonneg p.2.1 p.2.2) (countAtom_total n p) =
      Measure.pi (fun _ : Fin n=>startCoin p) := by
  apply allFlag_determine
  intro s
  rw [sliceMeasure_cylinder,allFlag_pi_mass]
  simp_rw [←mul_div_assoc,←sum_div]
  have b : s.card≤n := by simpa using card_le_univ s
  rw [binomial_factorial_carrier n s.card p b]
  exact mul_div_cancel_left₀ _ (by exact_mod_cast (Nat.choose_pos b).ne')

theorem count_slice_event (n : ℕ) (w : ℕ→ℝ) (w0 : ∀ k,0≤w k)
    (w1 : ∑ k∈Iic n,w k=1) (P : ℕ→Prop) :
    (sliceMeasure n w w0 w1).real {x | P (trueSites x).card} =
      ∑ k∈(Iic n).filter P,w k := by
  unfold sliceMeasure
  rw [finiteWeight_event]
  simp only [sum_filter,Set.mem_ofPred_eq]
  have U : (∑ x : Fin n→Bool, if P (trueSites x).card then sliceWord n w x else 0) =
      ∑ t : Finset (Fin n), if P t.card then weightedSlice n w t else 0 := by
    apply Fintype.sum_equiv (flagSetEquiv (Fin n))
    intro x
    rfl
  rw [U,←sum_fiberwise_of_maps_to
    (s:=(univ : Finset (Finset (Fin n)))) (t:=Iic n) (g:=Finset.card)
    (fun t _=>mem_Iic.mpr (by simpa using card_le_univ t))]
  apply sum_congr rfl
  intro k hk
  have hn := mem_Iic.mp hk
  have e : ((univ : Finset (Finset (Fin n))).filter (fun t=>t.card=k))=
      (univ : Finset (Fin n)).powersetCard k := by
    ext t
    simp [mem_powersetCard]
  by_cases h : P k
  · rw [e,ite_eq_left h]
    have C : (∑ t∈(univ : Finset (Fin n)).powersetCard k,
        if P t.card then weightedSlice n w t else 0)=
        ∑ _t∈(univ : Finset (Fin n)).powersetCard k,w k/(n.choose k:ℝ) := by
      apply sum_congr rfl
      intro t ht
      rw [(mem_powersetCard.mp ht).2,ite_eq_left h]
      unfold weightedSlice
      rw [(mem_powersetCard.mp ht).2]
    rw [C,sum_const,nsmul_eq_mul,card_powersetCard,card_univ,Fintype.card_fin,
      ←mul_div_assoc,mul_div_cancel_left₀ _ (by exact_mod_cast (Nat.choose_pos hn).ne')]
  · rw [e,ite_eq_right h]
    apply sum_eq_zero
    intro t ht
    simp [(mem_powersetCard.mp ht).2,h]

theorem fair_orientation_quarter {n : ℕ} (hn : 2≤n) :
    1-4/(n:ℝ) ≤ (iid (Fin n) fairCoin).real {x | (n:ℝ)/4 ≤ ((trueSites x).card:ℝ)} := by
  let p : UnitRate := ⟨1/2,by norm_num,by norm_num⟩
  let P : ℕ→Prop := fun k=>(n:ℝ)/4≤(k:ℝ)
  change _≤(iid (Fin n) (startCoin p)).real {x | P (trueSites x).card}
  rw [iid,Measure.infinitePi_eq_pi,←independent_flag_slice n p,count_slice_event]
  let J := (Iic n).filter fun k=>¬ P k
  have np : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have H (k : ℕ) (hk : k∈J) :
    countAtom n (p:ℝ) k*((n:ℝ)^2/16) ≤
      countAtom n (p:ℝ) k*((k:ℝ)-(n:ℝ)*(p:ℝ))^2 := by
    have g : (k:ℝ)<(n:ℝ)/4 := lt_of_not_ge (mem_filter.mp hk).2
    apply mul_le_mul_of_nonneg_left _ (countAtom_nonneg p.2.1 p.2.2)
    change _ ≤ ((k:ℝ)-(n:ℝ)*(1/2))^2
    nlinarith [pow_le_pow_left₀ (show 0≤(n:ℝ)/4 by positivity)
      (show (n:ℝ)/4≤(n:ℝ)/2-(k:ℝ) by linarith) 2]
  have W := sum_le_sum (s:=J) H
  rw [←sum_mul] at W
  have upper : ∑ k∈J,countAtom n p k*((k:ℝ)-(n:ℝ)*(p:ℝ))^2 ≤ (n:ℝ)/4 := by
    have u := sum_le_sum_of_subset_of_nonneg (show J⊆Iic n from filter_subset _ _)
      (fun k _ _=>mul_nonneg (countAtom_nonneg (n:=n) (k:=k) p.2.1 p.2.2)
        (sq_nonneg ((k:ℝ)-(n:ℝ)*(p:ℝ))))
    rw [countAtom_center_square hn] at u
    dsimp [p] at u
    linarith
  have c : ∑ k∈J,countAtom n p k ≤ 4/(n:ℝ) := by
    apply le_of_mul_le_mul_right _ (show 0<(n:ℝ)^2/16 by positivity)
    calc
      _ ≤ (n:ℝ)/4 := W.trans upper
      _ = _ := by field_simp;ring
  have sumE := sum_filter_add_sum_filter_not (s:=Iic n) P (countAtom n (p:ℝ))
  rw [countAtom_total] at sumE
  change (∑ k∈(Iic n).filter P,countAtom n p k) + (∑ k∈J,countAtom n p k)=1 at sumE
  linarith

theorem iid_fair_negated (I : Type*) :
    (iid I fairCoin).map (fun (x : I→Bool) i=> !(x i))=iid I fairCoin := by
  have H:=iid_apply_map (I:=I) fairCoin (fun x=> !x) (measurable_of_finite _)
  simpa only [fairCoin_flip_preserving.map_eq] using H

def actualTile {B S : ℕ} : Fin (B*S)≃Fin B×Fin S := finProdFinEquiv.symm

def fitsInside (T N : ℕ) (a k : ℤ) {S : ℕ} (i : ℕ) : Prop :=
  a ≤ k+(S:ℤ)*i ∧ k+(S:ℤ)*(i+1) ≤ a+(N:ℤ) ∧ S*(i+1)≤T

theorem consecutive_full_tiles {N B S : ℕ} (S0 : 0<S) {a k : ℤ}
    (h : k∈coveringStarts (B*S) N a) :
    ∃ f : Fin (N/S-1) ↪ Fin B,∀ i,fitsInside (B*S) N a k (S:=S) (f i).val := by
  have g := mem_Ico.mp h
  let d := (a-k).toNat
  have dcast : (d:ℤ)=a-k := Int.toNat_of_nonneg (by omega)
  have dN : d+N≤B*S := by
    have z : (d:ℤ)+(N:ℤ)≤(↑(B*S):ℤ) := by omega
    exact_mod_cast z
  let first := (d+S-1)/S
  let m := N/S-1
  have l : d≤S*first := by
    have U := Nat.div_add_mod (d+S-1) S
    have V := Nat.mod_lt (d+S-1) S0
    change S*first+(d+S-1)%S=d+S-1 at U
    omega
  have u : S*first < d+S := by
    have U := Nat.div_add_mod (d+S-1) S
    change S*first+(d+S-1)%S=d+S-1 at U
    omega
  have available (i : Fin m) : S*(first+i.val+1)≤d+N := by
    have N1 : 1≤N/S := by have z:=i.isLt;omega
    have q : i.val+1+1≤N/S := by have z:=i.isLt;omega
    have M := Nat.mul_le_mul_left S q
    simp only [Nat.mul_add,Nat.mul_one] at M ⊢
    have U := Nat.div_add_mod N S
    omega
  have idx (i : Fin m) : first+i.val < B := by
    have P := (available i).trans dN
    apply Nat.lt_of_succ_le
    exact Nat.le_of_mul_le_mul_left (by simpa [Nat.mul_comm] using P) S0
  refine ⟨⟨fun i=>⟨first+i.val,idx i⟩,?_⟩,?_⟩
  · intro i j e
    apply Fin.ext
    exact Nat.add_left_cancel (congrArg Fin.val e)
  · intro i
    change a≤k+(S:ℤ)*((first+i.val:ℕ):ℤ) ∧
      k+(S:ℤ)*(((first+i.val:ℕ):ℤ)+1)≤a+(N:ℤ) ∧ S*(first+i.val+1)≤B*S
    have lo : (d:ℤ)≤(S:ℤ)*((first+i.val:ℕ):ℤ) := by
      exact_mod_cast l.trans (Nat.mul_le_mul_left S (Nat.le_add_right _ _))
    have hi : (S:ℤ)*(((first+i.val:ℕ):ℤ)+1)≤(d:ℤ)+(N:ℤ) := by
      exact_mod_cast available i
    exact ⟨by omega,by omega,(available i).trans dN⟩

def zeroTiles {N : ℕ} (a : ℤ) (S n : ℕ) : Set MarkedLine :=
  {x | ∃ v : Finset ℤ,n≤v.card ∧ (∀ y∈v,a≤y ∧ y+(S:ℤ)≤a+(N:ℤ)) ∧
    (∀ y∈v,∀ z∈v,y<z → y+(S:ℤ)≤z) ∧
    ∀ y∈v,∀ i : Fin S,x (y+i.val)=some false}

theorem zeroTiles_measurable {N : ℕ} (a : ℤ) (S n : ℕ) :
    MeasurableSet (zeroTiles (N:=N) a S n) := by
  let good (v : Finset ℤ) := n≤v.card ∧
    (∀ y∈v,a≤y ∧ y+(S:ℤ)≤a+(N:ℤ)) ∧
    (∀ y∈v,∀ z∈v,y<z → y+(S:ℤ)≤z)
  have e : zeroTiles (N:=N) a S n =
      ⋃ v : Finset ℤ,⋃ (_ : good v),⋂ y : ℤ,⋂ (_ : y∈v),⋂ i : Fin S,
        (fun x : MarkedLine=>x (y+i.val)) ⁻¹' {some false} := by
    ext x
    simp only [zeroTiles,Set.mem_ofPred_eq,Set.mem_iUnion,Set.mem_iInter,Set.mem_preimage,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨v,h,j,k,l⟩;exact ⟨v,⟨h,j,k⟩,l⟩
    · rintro ⟨v,h,l⟩;exact ⟨v,h.1,h.2.1,h.2.2,l⟩
  rw [e]
  exact MeasurableSet.iUnion fun v=>MeasurableSet.iUnion fun _=>MeasurableSet.iInter fun y=>
    MeasurableSet.iInter fun _=>MeasurableSet.iInter fun i=>
      (measurable_pi_apply (y+i.val)) (measurableSet_singleton _)


def goodTileLabels {B S m : ℕ} (f : Fin m ↪ Fin B) (w : Grain (B*S)) : Finset (Fin m) :=
  univ.filter fun i=>∀ j : Fin S,w (actualTile.symm (f i,j))=false

def tileQuorum {B S m : ℕ} (f : Fin m ↪ Fin B) : Set (Grain (B*S)) :=
  {w | (m:ℝ)/4≤((goodTileLabels f w).card:ℝ)}

theorem orientation_tile_quorum {B S m : ℕ} (s0 : 0<S) (m2 : 2≤m) (f : Fin m ↪ Fin B) :
    1-4/(m:ℝ) ≤ (orientationLaw (actualTile (B:=B) (S:=S))).real (tileQuorum f) := by
  let r (o : Fin B→Bool) (i : Fin m) := !(o (f i))
  have R : (iid (Fin B) fairCoin).map r=iid (Fin m) fairCoin := by
    have F : r=(fun (z : Fin m→Bool) i=> !z i) ∘ (fun (o : Fin B→Bool) i=>o (f i)) := rfl
    rw [F,←Measure.map_map (measurable_of_finite _) (measurable_of_finite _),iid_read _ f.injective,iid_fair_negated]
  have E (o : Fin B→Bool) :
      goodTileLabels (S:=S) f (tileOrientation actualTile o)=trueSites (r o) := by
    ext i
    simp only [goodTileLabels,mem_filter,mem_univ,true_and,tileOrientation,Equiv.apply_symm_apply,trueSites_mem]
    constructor
    · intro v
      have b := v ⟨0,s0⟩
      simp [r,b]
    · intro v j
      simpa [r] using v
  unfold orientationLaw
  rw [map_measureReal_apply (measurable_of_finite _) (Set.toFinite _).measurableSet]
  have eq : tileOrientation (actualTile (B:=B) (S:=S)) ⁻¹' tileQuorum f =
      r ⁻¹' {x | (m:ℝ)/4≤((trueSites x).card:ℝ)} := by
    ext o
    simp [tileQuorum,E]
  rw [eq,←map_measureReal_apply (measurable_of_finite _) (Set.toFinite _).measurableSet,R]
  exact fair_orientation_quarter m2

theorem quorumPaintsZeroTiles {B S N : ℕ} (s0 : 0<S) {a k : ℤ} {z : BinaryLine}
    {w : ℤ→Grain (B*S)} (h : k∈coveringStarts (B*S) N a) (hz : z∈soleStart (B*S) N a k)
    (f : Fin (N/S-1) ↪ Fin B) (fit : ∀ i,fitsInside (B*S) N a k (S:=S) (f i).val)
    (q : w k∈tileQuorum f) :
    denseRead z w∈zeroTiles (N:=N) a S ((N/S-1)/4) := by
  let y (i : Fin (N/S-1)) : ℤ := k+(S:ℤ)*(f i).val
  let U := goodTileLabels f (w k)
  let V := U.image y
  have SI : (0:ℤ)<S := by exact_mod_cast s0
  have inj : Function.Injective y := by
    intro i j e
    change k+(S:ℤ)*(f i).val=k+(S:ℤ)*(f j).val at e
    apply f.injective
    apply Fin.ext
    have eq : (S:ℤ)*(f i).val=(S:ℤ)*(f j).val := by omega
    exact_mod_cast (mul_left_cancel₀ SI.ne' eq)
  have q' : (N/S-1:ℕ)≤4*U.card := by
    have qr : ((N/S-1:ℕ):ℝ)/4≤(U.card:ℝ) := q
    exact_mod_cast (show ((N/S-1:ℕ):ℝ)≤4*(U.card:ℝ) by linarith)
  refine ⟨V,?_,?_,?_,?_⟩
  · rw [card_image_of_injective _ inj]
    exact (Nat.div_le_iff_le_mul_add_pred (by decide : 0<4)).2 (by omega)
  · intro z hz
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    have F := fit i
    exact ⟨F.1,by dsimp [y]; linarith [F.2.1]⟩
  · intro u hu v hv uv
    obtain ⟨i,_,rfl⟩ := mem_image.mp hu
    obtain ⟨j,_,rfl⟩ := mem_image.mp hv
    have e : ((f i).val:ℤ)<(f j).val := by
      by_contra! no
      have many := mul_le_mul_of_nonneg_left no SI.le
      dsimp [y] at uv
      omega
    have h := mul_le_mul_of_nonneg_left (show ((f i).val:ℤ)+1≤(f j).val by omega) SI.le
    dsimp [y]
    linarith
  · intro v hv j
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    have fitI := fit i
    change a≤y i ∧ k+(S:ℤ)*((f i).val+1)≤a+(N:ℤ) ∧ _ at fitI
    have hi' : (j.val:ℤ)<(S:ℤ) := by exact_mod_cast j.isLt
    have upper : y i+(S:ℤ)≤a+(N:ℤ) := by dsimp [y];linarith [fitI.2.1]
    have hh : a≤y i+(j.val:ℤ) ∧ y i+(j.val:ℤ)<a+(N:ℤ) := by omega
    rw [soleCover_reads h hz _ hh]
    have EQ : (y i+(j.val:ℤ)-k).toNat=(actualTile.symm (f i,j)).val := by
      change (y i+(j.val:ℤ)-k).toNat=j.val+S*(f i).val
      have X : y i+(j.val:ℤ)-k=↑(j.val+S*(f i).val) := by push_cast;dsimp [y];ring
      rw [X,Int.toNat_natCast]
    rw [EQ,valueAt]
    have hJ := (mem_filter.mp hi).2 j
    simp [hJ]

theorem native_dense_fitting_zero_tiles {q S B : ℕ} (field : Fin S≃BinaryField q)
    (bit : BinaryRead q) (hb : bit≠0) (hq : 0<q) (hS : S=2^q)
    (large : (256:ℝ)*(S:ℝ)^4≤B) :
    ∃ (μ : Measure (Fin B→Bool)) (_ : IsProbabilityMeasure μ),
      FourFlagLaw μ (coeffFlagRate q) ∧ (∀ e : Equiv.Perm (Fin B),μ.map (fun x i=>x (e i))=μ) ∧
      FiniteWalsh8 (nativeGrainLaw field bit hq actualTile μ) ∧
      ∀ (N : ℕ) (a : ℤ) (θ : UnitRate), 0<N → 2*N≤B*S →
      (((B*S)+N:ℕ):ℝ)*(θ:ℝ)≤1/2 → 4≤N/S-1 →
      (((B*S:ℕ):ℝ)*(θ:ℝ)/4)*(Real.exp (-128)/128/(((B*S:ℕ):ℝ)^2*(S:ℝ)^6))*
        (1-4/((N/S-1:ℕ):ℝ)) ≤
        (denseLaw (B*S) θ (nativeGrainLaw field bit hq actualTile μ)).real
          (zeroTiles (N:=N) a S ((N/S-1)/4)) := by
  obtain ⟨μ,M,four,ex,eight,endpoint⟩:=
    native_fitting_dense_rare_endpoint field bit hb hq hS actualTile rfl large
  let _ := M
  refine ⟨μ,M,four,ex,eight,?_⟩
  intro N a θ hn hfit hstart hm
  let Q := nativeGrainLaw field bit hq (actualTile (B:=B)) μ
  have s0 : 0<S := by rw [hS];positivity
  let k := fun j (h : j∈coveringStarts (B*S) N a)=> Classical.choose (consecutive_full_tiles s0 h)
  let E (j : ℤ) := if h : j∈coveringStarts (B*S) N a then tileQuorum (S:=S) (k j h) else ∅
  let c := Real.exp (-128)/128/(((B*S:ℕ):ℝ)^2*(S:ℝ)^6)
  let z := 1-4/((N/S-1:ℕ):ℝ)
  have z0 : 0≤z := by
    apply sub_nonneg.mpr
    have h : (4:ℝ)≤((N/S-1:ℕ):ℝ) := by exact_mod_cast hm
    exact (div_le_one (by linarith)).2 h
  have c0 : 0≤c := by unfold c;positivity
  have pay (j : ℤ) (hj : j∈coveringStarts (B*S) N a) : c*z≤Q.real (E j) := by
    rw [show E j=tileQuorum (S:=S) (k j hj) by simp [E,hj]]
    have hq' := orientation_tile_quorum s0 (show 2≤N/S-1 by omega) (k j hj)
    have m := endpoint (tileQuorum (S:=S) (k j hj))
    have h := ENNReal.toReal_mono (measure_ne_top Q _) m
    rw [Measure.smul_apply,smul_eq_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal c0] at h
    exact (mul_le_mul_of_nonneg_left hq' c0).trans h
  have success (j : ℤ) (hj : j∈coveringStarts (B*S) N a) (start : BinaryLine)
      (hs : start∈soleStart (B*S) N a j) (w : ℤ→Grain (B*S)) (hw : w j∈E j) :
      denseRead start w∈zeroTiles (N:=N) a S ((N/S-1)/4) := by
    apply quorumPaintsZeroTiles s0 hj hs (k j hj)
      (Classical.choose_spec (consecutive_full_tiles s0 hj))
    simpa [E,hj] using hw
  have H := dense_cover_payload_bound hn (show N≤B*S by omega) a θ Q E
    (zeroTiles (N:=N) a S ((N/S-1)/4)) (zeroTiles_measurable _ _ _) (c*z) (mul_nonneg c0 z0) pay success
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_right (single_cover_lower_scale hn hfit θ hstart) (mul_nonneg c0 z0)).trans H

end
end C186AU
