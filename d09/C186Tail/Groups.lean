module
public import C186Tail.Labels
public import C186Environment.OffContact

@[expose] public section

/-! Actual label support for the original padded window. Grouping
respects complete three-bin supports, not just left endpoints. -/
noncomputable section
namespace C186Tail
open Classical Finset MeasureTheory ProbabilityTheory C186Intensity C186AT C186Environment C186Pivot
open scoped ENNReal C186AR C186AS
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

/-- For a nonempty window or the degenerate empty one, this is the literal
number of dyadic bins with left endpoint in the physical prefix. -/
def labelCount (N k : ℕ) : ℕ := if N=0 then 0 else (N-1)/labelWidth k+1

theorem starts_eq_range (N k : ℕ) : starts N k=range (labelCount N k) := by
  by_cases hz : N=0
  · subst N; simp [starts,labelCount]
  rw [labelCount,ite_eq_right hz]
  ext b
  have L : 0<labelWidth k := pow_pos (by decide) _
  have BL : b≤b*labelWidth k := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left b L
  simp only [starts,mem_filter,mem_range,Nat.lt_succ_iff]
  constructor
  · rintro ⟨_,h⟩
    exact (Nat.le_div_iff_mul_le L).2 (by omega)
  · intro h
    have q := (Nat.le_div_iff_mul_le L).1 h
    omega

def groupLabels (g j : ℕ) : Finset ℕ := Finset.Ico (j*g) ((j+1)*g)

def groupSites (a : ℤ) (k g j : ℕ) : Finset ℤ :=
  (groupLabels g j).biUnion (fun b=>testSites a b k 0 (3*labelWidth k))

theorem group_labels_fit {N k g j : ℕ} (h : (j+1)*g≤labelCount N k) :
    groupLabels g j⊆starts N k := by
  rw [starts_eq_range]
  intro b hb
  exact Finset.mem_range.mpr ((Finset.mem_Ico.mp hb).2.trans_le h)

theorem group_sites_in_pad {N j k g : ℕ} (fit : (j+1)*g≤labelCount N k)
    (hk : k∈scales N) (a x : ℤ) (hx : x∈groupSites a k g j) :
    a≤x ∧ x<a+((4*N:ℕ):ℤ) := by
  obtain ⟨b,hb,hx⟩:=Finset.mem_biUnion.mp hx
  exact test_sites_in_pad (group_labels_fit fit hb) hk le_rfl a x hx

theorem group_support_bounds {j k g : ℕ} (a x : ℤ) (hx : x∈groupSites a k g j) :
    a+((j*g*labelWidth k:ℕ):ℤ)≤x ∧
      x<a+(((j+1)*g+2)*labelWidth k:ℕ) := by
  obtain ⟨b,hb,hs⟩:=Finset.mem_biUnion.mp hx
  obtain ⟨n,hn,rfl⟩:=Finset.mem_map.mp hs
  obtain ⟨lo,hi⟩:=Finset.mem_Ico.mp hb
  have nS := (Finset.mem_Ico.mp hn).2
  have B := Nat.mul_le_mul_right (labelWidth k) lo
  have H := Nat.mul_le_mul_right (labelWidth k) hi
  rw [Nat.succ_mul] at H
  have upNat : b*labelWidth k+n<((j+1)*g+2)*labelWidth k := by
    rw [Nat.add_mul]
    omega
  have lowNat : j*g*labelWidth k≤b*labelWidth k+n := by omega
  have loZ : ((j*g*labelWidth k:ℕ):ℤ)≤((b*labelWidth k+n:ℕ):ℤ) := by exact_mod_cast lowNat
  have upZ : ((b*labelWidth k+n:ℕ):ℤ)<((((j+1)*g+2)*labelWidth k:ℕ):ℤ) := by exact_mod_cast upNat
  change _≤a+((b*labelWidth k+n:ℕ):ℤ) ∧ a+((b*labelWidth k+n:ℕ):ℤ)<_
  exact ⟨by omega,by omega⟩

/-- Coloring the actual consecutive groups by parity leaves a physical
gap of at least `(g-2)L`, including the terminal two-bin extension. -/
theorem actual_group_sep {D j j' k g : ℕ} (hg : 2≤g)
    (gap : D≤(g-2)*labelWidth k) (apart : j+2≤j')
    (a x z : ℤ) (hx : x∈groupSites a k g j) (hz : z∈groupSites a k g j') :
    x+(D:ℤ)≤z := by
  have X := (group_support_bounds a x hx).2
  have Z := (group_support_bounds a z hz).1
  have t : ((j+1)*g+2)+(g-2)=(j+2)*g := by
    calc
      _ = (j+1)*g+g := by omega
      _ = (Nat.succ (j+1))*g := (Nat.succ_mul _ _).symm
      _ = _ := rfl
  have r := Nat.mul_le_mul_right (labelWidth k) (Nat.mul_le_mul_right g apart)
  rw [←t,Nat.add_mul] at r
  have H : ((j+1)*g+2)*labelWidth k+D≤j'*g*labelWidth k := by omega
  have R : (((((j+1)*g+2)*labelWidth k:ℕ):ℤ)+(D:ℤ))≤((j'*g*labelWidth k:ℕ):ℤ) := by exact_mod_cast H
  omega

theorem actual_color_sep {D j j' k g : ℕ} (hg : 2≤g) (gap : D≤(g-2)*labelWidth k)
    (color : j%2=j'%2) (ne : j≠j') (a x z : ℤ)
    (hx : x∈groupSites a k g j) (hz : z∈groupSites a k g j') :
    x+(D:ℤ)≤z ∨ z+(D:ℤ)≤x := by
  rcases lt_or_gt_of_ne ne with less|more
  · exact Or.inl (actual_group_sep hg gap (by omega : j+2≤j') a x z hx hz)
  · exact Or.inr (actual_group_sep hg gap (by omega : j'+2≤j) a z x hz hx)

theorem label_mem_group_site {g j b k : ℕ} (hb : b∈groupLabels g j) (a : ℤ)
    (i : Fin (3*labelWidth k)) :
    labelPosition a b k i.val∈groupSites a k g j := by
  apply Finset.mem_biUnion.mpr
  refine ⟨b,hb,Finset.mem_map.mpr ⟨i.val,?_,rfl⟩⟩
  exact Finset.mem_Ico.mpr ⟨Nat.zero_le _,i.isLt⟩

/-- The response function of a contiguous group acts only on the genuine
physical group word; the local type cannot read adjacent groups. -/
def groupResponse (a : ℤ) (k g j : ℕ) (t : ℝ) (w : groupSites a k g j→Bool) : ℝ :=
  (((groupLabels g j).attach.filter (fun b=>(labelWidth k:ℝ)/Real.log t <
    discrepancy (fun i=>w ⟨labelPosition a b.val k i.val,label_mem_group_site b.property a i⟩))).card:ℝ)/g

def groupFraction (a : ℤ) (k g j : ℕ) (t : ℝ) (y : BinaryLine) : ℝ :=
  (((groupLabels g j).filter (fun b=>(labelWidth k:ℝ)/Real.log t <
      discrepancy (localWord a b k y))).card:ℝ)/g

theorem group_response_exact (a : ℤ) (k g j : ℕ) (t : ℝ) (y : BinaryLine) :
    groupResponse a k g j t (fun i=>y i.val)=groupFraction a k g j t y := by
  unfold groupResponse groupFraction
  have eq (b : (groupLabels g j)) :
    (fun i : Fin (3*labelWidth k)=>y (labelPosition a b.val k i.val))=
      localWord a b.val k y := by funext i; simp [labelPosition,localWord,C186AR.view,Nat.cast_add,add_assoc]
  simp_rw [eq]
  congr 2
  let p (b : ℕ) := (labelWidth k:ℝ)/Real.log t < discrepancy (localWord a b k y)
  change ((groupLabels g j).attach.filter (fun b=>p b.val)).card=((groupLabels g j).filter p).card
  rw [Finset.filter_attach p (groupLabels g j),Finset.card_map,Finset.card_attach]

theorem group_response_unit (a : ℤ) (k g j : ℕ) (t : ℝ) (w : groupSites a k g j→Bool) :
    groupResponse a k g j t w∈Set.Icc (0:ℝ) 1 := by
  constructor
  · unfold groupResponse; positivity
  · by_cases h : g=0
    · simp [groupResponse,h]
    have gp : (0:ℝ)<g := by exact_mod_cast Nat.pos_of_ne_zero h
    unfold groupResponse
    apply (div_le_iff₀ gp).2
    rw [one_mul]
    let p (b : ↥(groupLabels g j)) := (labelWidth k:ℝ)/Real.log t <
      discrepancy (fun i=>w ⟨labelPosition a b.val k i.val,label_mem_group_site b.property a i⟩)
    have card := Finset.card_filter_le ((groupLabels g j).attach) p
    have c : (groupLabels g j).card=g := by
      rw [groupLabels,Nat.card_Ico,Nat.succ_mul,Nat.add_sub_cancel_left]
    rw [Finset.card_attach,c] at card
    exact_mod_cast card

end C186Tail
