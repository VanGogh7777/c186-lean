module
public import C186AN.LocalBounds

@[expose] public section


/-! The actual finite depth-two affine/residual law. Its evaluated
certificate is a minimum over the actual first-level child certificates
and the root cap, divided by the original least adequate dyadic size. -/
noncomputable section
open Classical Finset C186AM C186AL
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
namespace C186AN

def fieldCeil (s B : ℕ) : ℝ := 2*(max (2^s:ℕ) B:ℕ)
def capFloor (b η : ℝ) (L B : ℕ) : ℝ := b*(1+(L:ℝ))^(-η)/((B:ℝ)+1)
def twoFloor (b η : ℝ) (H L Bm Bb s : ℕ) : ℝ :=
  min (capFloor b η L Bb / fieldCeil s Bb) (capFloor b η (3*H) Bm) / fieldCeil s Bm

theorem field_ceil_pos (s B : ℕ) : 0<fieldCeil s B := by
  unfold fieldCeil
  have a : 0<(2:ℕ)^s := by positivity
  have c := a.trans_le (le_max_left (2^s) B)
  have d : (0:ℝ)<↑(max (2^s:ℕ) B) := by exact_mod_cast c
  positivity

theorem cap_floor_pos {b η : ℝ} (b0:0<b) (L B : ℕ) : 0<capFloor b η L B := by
  unfold capFloor
  positivity

theorem two_floor_pos {b η : ℝ} (b0:0<b) (H L Bm Bb s : ℕ) :
    0<twoFloor b η H L Bm Bb s :=
  div_pos (lt_min (div_pos (cap_floor_pos b0 _ _) (field_ceil_pos _ _))
    (cap_floor_pos b0 _ _)) (field_ceil_pos _ _)

theorem capped_weight_bound {b η : ℝ} (b0:0<b) (η0:0≤η) {len L m B : ℕ}
    (hL:len≤L) (hB:m+1≤B) : capFloor b η L B≤updateCap b η len m := by
  unfold capFloor updateCap
  have h : (1+(len:ℝ))≤1+(L:ℝ) := by exact_mod_cast Nat.add_le_add_left hL 1
  have hp := Real.rpow_le_rpow_of_nonpos (by positivity : (0:ℝ)<1+len) h (neg_nonpos.mpr η0)
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hp b0.le) (by positivity)).trans ?_
  have v : (m:ℝ)+1≤B := by exact_mod_cast hB
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  exact mul_le_mul_of_nonneg_left (by linarith only [v]) (by positivity)

theorem adequate_field_bound {s m B : ℕ} (hm:m+1≤B) :
    (2:ℝ)^(adequatePower s m)≤fieldCeil s B := by
  unfold fieldCeil
  exact_mod_cast (adequate_upper s m).trans (Nat.mul_le_mul_left 2 (max_le_max le_rfl hm))

theorem depth_one_local_certificate {b η : ℝ} {s m len L B : ℕ} (s0:0<s)
    (b0:0<b) (b1:b<1) (η0:0≤η)
    (p0:0≤1/(2:ℝ)^s) (p1:1/(2:ℝ)^s≤1)
    (hL:len≤L) (hB:m+1≤B) :
    capFloor b η L B / fieldCeil s B≤
      (evaluate p0 p1 b0 b1 η0 (depthOne s m len s0)).certified := by
  rw [depth_one_exact s0 b0 b1 η0 p0 p1]
  refine (div_le_div_of_nonneg_right (capped_weight_bound b0 η0 hL hB) (field_ceil_pos _ _).le).trans ?_
  apply (div_le_div_iff₀ (field_ceil_pos _ _) (by positivity)).mpr
  exact mul_le_mul_of_nonneg_left (adequate_field_bound hB) (updateCap_range b0 b1 η0 _ _).1.le

def rootNode (s m len : ℕ) (s0:0<s) : NodeData (1/(2:ℝ)^s) m :=
  dyadicNode (adequatePower s m) s m len (s0.trans_le (adequate_spec _ _).1)
    (adequate_spec _ _).1 (adequate_spec _ _).2

theorem bounded_two_level_certificate {b η : ℝ} {s m len H L Bm Bb : ℕ}
    (s0:0<s) (b0:0<b) (b1:b<1) (η0:0≤η) (p0:0≤1/(2:ℝ)^s) (p1:1/(2:ℝ)^s≤1)
    (C : Fin (m+1)→PacketTree (1/(2:ℝ)^s))
    (hL:len≤3*H) (hm:m+1≤Bm)
    (hc : ∀ j, capFloor b η L Bb / fieldCeil s Bb≤(evaluate p0 p1 b0 b1 η0 (C j)).certified) :
    twoFloor b η H L Bm Bb s≤
      (evaluate p0 p1 b0 b1 η0 (.node m (rootNode s m len s0) C)).certified := by
  rw [evaluated_node_certificate]
  unfold rootNode
  rw [dyadic_node_size, Nat.cast_pow,Nat.cast_ofNat]
  unfold chosenWeight
  rw [dyadic_node_length]
  unfold twoFloor
  refine (div_le_div_of_nonneg_right
    (min_le_min (Finset.le_inf' (⟨0,mem_univ _⟩ : (univ : Finset (Fin (m+1))).Nonempty) _ (fun j _=>hc j)) (capped_weight_bound b0 η0 hL hm))
    (field_ceil_pos _ _).le).trans ?_
  apply (div_le_div_iff₀ (field_ceil_pos _ _) (by positivity)).mpr
  refine mul_le_mul_of_nonneg_left (adequate_field_bound hm) ?_
  apply le_min
  · exact (div_pos (cap_floor_pos b0 _ _) (field_ceil_pos _ _)).le.trans (Finset.le_inf' (⟨0,mem_univ _⟩ : (univ : Finset (Fin (m+1))).Nonempty) _ (fun j _=>hc j))
  · exact (updateCap_range b0 b1 η0 _ _).1.le

variable {H S D : ℕ}

def budgetWithin (D : ℕ) (z : StripWord H) (l r : Strip H) := (insideStarts D z l r).card

structure ActualDepthTwo (H S D s : ℕ) (z : StripWord H) (s0:0<s) where
  l : Strip H
  r : Strip H
  leftGuard : l.val<H
  rightGuard : 2*H≤r.val
  ordered : l.val<r.val
  leftTop : marker 1 (z l)=true
  rightTop : marker 1 (z r)=true
  topConsecutive : ∀ i : Strip H,l.val < i.val→i.val<r.val→marker 1 (z i)=false
  leftMiddle : marker (H/D) (z l)=true
  rightMiddle : marker (H/D) (z r)=true
  m : ℕ
  reindex : Fin (m+1) ≃ ↥(insideStarts D z l r)
  n : Fin (m+1)→ℕ
  leafIndex : ∀ j : Fin (m+1), Fin (n j+1) ≃
    ↥(insideStarts S z (reindex j).val (childRight z D l r rightMiddle (reindex j)))

def ActualDepthTwo.child {z : StripWord H} {s : ℕ} {s0 : 0<s}
    (A : ActualDepthTwo H S D s z s0) (j : Fin (A.m+1)) :=
    depthOne s (A.n j)
       ((childRight z D A.l A.r A.rightMiddle (A.reindex j)).val-(A.reindex j).val.val) s0

def ActualDepthTwo.tree {z : StripWord H} {s : ℕ} {s0 : 0<s}
    (A : ActualDepthTwo H S D s z s0) : PacketTree (1/(2:ℝ)^s) :=
    .node A.m (rootNode s A.m (A.r.val-A.l.val) s0) A.child

theorem fin_reindex_nonempty {α : Type*} [DecidableEq α] (A : Finset α) (h : A.Nonempty) :
    ∃ m : ℕ, Nonempty (Fin (m+1) ≃ ↥A) := by
  refine ⟨A.card-1,⟨(Fintype.equivFinOfCardEq ?_).symm⟩⟩
  rw [Fintype.card_coe]
  exact (Nat.sub_add_cancel (Finset.card_pos.mpr h)).symm

theorem actual_two_level_tree {s : ℕ} (s0:0<s) (hH:0<H) (hS:0<S) (hD:0<D)
    (SD:S≤D) (sH:S∣H) (dH:D∣H) {z : StripWord H} (top : topGood z) :
    Nonempty (ActualDepthTwo H S D s z s0) := by
  obtain ⟨l,r,hl,hr,lr,tl,tr,_,_,tc⟩ := top_anchors hH hS sH top
  have k := one_le_cut hD (Nat.le_of_dvd hH dH)
  have u := marker_nested k _ tl
  have v := marker_nested k _ tr
  obtain ⟨m,⟨e⟩⟩:=fin_reindex_nonempty (insideStarts D z l r)
    ⟨l,mem_inside.mpr ⟨le_rfl,lr,u⟩⟩
  have h (j : Fin (m+1)) : ∃ n : ℕ, Nonempty
      (Fin (n+1) ≃ ↥(insideStarts S z (e j).val (childRight z D l r v (e j)))) :=
    fin_reindex_nonempty _ (child_leaf_nonempty (cut_le hS SD) v (e j))
  choose n f using h
  exact ⟨⟨l,r,hl,hr,lr,tl,tr,tc,u,v,m,e,n,fun j=>(f j).some⟩⟩

theorem actual_two_level_mass {z : StripWord H} {b η : ℝ} {s L Bm Bb : ℕ}
    (s0:0<s) (b0:0<b) (b1:b<1) (η0:0≤η) (p0:0≤1/(2:ℝ)^s) (p1:1/(2:ℝ)^s≤1)
    (A : ActualDepthTwo H S D s z s0)
    (budget : (allBottom D z).card≤Bm) (noVoids:NoVoids D L z) (locals:LocalBudget S L Bb z) :
    let a:=evaluate p0 p1 b0 b1 η0 A.tree
    (1/(2:ℝ)^s)*twoFloor b η H L Bm Bb s≤a.lawFun a.oneWord := by
  have rm : A.m+1=(insideStarts D z A.l A.r).card := by
    simpa using Fintype.card_congr A.reindex
  have cm : A.m+1≤Bm := by
    rw [rm]
    exact (card_le_card (fun j h=>mem_filter.mpr ⟨mem_univ j,(mem_inside.mp h).2.2⟩)).trans budget
  have Lh : A.r.val-A.l.val≤3*H := by have:=A.r.isLt;omega
  have cf (j : Fin (A.m+1)) : capFloor b η L Bb / fieldCeil s Bb≤
      (evaluate p0 p1 b0 b1 η0 (A.child j)).certified := by
    unfold ActualDepthTwo.child
    apply depth_one_local_certificate s0 b0 b1 η0 p0 p1
    · exact child_width_of_no_void A.rightMiddle _ noVoids
    · have nj : A.n j+1=(insideStarts S z (A.reindex j).val
          (childRight z D A.l A.r A.rightMiddle (A.reindex j))).card := by
        simpa using Fintype.card_congr (A.leafIndex j)
      rw [nj]
      exact local_children_budget A.rightMiddle _ noVoids locals
  have bound := bounded_two_level_certificate s0 b0 b1 η0 p0 p1 A.child Lh cm cf
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_right bound p0).trans (evaluated_all_on p0 p1 b0 b1 η0 A.tree)

end C186AN
