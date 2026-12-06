module
public import C186AM.TopAnchor
public import C186AL.DyadicPacket

@[expose] public section


/-! At depth one the bottom starts inside the actual covering top cell
are the children. Construct the original least-dyadic affine packet on
those starts and uniformly bound its protected all-on mass. -/
noncomputable section
open Classical Finset C186AL
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option backward.isDefEq.respectTransparency false
namespace C186AM

theorem adequate_exists (s m : ℕ) : ∃ k : ℕ,s≤k ∧ m+1≤2^k :=
  ⟨max s (m+1),le_max_left _ _,(le_max_right _ _).trans
    (show max s (m+1)<2^(max s (m+1)) from Nat.lt_two_pow_self).le⟩

def adequatePower (s m : ℕ) : ℕ := Nat.find (adequate_exists s m)

theorem adequate_spec (s m : ℕ) :
    s≤adequatePower s m ∧ m+1≤2^(adequatePower s m) :=
  Nat.find_spec (adequate_exists s m)

theorem adequate_least {s m k : ℕ} (hs : s≤k) (hm : m+1≤2^k) :
    adequatePower s m≤k := Nat.find_min' (adequate_exists s m) ⟨hs,hm⟩

theorem adequate_upper (s m : ℕ) :
    2^(adequatePower s m)≤2*max (2^s) (m+1) := by
  let k := adequatePower s m
  have q : s≤k := (adequate_spec s m).1
  by_cases h:k=s
  · change 2^k≤_
    rw [h]
    have a := le_max_left (2^s) (m+1)
    omega
  · have r : s≤k-1 := by omega
    have b : ¬m+1≤2^(k-1) := by
      intro e
      have v := adequate_least r e
      change k≤k-1 at v
      omega
    have nk : k-1+1=k := by omega
    change 2^k≤_
    rw [←nk,pow_succ, mul_comm]
    exact Nat.mul_le_mul_left _ ((le_of_not_ge b).trans (le_max_right _ _))

def insideStarts {H : ℕ} (S : ℕ) (z : StripWord H) (l r : Strip H) : Finset (Strip H) :=
  univ.filter (fun j=>l.val≤j.val ∧ j.val<r.val ∧ marker (H/S) (z j)=true)

def depthOne (s m length : ℕ) (s0 : 0<s) : PacketTree (1/(2:ℝ)^s) :=
  .node m (dyadicNode (adequatePower s m) s m length (s0.trans_le (adequate_spec _ _).1)
    (adequate_spec _ _).1 (adequate_spec _ _).2) (fun _=>.leaf)

theorem depth_one_exact {s m length : ℕ} (s0 : 0<s) {b η : ℝ}
    (b0:0<b) (b1:b<1) (η0:0≤η)
    (p0 : 0≤1/(2:ℝ)^s) (p1 : 1/(2:ℝ)^s≤1) :
    (evaluate p0 p1 b0 b1 η0 (depthOne s m length s0)).certified=
      updateCap b η length m/(2:ℝ)^(adequatePower s m) := by
  unfold depthOne
  rw [evaluated_node_certificate,dyadic_node_size,Nat.cast_pow,Nat.cast_ofNat]
  unfold chosenWeight
  rw [dyadic_node_length]
  have eq : ((Finset.univ : Finset (Fin (m+1))).inf' ⟨0,mem_univ _⟩
      (fun _ => (evaluate p0 p1 b0 b1 η0 (.leaf : PacketTree (1/(2:ℝ)^s))).certified))=1 := by
    simp only [evaluated_leaf_certificate]
    obtain ⟨i,_,e⟩ := Finset.exists_mem_eq_inf' (s:=(univ : Finset (Fin (m+1)))) ⟨0,mem_univ _⟩ (fun _=> (1:ℝ))
    exact e
  rw [eq,min_eq_right (updateCap_range b0 b1 η0 length m).2.le]

def uniformRootFloor (b η : ℝ) (H B s : ℕ) : ℝ :=
  (b*(1+(3*H:ℕ))^(-η)/((B:ℝ)+1))/(2*(max (2^s:ℕ) B:ℕ))

theorem uniform_root_certificate {H B s m length : ℕ} {b η : ℝ}
    (b0:0<b) (b1:b<1) (η0:0≤η) (s0:0<s) (len : length≤3*H) (card : m+1≤B)
    (p0 : 0≤1/(2:ℝ)^s) (p1 : 1/(2:ℝ)^s≤1) :
    uniformRootFloor b η H B s≤
      (evaluate p0 p1 b0 b1 η0 (depthOne s m length s0)).certified := by
  rw [depth_one_exact s0 b0 b1 η0 p0 p1]
  unfold uniformRootFloor updateCap
  have a : (1+(length:ℝ))≤1+((3*H:ℕ):ℝ) := by exact_mod_cast Nat.add_le_add_left len 1
  have ab := Real.rpow_le_rpow_of_nonpos (by positivity : (0:ℝ)<1+length) a (neg_nonpos.mpr η0)
  have mm : (m:ℝ)+2≤(B:ℝ)+1 := by
    have l : (m:ℝ)+1≤B := by exact_mod_cast card
    linarith
  have cap : b*(1+((3*H:ℕ):ℝ))^(-η)/((B:ℝ)+1)≤b*(1+(length:ℝ))^(-η)/((m:ℝ)+2) := by
    apply div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ab b0.le) (by positivity) |>.trans
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    exact mul_le_mul_of_nonneg_left mm (by positivity)
  have Q : (2:ℝ)^(adequatePower s m)≤2*((max (2^s:ℕ) B:ℕ):ℝ) := by
    exact_mod_cast (adequate_upper s m).trans (Nat.mul_le_mul_left 2 (max_le_max le_rfl card))
  refine (div_le_div_of_nonneg_right cap (by positivity)).trans ?_
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  exact mul_le_mul_of_nonneg_left Q (by positivity)

theorem root_from_markers {H S B s : ℕ} {b η : ℝ} (hH:0<H) (hS:0<S) (dv:S∣H)
    (s0:0<s) (b0:0<b) (b1:b<1) (η0:0≤η)
    (p0 : 0≤1/(2:ℝ)^s) (p1 : 1/(2:ℝ)^s≤1)
    (z : StripWord H) (good : topGood z)
    (budget : (univ.filter (fun i=>marker (H/S) (z i)=true)).card≤B) :
    ∃ l r : Strip H,∃ m : ℕ,l.val<H ∧ 2*H≤r.val ∧ l.val<r.val ∧
      marker 1 (z l)=true ∧ marker 1 (z r)=true ∧
      (∀ x : Strip H,l.val<x.val → x.val<r.val → marker 1 (z x)=false) ∧
      m+1=(insideStarts S z l r).card ∧
      (let a := evaluate p0 p1 b0 b1 η0 (depthOne s m (r.val-l.val) s0)
       (1/(2:ℝ)^s)*uniformRootFloor b η H B s≤a.lawFun a.oneWord) := by
  obtain ⟨l,r,hl,hr,lr,tl,tr,bl,_,cut⟩:=top_anchors hH hS dv good
  let F := insideStarts S z l r
  have one : l∈F := mem_filter.mpr ⟨mem_univ _,le_rfl,lr,bl⟩
  let m := F.card-1
  have cm : m+1=F.card := Nat.sub_add_cancel (card_pos.mpr ⟨l,one⟩)
  have bnd : m+1≤B := by
    rw [cm]
    apply (card_le_card ?_).trans budget
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2.2.2⟩
  have ln : r.val-l.val≤3*H := by have := r.isLt;omega
  refine ⟨l,r,m,hl,hr,lr,tl,tr,cut,cm,?_⟩
  have c := uniform_root_certificate b0 b1 η0 s0 ln bnd p0 p1
  have z := evaluated_all_on p0 p1 b0 b1 η0 (depthOne s m (r.val-l.val) s0)
  exact (mul_comm _ _).le.trans ((mul_le_mul_of_nonneg_right c p0).trans z)

end C186AM
