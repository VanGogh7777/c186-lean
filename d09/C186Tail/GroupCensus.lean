module
public import C186Tail.CutJoin

@[expose] public section

/-! The same two-color grouping for the short and separated-chunk
steps. Leftover physical starts are charged explicitly, never deleted
without their fraction bound. -/
noncomputable section
namespace C186Tail
open Classical Finset MeasureTheory C186AT C186Intensity C186Pivot
open scoped ENNReal C186AR
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

def fullColors (N k g c : ℕ) : Finset ℕ :=
  (range (labelCount N k/g)).filter (fun j=>j%2=c)

theorem full_color_fit {N k g c j : ℕ} (h : j∈fullColors N k g c) :
    (j+1)*g≤labelCount N k := by
  have h' := Nat.mul_le_mul_right g (Nat.succ_le_of_lt
    (Finset.mem_range.mp (Finset.mem_filter.mp h).1))
  exact h'.trans (Nat.div_mul_le_self _ _)

private theorem sum_full_groups {G : Type*} [AddCommMonoid G] (m g : ℕ) (F : ℕ→G) :
    (∑ j∈range m,∑ b∈groupLabels g j,F b)=∑ b∈range (m*g),F b := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ,ih,groupLabels]
    simp only [Finset.range_eq_Ico]
    exact Finset.sum_Ico_consecutive _ (Nat.zero_le _)
      (Nat.mul_le_mul_right _ (Nat.le_succ _))

theorem group_fraction_is_many_bad {N k g j : ℕ} {a : ℤ} {s t : ℝ}
    (gp : 0<g) (fits : (j+1)*g≤labelCount N k) :
    {y | s<groupFraction a k g j t y}=manyBad a N k t s (groupLabels g j) := by
  let A := groupLabels g j
  let p (y : BinaryLine) (b : ℕ) :=
    (labelWidth k:ℝ)/Real.log t<discrepancy (localWord a b k y)
  have ag : A.card=g := by
    dsimp [A]
    rw [groupLabels,Nat.card_Ico,Nat.succ_mul,Nat.add_sub_cancel_left]
  have filter (y : BinaryLine) :
      A.filter (p y)=A∩badLabels a N k t y := by
    ext b
    simp only [Finset.mem_filter,Finset.mem_inter,badLabels]
    exact ⟨fun h=>⟨h.1,group_labels_fit fits h.1,h.2⟩,fun h=>⟨h.1,h.2.2⟩⟩
  ext y
  have G : (0:ℝ)<g := by exact_mod_cast gp
  change s < ((A.filter (p y)).card:ℝ)/g ↔
    s*(A.card:ℝ)<((A∩badLabels a N k t y).card:ℝ)
  rw [lt_div_iff₀ G,ag,filter]

private theorem full_bad_budget {a : ℤ} {N k g : ℕ} {t : ℝ} (y : BinaryLine) (gp : 0<g) :
    ((badLabels a N k t y).card:ℝ) ≤
      (g:ℝ)*(∑ j∈range (labelCount N k/g),groupFraction a k g j t y)+
        (labelCount N k % g:ℕ) := by
  let n := labelCount N k
  let m := n/g
  let S := badLabels a N k t y
  let F (b : ℕ) : ℝ := if b∈S then 1 else 0
  have sub : S⊆range n := by rw [←starts_eq_range]; exact Finset.filter_subset _ _
  have bCount : (S.card:ℝ)=∑ b∈range n,F b := by
    unfold F
    rw [←Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr sub,Finset.sum_const,nsmul_eq_mul,mul_one]
  have G : (g:ℝ)≠0 := by exact_mod_cast gp.ne'
  have split (j : ℕ) (hj : j∈range m) : ∑ b∈groupLabels g j,F b =
      (g:ℝ)*groupFraction a k g j t y := by
    have H := (Nat.mul_le_mul_right g (Nat.succ_le_of_lt (Finset.mem_range.mp hj))).trans
      (Nat.div_mul_le_self n g)
    let U := groupLabels g j
    have filter :
        U.filter (fun b=>b∈S)=U.filter (fun b=>(labelWidth k:ℝ)/Real.log t<
          discrepancy (localWord a b k y)) := by
      ext b
      simp only [Finset.mem_filter,S,badLabels]
      constructor
      · intro z; exact ⟨z.1,z.2.2⟩
      · intro z; exact ⟨z.1,group_labels_fit H z.1,z.2⟩
    unfold F groupFraction
    rw [←Finset.sum_filter,filter,Finset.sum_const,nsmul_eq_mul,mul_one]
    field_simp
    rfl
  have left : (∑ b∈range (m*g),F b)=g*∑ j∈range m,groupFraction a k g j t y := by
    rw [←sum_full_groups,mul_sum]
    exact Finset.sum_congr rfl split
  have mg : m*g≤n := Nat.div_mul_le_self _ _
  have right : (∑ b∈Finset.Ico (m*g) n,F b)≤(n%g:ℕ) := by
    calc
      _ ≤ ∑ _b∈Finset.Ico (m*g) n,(1:ℝ) := Finset.sum_le_sum (fun b _=>by
        unfold F; split <;> norm_num)
      _ = _ := by
        have q := Nat.mod_add_div n g
        rw [Nat.mul_comm g (n/g)] at q
        change n%g+m*g=n at q
        have e : n-m*g=n%g := by omega
        simp [Finset.sum_const,Nat.card_Ico,e]
  rw [bCount,Finset.range_eq_Ico,←Finset.sum_Ico_consecutive _ (Nat.zero_le (m*g)) mg,
    ←Finset.range_eq_Ico,left]
  exact add_le_add le_rfl right

theorem original_many_bad_forces_color {a : ℤ} {N k g : ℕ} {t s : ℝ}
    (y : BinaryLine) (gp : 0<g) (s0 : 0≤s)
    (rem : ((labelCount N k%g:ℕ):ℝ)≤s*(labelCount N k:ℝ)/2)
    (large : s<badFraction a N k t y) :
    ∃ c<2,s*(labelCount N k/g:ℕ)/4<∑ j∈fullColors N k g c,groupFraction a k g j t y := by
  let n := labelCount N k
  let m := n/g
  let F (j : ℕ) := groupFraction a k g j t y
  have gpos : (0:ℝ)<g := by exact_mod_cast gp
  have bnd := full_bad_budget y gp (a:=a) (N:=N) (k:=k) (t:=t)
  rw [badFraction,starts_eq_range,Finset.card_range] at large
  change s<((badLabels a N k t y).card:ℝ)/(n:ℝ) at large
  have np : 0<n := by
    by_contra! n0
    rw [Nat.eq_zero_of_le_zero n0,Nat.cast_zero,div_zero] at large
    exact (not_lt_of_ge s0) large
  have nr : (0:ℝ)<(n:ℝ) := by exact_mod_cast np
  have cut := (lt_div_iff₀ nr).mp large
  have q : s*n/2 < (g:ℝ)*(∑ j∈range m,F j) := by
    change ((n%g:ℕ):ℝ)≤s*(n:ℝ)/2 at rem
    change ((badLabels a N k t y).card:ℝ)≤(g:ℝ)*(∑ j∈range m,F j)+(n%g:ℕ) at bnd
    linarith only [cut,rem,bnd]
  have mG : (m:ℝ)*(g:ℝ)≤n := by exact_mod_cast Nat.div_mul_le_self n g
  have X : s*(m:ℝ)/2 < ∑ j∈range m,F j := by
    apply (lt_of_mul_lt_mul_left _ gpos.le)
    have ee := mul_le_mul_of_nonneg_left mG s0
    nlinarith only [ee,q]
  have colorEq : (∑ j∈range m,F j)=
      (∑ j∈fullColors N k g 0,F j)+(∑ j∈fullColors N k g 1,F j) := by
    let a := fun j : ℕ=>j%2=0
    have e : (range m).filter (fun j=>¬a j)=fullColors N k g 1 := by
      ext j
      simp only [fullColors,Finset.mem_filter,a,m]
      exact and_congr_right (fun _=>by omega)
    rw [←e,←Finset.sum_filter_add_sum_filter_not (range m) a]
    rfl
  rw [colorEq] at X
  by_cases H : s*m/4 < ∑ j∈fullColors N k g 0,F j
  · exact ⟨0,by decide,H⟩
  · exact ⟨1,by decide,by linarith only [X,le_of_not_gt H]⟩

theorem original_many_bad_forces_heavy_groups {a : ℤ} {N k g K : ℕ} {t s : ℝ}
    (y : BinaryLine) (gp : 0<g) (s0 : 0≤s)
    (rem : ((labelCount N k%g:ℕ):ℝ)≤s*(labelCount N k:ℝ)/2)
    (pack : (K:ℝ)≤s*(labelCount N k/g:ℕ)/8)
    (large : s<badFraction a N k t y) :
    ∃ c<2,∃ U∈(fullColors N k g c).powersetCard K,∀ j∈U,s/8<groupFraction a k g j t y := by
  obtain ⟨c,cc,H⟩:=original_many_bad_forces_color y gp s0 rem large
  let F (j : ℕ) := groupFraction a k g j t y
  let C := fullColors N k g c
  let B := C.filter (fun j=>s/8<F j)
  have lim (j : ℕ) : F j≤1 := by
    change groupFraction a k g j t y≤1
    rw [←group_response_exact a k g j t y]
    exact (group_response_unit _ _ _ _ _ _).2
  have Q : ∑ j∈C,F j≤(B.card:ℝ)+(s/8)*C.card := by
    calc
      _ ≤ ∑ j∈C,((if s/8<F j then (1:ℝ) else 0)+s/8) := by
        apply Finset.sum_le_sum
        intro j _
        split_ifs with P
        · linarith only [lim j,s0]
        · linarith only [le_of_not_gt P]
      _ = _ := by
        rw [Finset.sum_add_distrib,←Finset.sum_filter,Finset.sum_const,Finset.sum_const]
        simp [B,nsmul_eq_mul,mul_comm]
  have Cmax : (C.card:ℝ)≤(labelCount N k/g:ℕ) := by
    have h : C.card≤labelCount N k/g := (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)
    exact_mod_cast h
  have bg : (K:ℝ)≤B.card := by nlinarith only [H,Q,pack,mul_le_mul_of_nonneg_left Cmax (by positivity : 0≤s/8)]
  have h : K≤B.card := by exact_mod_cast bg
  obtain ⟨U,BU,UC⟩:=Finset.exists_subset_card_eq h
  refine ⟨c,cc,U,Finset.mem_powersetCard.mpr ⟨BU.trans (Finset.filter_subset _ _),UC⟩,?_⟩
  exact fun j jU=>(Finset.mem_filter.mp (BU jU)).2

end C186Tail
