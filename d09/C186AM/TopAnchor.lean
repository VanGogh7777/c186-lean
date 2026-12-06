module
public import C186AM.OneMarker

@[expose] public section


/-! Unconditional positive-probability actual top cell on the 3H strip.
Exactly one high marker in each guard and none elsewhere is enough. -/
noncomputable section
open Classical Finset C186AL C186F
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option backward.isDefEq.respectTransparency false
namespace C186AM

def zone {N : ℕ} (a L : ℕ) (b : a+L≤N) : Finset (Fin N) :=
  univ.map ⟨fun j : Fin L=>⟨a+j.val,by have := j.isLt;omega⟩,
    fun _ _ e=>Fin.ext (Nat.add_left_cancel (congrArg Fin.val e))⟩

theorem zone_card {N : ℕ} (a L : ℕ) (b : a+L≤N) : (zone a L b).card=L := by
  simp [zone]

theorem zone_mem {N : ℕ} {a L : ℕ} (b : a+L≤N) (j : Fin N) :
    j∈zone a L b ↔ a≤j.val ∧ j.val<a+L := by
  constructor
  · intro h
    obtain ⟨i,_,e⟩ := mem_map.mp h
    have he := congrArg Fin.val e
    change a+i.val=j.val at he
    have hi:=i.isLt
    omega
  · rintro ⟨ha,hb⟩
    apply mem_map.mpr
    refine ⟨⟨j.val-a,by omega⟩,mem_univ _,?_⟩
    exact Fin.ext (by change a+(j.val-a)=j.val;omega)

abbrev Strip (H : ℕ) := Fin (3*H)
abbrev StripWord (H : ℕ) := Strip H→Fin H
def leftGuard (H : ℕ) : Finset (Strip H) := zone 0 H (by omega)
def rightGuard (H : ℕ) : Finset (Strip H) := zone (2*H) H (by omega)

theorem guards_disjoint (H : ℕ) : Disjoint (leftGuard H) (rightGuard H) := by
  apply disjoint_left.mpr
  intro j a b
  have e := (zone_mem (by omega : 0+H≤3*H) j).mp a
  have k := (zone_mem (by omega : 2*H+H≤3*H) j).mp b
  omega

def topGood {H : ℕ} (z : StripWord H) : Prop :=
  ∃ l∈leftGuard H,∃ r∈rightGuard H,
    pattern 1 univ (fun j=>decide (j=l ∨ j=r)) z

def topWeight {H : ℕ} (z : StripWord H) : ℝ :=
  ∑ l∈leftGuard H,∑ r∈rightGuard H,
    patIndicator 1 univ (fun j=>decide (j=l ∨ j=r)) z

theorem top_shape {H : ℕ} (z : StripWord H) :
    topWeight z=if topGood z then 1 else 0 := by
  unfold topWeight
  by_cases h : topGood z
  · rw [ite_eq_left h]
    obtain ⟨l,hl,r,hr,e⟩:=h
    have d := disjoint_left.mp (guards_disjoint H)
    rw [sum_eq_single_of_mem l hl]
    · rw [sum_eq_single_of_mem r hr]
      · rw [patIndicator,ite_eq_left e]
      · intro r' hr' rn
        have n : ¬pattern 1 univ (fun j=>decide (j=l ∨ j=r')) z := by
          intro e'
          have rne : r≠l := fun k=>d hl (k ▸ hr)
          have a := e r (mem_univ r)
          have b := e' r (mem_univ r)
          simp [rne,Ne.symm rn] at a b
          rw [a] at b
          contradiction
        rw [patIndicator,ite_eq_right n]
    · intro l' hl' ln
      apply sum_eq_zero
      intro r' hr'
      have n : ¬pattern 1 univ (fun j=>decide (j=l' ∨ j=r')) z := by
        intro e'
        have lr : l≠r' := fun k=>d hl (k ▸ hr')
        have a := e l (mem_univ l)
        have b := e' l (mem_univ l)
        simp [Ne.symm ln,lr] at a b
        rw [a] at b
        contradiction
      rw [patIndicator,ite_eq_right n]
  · rw [ite_eq_right h]
    apply sum_eq_zero
    intro l hl
    apply sum_eq_zero
    intro r hr
    have n : ¬pattern 1 univ (fun j=>decide (j=l ∨ j=r)) z := fun e=>h ⟨l,hl,r,hr,e⟩
    rw [patIndicator,ite_eq_right n]

theorem top_anchors {H S : ℕ} (hH : 0<H) (hS : 0<S) (dv : S∣H) {z : StripWord H}
    (good : topGood z) :
    ∃ l r : Strip H,l.val<H ∧ 2*H≤r.val ∧ l.val<r.val ∧
      marker 1 (z l)=true ∧ marker 1 (z r)=true ∧
      marker (H/S) (z l)=true ∧ marker (H/S) (z r)=true ∧
      ∀ x : Strip H,l.val<x.val → x.val<r.val → marker 1 (z x)=false := by
  obtain ⟨l,hl,r,hr,e⟩:=good
  have la := (zone_mem (by omega : 0+H≤3*H) l).mp hl
  have rb := (zone_mem (by omega : 2*H+H≤3*H) r).mp hr
  have ml := e l (mem_univ l)
  have mr := e r (mem_univ r)
  simp at ml mr
  have s : 1≤H/S := (Nat.le_div_iff_mul_le hS).mpr (by simpa using Nat.le_of_dvd hH dv)
  refine ⟨l,r,by omega,by omega,by omega,ml,mr,marker_nested s _ ml,marker_nested s _ mr,?_⟩
  intro x a b
  have hl : x≠l := fun h=>by rw [h] at a;omega
  have hr : x≠r := fun h=>by rw [h] at b;omega
  simpa [hl,hr] using e x (mem_univ x)

theorem two_point_product {I : Type*} [DecidableEq I] {X : Finset I} {l r : I} (q : ℝ)
    (hl:l∈X) (hr:r∈X) (neq:l≠r) :
    (∏ j∈X,bitLaw q (decide (j=l ∨ j=r)))=q^2*(1-q)^(X.card-2) := by
  have hre : r∈X.erase l := mem_erase.mpr ⟨neq.symm,hr⟩
  rw [←prod_erase_mul X _ hl,←prod_erase_mul (X.erase l) _ hre]
  have h : (∏ j∈(X.erase l).erase r,bitLaw q (decide (j=l ∨ j=r)))=(1-q)^(X.card-2) := by
    calc
      _=∏ _j∈(X.erase l).erase r,(1-q) := by
        apply prod_congr rfl
        intro j hj
        simp [bitLaw,(mem_erase.mp hj).1,(mem_erase.mp (mem_erase.mp hj).2).1]
      _=_ := by rw [prod_const,card_erase_of_mem hre,card_erase_of_mem hl];congr 1
  rw [h]
  simp [bitLaw]
  ring

theorem true_top_probability {H : ℕ} (hH : 0<H) :
    ex (actualBins (Strip H) H) topWeight=(1-1/(H:ℝ))^(3*H-2) := by
  have exF (A : Finset (Strip H)) (f : Strip H→StripWord H→ℝ) :
      ex (actualBins (Strip H) H) (fun z=>∑ i∈A,f i z)=
        ∑ i∈A,ex (actualBins (Strip H) H) (f i) := by
    simp only [ex,mul_sum]
    exact sum_comm
  unfold topWeight
  simp_rw [exF,pattern_moment hH (show 1≤H from hH)]
  have e (l r : Strip H) (hl:l∈leftGuard H) (hr:r∈rightGuard H) :
      (∏ j : Strip H,bitLaw (1/(H:ℝ)) (decide (j=l ∨ j=r)))=
        (1/(H:ℝ))^2*(1-1/(H:ℝ))^(3*H-2) := by
    have neq : l≠r := fun k=>disjoint_left.mp (guards_disjoint H) hl (k ▸ hr)
    simpa only [card_univ,Fintype.card_fin,Nat.cast_one] using
      (two_point_product (1/(H:ℝ)) (mem_univ l) (mem_univ r) neq)
  calc
    _=∑ l∈leftGuard H,∑ r∈rightGuard H,(1/(H:ℝ))^2*(1-1/(H:ℝ))^(3*H-2) := by
      apply sum_congr rfl
      intro l hl
      exact sum_congr rfl (fun r hr=>by simpa only [Nat.cast_one] using e l r hl hr)
    _=_ := by
      simp [leftGuard,rightGuard,zone_card,sum_const,nsmul_eq_mul]
      have ne : (H:ℝ)≠0 := by exact_mod_cast hH.ne'
      field_simp [ne]

end C186AM
