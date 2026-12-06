module
public import C186AM.MarkerLaw

@[expose] public section


/-! The literal run event: exactly one start in the allowed first part
and no other starts in the checked first two subruns. -/
noncomputable section
open Classical Finset C186AL C186F
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option backward.isDefEq.respectTransparency false
namespace C186AM
variable {I : Type*} [Fintype I] [DecidableEq I] {H : ℕ}

def exactlyOne (k : ℕ) (A U : Finset I) (z : I→Fin H) : Prop :=
  ∃ i∈U,pattern k A (fun j=>decide (j=i)) z

def oneMarker (k : ℕ) (A U : Finset I) (z : I→Fin H) : ℝ :=
  ∑ i∈U,patIndicator k A (fun j=>decide (j=i)) z

theorem one_marker_shape {k : ℕ} {A U : Finset I} (sub : U⊆A) (z : I→Fin H) :
    oneMarker k A U z=if exactlyOne k A U z then 1 else 0 := by
  unfold oneMarker
  by_cases h:exactlyOne k A U z
  · rw [ite_eq_left h]
    rcases h with ⟨i,iu,hi⟩
    rw [sum_eq_single_of_mem i iu]
    · simp [patIndicator,hi]
    · intro j ju jn
      have e : ¬pattern k A (fun x=>decide (x=j)) z := by
        intro q
        have a := hi i (sub iu)
        have b := q i (sub iu)
        simp [Ne.symm jn] at a b
        rw [a] at b
        contradiction
      simp [patIndicator,e]
  · rw [ite_eq_right h]
    apply sum_eq_zero
    intro i iu
    have e : ¬pattern k A (fun x=>decide (x=i)) z := fun q=>h ⟨i,iu,q⟩
    simp [patIndicator,e]

theorem one_marker_square {k : ℕ} {A U : Finset I} (sub : U⊆A) (z : I→Fin H) :
    (oneMarker k A U z)^2=oneMarker k A U z := by rw [one_marker_shape sub];split <;> norm_num

theorem one_marker_nonneg {k : ℕ} {A U : Finset I} (sub : U⊆A) (z : I→Fin H) :
    0≤oneMarker k A U z := by rw [one_marker_shape sub];split <;> norm_num

theorem one_point_prob (q : ℝ) {A : Finset I} {i : I} (ai : i∈A) :
    (∏ j∈A,bitLaw q (decide (j=i)))=q*(1-q)^(A.card-1) := by
  rw [←prod_erase_mul A _ ai]
  have eq : (∏ j∈A.erase i,bitLaw q (decide (j=i)))=(1-q)^(A.card-1) := by
    calc
      _=∏ _j∈A.erase i,(1-q) := by
        apply prod_congr rfl
        intro j hj
        simp [bitLaw,(mem_erase.mp hj).1]
      _=_ := by rw [prod_const,card_erase_of_mem ai]
  rw [eq]
  simp [bitLaw,mul_comm]

theorem one_marker_moment (hH : 0<H) {k : ℕ} (hk : k≤H) {A U : Finset I}
    (sub : U⊆A) :
    ex (actualBins I H) (oneMarker k A U)=
      (U.card:ℝ)*((k:ℝ)/H)*(1-(k:ℝ)/H)^(A.card-1) := by
  unfold oneMarker
  simp only [ex,mul_sum,sum_comm (s:=(univ : Finset (I→Fin H))) (t:=U)]
  change (∑ i∈U,ex (actualBins I H) (patIndicator k A (fun j=>decide (j=i))))=_
  calc
    _=∑ _i∈U,((k:ℝ)/H)*(1-(k:ℝ)/H)^(A.card-1) := by
      apply sum_congr rfl
      intro i hi
      rw [pattern_moment hH hk,one_point_prob _ (sub hi)]
    _=_ := by rw [sum_const,nsmul_eq_mul];ring

theorem disjoint_one_markers (hH : 0<H) {k : ℕ} (hk : k≤H)
    {A B U V : Finset I} (dis : Disjoint A B) :
    ex (actualBins I H) (fun z=>oneMarker k A U z*oneMarker k B V z)=
      ex (actualBins I H) (oneMarker k A U)*ex (actualBins I H) (oneMarker k B V) := by
  have hx (f : I→(I→Fin H)→ℝ) (S : Finset I) :
    ex (actualBins I H) (fun z=>∑ i∈S,f i z)=∑ i∈S,ex (actualBins I H) (f i) := by
    simp only [ex,mul_sum]
    exact sum_comm
  simp only [oneMarker,sum_mul,mul_sum]
  simp_rw [hx,disjoint_pattern_product hH hk dis]
  rw [show oneMarker (H:=H) k A U=(fun z=>∑ i∈U,patIndicator k A (fun j=>decide (j=i)) z) from rfl,
    show oneMarker (H:=H) k B V=(fun z=>∑ i∈V,patIndicator k B (fun j=>decide (j=i)) z) from rfl]
  simp only [hx,sum_mul,mul_sum]

theorem true_zero_pattern (hH : 0<H) {k : ℕ} (hk : k≤H) (A : Finset I) :
    ex (actualBins I H) (patIndicator k A (fun _=>false))=(1-(k:ℝ)/H)^A.card := by
  rw [pattern_moment hH hk]
  simp [bitLaw]

end C186AM
