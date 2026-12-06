module
public import C186AL.Activation
public import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Ring

@[expose] public section


/-! Exact depth-one projection of the original common-uniform marks:
for dyadic S | H the top and bottom thresholds are integer cutoffs of the
S/H bins. At distinct sites the bins, not the two levels, are independent. -/
noncomputable section
open Classical Finset C186AL C186F
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option backward.isDefEq.respectTransparency false
namespace C186AM

variable {I : Type*} [Fintype I] [DecidableEq I] {H : ℕ}
def marker (k : ℕ) (z : Fin H) : Bool := decide (z.val<k)
def actualBins (I : Type*) [Fintype I] (H : ℕ) := independent (fun _ : I=>uniform (Fin H))
def bitLaw (q : ℝ) (b : Bool) := if b then q else 1-q
def pattern (k : ℕ) (A : Finset I) (v : I→Bool) (z : I→Fin H) : Prop :=
  ∀ i∈A,marker k (z i)=v i
def patIndicator (k : ℕ) (A : Finset I) (v : I→Bool) (z : I→Fin H) : ℝ :=
  if pattern k A v z then 1 else 0

theorem actual_bins_law (hH : 0<H) : law (actualBins I H) := by
  let : Nonempty (Fin H) := ⟨⟨0,hH⟩⟩
  exact independent_law _ (fun _=>uniform_law)

theorem marker_nested {j k : ℕ} (h : j≤k) (z : Fin H) :
    marker j z=true → marker k z=true := by
  simp [marker]
  omega

theorem cutoff_mass (k : ℕ) (hh : k≤H) :
    ex (uniform (Fin H)) (fun z=>if z.val<k then 1 else 0)=(k:ℝ)/H := by
  have a := uniform_event (s:={z : Fin H | z.val<k})
  have b : ((univ : Finset (Fin H)).filter (fun z=>z.val<k)).card=k := by
    rw [Fin.card_filter_val_lt,Nat.min_eq_right hh]
  calc
    _=C186AL.event (uniform (Fin H)) {z : Fin H | z.val<k} := by
      unfold C186AL.event
      congr 1
      funext z
      by_cases q:z.val<k <;> simp [q]
    _=_ := by simpa only [Set.mem_ofPred_eq,b,Fintype.card_fin] using a

theorem marker_bernoulli (hH : 0<H) {k : ℕ} (hk : k≤H) (g : Bool→ℝ) :
    ex (uniform (Fin H)) (fun z=>g (marker k z))=(1-(k:ℝ)/H)*g false+((k:ℝ)/H)*g true := by
  let : Nonempty (Fin H) := ⟨⟨0,hH⟩⟩
  have eq (z : Fin H) : g (marker k z)=g false+(g true-g false)*(if z.val<k then 1 else 0) := by
    by_cases zc:z.val<k <;> simp [marker,zc]
  simp only [eq,ex_add,ex_mul,ex_const uniform_law,cutoff_mass k hk]
  ring

theorem bottom_cutoff (hS : 0<S) (d : S∣H) (hH : 0<H) : ((H/S:ℕ):ℝ)/H=1/(S:ℝ) := by
  have d0 : (H/S)*S=H := Nat.div_mul_cancel d
  have dr : ((H/S:ℕ):ℝ)*(S:ℝ)=(H:ℝ) := by exact_mod_cast d0
  exact (div_eq_div_iff (by exact_mod_cast hH.ne') (by exact_mod_cast hS.ne')).mpr (by simpa using dr)

theorem exact_nested_pair (hS : 0<S) (d : S∣H) (hH : 0<H) (g : Bool→Bool→ℝ) :
    ex (uniform (Fin H)) (fun z=>g (marker 1 z) (marker (H/S) z))=
      (1-1/(S:ℝ))*g false false+(1/(S:ℝ)-1/(H:ℝ))*g false true+
        (1/(H:ℝ))*g true true := by
  let : Nonempty (Fin H) := ⟨⟨0,hH⟩⟩
  have hT : 1≤H := hH
  have hl : 1≤H/S := (Nat.le_div_iff_mul_le hS).mpr (by simpa using Nat.le_of_dvd hH d)
  have hb : H/S≤H := Nat.div_le_self _ _
  have E (z : Fin H) : g (marker 1 z) (marker (H/S) z)=
      g false false+(g false true-g false false)*(if z.val<H/S then 1 else 0)+
        (g true true-g false true)*(if z.val<1 then 1 else 0) := by
    by_cases a:z.val<1
    · have b:z.val<H/S := a.trans_le hl
      simp [marker,a,b]
    · by_cases b:z.val<H/S <;> simp [marker,a,b]
  simp only [E,ex_add,ex_mul,ex_const uniform_law,cutoff_mass _ hb,cutoff_mass _ hT,Nat.cast_one,
    bottom_cutoff hS d hH]
  ring

theorem indicator_pattern (k : ℕ) (A : Finset I) (v : I→Bool) (z : I→Fin H) :
    patIndicator k A v z=∏ i∈A,atom (v i) (marker k (z i)) := by
  by_cases h:pattern k A v z
  · rw [patIndicator,ite_eq_left h]
    symm
    apply prod_eq_one
    intro i hi
    simp [atom,h i hi]
  · unfold pattern at h
    push Not at h
    obtain ⟨i,hi,he⟩:=h
    rw [patIndicator,ite_eq_right (fun q=>he (q i hi))]
    exact (prod_eq_zero hi (by simp [atom,he])).symm

theorem pattern_moment (hH : 0<H) {k : ℕ} (hk : k≤H) (A : Finset I) (v : I→Bool) :
    ex (actualBins I H) (patIndicator k A v)=∏ i∈A,bitLaw ((k:ℝ)/H) (v i) := by
  let g (i : I) (z : Fin H) := if i∈A then atom (v i) (marker k z) else 1
  have hf (z : I→Fin H) : patIndicator k A v z=∏ i,g i (z i) := by
    rw [indicator_pattern]
    simp [g,prod_ite,←prod_filter]
  unfold actualBins
  rw [show patIndicator k A v=(fun z=>∏ i,g i (z i)) from funext hf,independent_factor]
  have ef (i : I) :
      ex (uniform (Fin H)) (g i)=if i∈A then bitLaw ((k:ℝ)/H) (v i) else 1 := by
    let : Nonempty (Fin H) := ⟨⟨0,hH⟩⟩
    by_cases m:i∈A
    · rw [ite_eq_left m]
      have e : g i=(fun z=>atom (v i) (marker k z)) := by funext z;simp [g,m]
      rw [e,marker_bernoulli hH hk (atom (v i))]
      cases h:v i <;> simp [atom,bitLaw,h]
    · have e : g i=(fun _=>1) := by funext z;simp [g,m]
      simp [e,m,ex_const uniform_law]
  simp [ef,prod_ite,←prod_filter]

theorem disjoint_pattern_product (hH : 0<H) {k : ℕ} (hk : k≤H)
    {A B : Finset I} (dis : Disjoint A B) (u v : I→Bool) :
    ex (actualBins I H) (fun z=>patIndicator k A u z*patIndicator k B v z)=
      ex (actualBins I H) (patIndicator k A u)*ex (actualBins I H) (patIndicator k B v) := by
  let f (i : I) : Bool := if i∈A then u i else v i
  have e (z : I→Fin H) : patIndicator k A u z*patIndicator k B v z=patIndicator k (A∪B) f z := by
    rw [indicator_pattern,indicator_pattern,indicator_pattern,prod_union dis]
    congr 1
    · apply prod_congr rfl;intro i hi;simp [f,hi]
    · apply prod_congr rfl;intro i hi
      have hn : i∉A := fun h=>disjoint_left.mp dis h hi
      simp [f,hn]
  simp_rw [e,pattern_moment hH hk,prod_union dis]
  congr 1
  · apply prod_congr rfl;intro i hi;simp [f,hi]
  · apply prod_congr rfl;intro i hi
    have hn : i∉A := fun h=>disjoint_left.mp dis h hi
    simp [f,hn]

end C186AM
