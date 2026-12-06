/- SPDX-License-Identifier: Apache-2.0 -/
module
public import C186B.Material

@[expose] public section


/-! Quantitative finite iid marks at the physical Cramér root. Our U is MINUS
the log hopping: it has positive tilted mean and negative ordinary mean. -/
noncomputable section
namespace C186L
open Finset C186B C186F
variable {A : Type*} [Fintype A]
def mean (P u : A→ℝ) := ∑x,P x*u x
def variance (P u : A→ℝ) := mean P (fun x => (u x - mean P u)^2)
def tilt (P u : A→ℝ) (z : ℝ) (x : A) := P x*Real.exp (u x*z)
def total (u : A→ℝ) (xs : List A) := (xs.map u).sum

theorem root_drifts {Q : Cube 12→ℝ} {δ a b r : ℝ}
    (hd : 0<δ) (hQ : primaryLaw δ Q) (ha : 0<a) (hab : a<b) (h0 : 0≤r) (h1 : r≤1) :
    let P := cycleP Q r
    let u := cycleU a b
    let z := cycleRoot Q r a b
    law (tilt P u z) ∧ 0<mean (tilt P u z) u ∧ mean P u<0 := by
  let P := cycleP Q r
  let u := cycleU a b
  let z := cycleRoot Q r a b
  have lawP := cycle_law hQ.1.1 h0 h1
  have H := cycleRoot_is hd hQ ha hab h0 h1
  have pp : 0<P (∅,0) := mul_pos (refreshed_empty hQ.1.1 (primary_empty hd hQ) h0 h1) (by norm_num [padP])
  have up : 0<u (∅,0) := by norm_num [u,cycleU,wordU,padU]; linarith
  have cv := mgf_convex lawP.1 pp up
  have slope := cv.slope_lt_of_hasDerivAt (Set.mem_univ 0) (Set.mem_univ z) H.1 (mgf_hasDeriv P u z)
  have f0 : mgf P u 0=1 := by simpa [mgf] using lawP.2
  have fz : mgf P u z=1 := H.2.1
  rw [slope_def_field,f0,fz] at slope
  simp only [sub_self,zero_div] at slope
  change law (tilt P u z) ∧ 0<mean (tilt P u z) u ∧ mean P u<0
  refine ⟨⟨fun x => mul_nonneg (lawP.1 x) (Real.exp_pos _).le,fz⟩,?_,?_⟩
  · convert slope using 1
    unfold mean tilt mgf
    apply sum_congr rfl; intro k _; ring
  · change (∑c,cycleP Q r c*cycleU a b c)<0
    rw [cycle_mean hQ.1.1 hQ.1.2.1 h0 h1]; linarith

theorem iid_tilt (P u : A→ℝ) (z : ℝ) (n : ℕ) (F : List A→ℝ) :
    iid (tilt P u z) n F = iid P n (fun xs => Real.exp (total u xs*z)*F xs) := by
  induction n generalizing F with
  | zero => simp [iid,total]
  | succ n ih =>
    simp only [iid,ih,tilt]
    apply sum_congr rfl; intro x _
    simp only [total,List.map_cons,List.sum_cons,add_mul,Real.exp_add,mul_assoc]
    rw [iid_smul]

omit [Fintype A] in
theorem total_center (u : A→ℝ) (m : ℝ) (xs : List A) :
    total (fun x => u x-m) xs=total u xs-xs.length*m := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    change (u x-m)+total (fun x => u x-m) xs=(u x+total u xs)-((xs.length+1:ℕ):ℝ)*m
    rw [ih,Nat.cast_add,Nat.cast_one]; ring

theorem iid_center_square (P d : A→ℝ) (hP : law P) (hd : mean P d=0) (n : ℕ) (w : ℝ) :
    iid P n (fun xs => (w+total d xs)^2)=w^2+n*mean P (fun x => d x^2) := by
  induction n generalizing w with
  | zero => simp [iid,total]
  | succ n ih =>
    change (∑x,P x * iid P n (fun xs => (w+(d x+total d xs))^2))=_
    simp_rw [←add_assoc,ih]
    have termwise (x : A) : P x*((w+d x)^2+n*mean P (fun x => d x^2))=
        P x*(w^2+n*mean P (fun x => d x^2))+(P x*d x)*(2*w)+P x*(d x)^2 := by ring
    simp only [termwise,sum_add_distrib,←sum_mul,hP.2,one_mul,Nat.cast_succ]
    change _+(mean P d)*(2*w)+_=_
    rw [hd]; unfold mean; ring

theorem iid_variance (P u : A→ℝ) (hP : law P) (n : ℕ) :
    iid P n (fun xs => (total u xs-xs.length*mean P u)^2)=n*variance P u := by
  have hc : mean P (fun x => u x-mean P u)=0 := by
    unfold mean; simp only [mul_sub,sum_sub_distrib,←sum_mul,hP.2,one_mul,sub_self]
  simpa only [total_center,zero_add,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    zero_pow,variance] using iid_center_square P _ hP hc n 0

def mass (P : A→ℝ) (n : ℕ) (f : List A→Prop) [DecidablePred f] :=
  iid P n (fun xs => if f xs then (1:ℝ) else 0)

theorem slab_chebyshev (P u : A→ℝ) (hP : law P) (n : ℕ) {d : ℝ} (hd : 0<d) :
    1-n*variance P u/d^2 ≤ mass P n (fun xs => |total u xs-n*mean P u|≤d) := by
  classical
  let S := fun xs : List A => |total u xs-n*mean P u|≤d
  have bd := iid_mono P hP.1 n (fun xs => (if S xs then 0 else d^2)) (fun xs => (total u xs-xs.length*mean P u)^2) (by
    intro xs hx
    by_cases hh : S xs
    · simp [hh,sq_nonneg]
    · have v : d < |total u xs-n*mean P u| := lt_of_not_ge hh
      simpa [hh,hx,sq_abs] using (sq_le_sq' (by linarith [abs_nonneg (total u xs-n*mean P u)]) v.le))
  have eq : (fun xs => if S xs then (0:ℝ) else d^2)=
      (fun xs => d^2+(-d^2)*(if S xs then 1 else 0)) := by funext xs; split_ifs <;> ring
  rw [eq,iid_add,iid_const P hP.2,iid_smul,iid_variance P u hP] at bd
  change 1-_≤ iid P n (fun xs => if S xs then 1 else 0)
  apply sub_le_comm.mp
  apply (le_div_iff₀ (sq_pos_of_pos hd)).mpr
  linarith only [bd]

theorem untilt_slab (P u : A→ℝ) {z : ℝ} (hz : 0≤z) (hP : law P)
    (hT : law (tilt P u z)) (n : ℕ) {d : ℝ} (hd : 0<d) :
    let T := tilt P u z
    let m := (n:ℝ)*mean T u
    Real.exp (-(m+d)*z)*(1-n*variance T u/d^2) ≤ mass P n (fun xs => |total u xs-m|≤d) := by
  let T := tilt P u z
  let m := (n:ℝ)*mean T u
  let S := fun xs => |total u xs-m|≤d
  let v := Real.exp (-(m+d)*z)
  change v*(1-n*variance T u/d^2)≤mass P n S
  apply (mul_le_mul_of_nonneg_left (slab_chebyshev T u hT n hd) (Real.exp_pos _).le).trans
  change v*iid T n _≤_
  rw [iid_tilt,←iid_smul]
  apply iid_mono P hP.1
  intro xs _
  change v*(Real.exp (total u xs*z)*(if S xs then 1 else 0)) ≤ if S xs then 1 else 0
  by_cases h : S xs
  · simp only [ite_eq_left h,mul_one]
    change Real.exp _ * Real.exp _ ≤ 1
    rw [←Real.exp_add,Real.exp_le_one_iff]
    have sup := (abs_le.mp h).2
    nlinarith only [mul_le_mul_of_nonneg_right sup hz]
  · simp [h]
end C186L
