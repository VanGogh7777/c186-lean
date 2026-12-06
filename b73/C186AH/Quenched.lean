/- SPDX-License-Identifier: Apache-2.0 -/
module
public import C186AH.IDS
public import C186AH.Edit
public import C186Q.Concentration

@[expose] public section

noncomputable section
namespace C186AH
open C186B C186F C186L C186T C186Q Filter MeasureTheory
open scoped Topology
variable {W : C186AG.Width}
scoped instance markSpace {n : ℕ} : MeasurableSpace (Mark n) := ⊤
scoped instance markSingleton {n : ℕ} : MeasurableSingletonClass (Mark n) := ⟨fun _=>trivial⟩

def baseK (a b t : ℝ) (n : ℕ) (cs : List (Mark W.n)) := K n t (cs.flatMap (sites (W:=W) a b))

def sampleDensity (a b : ℝ) (init : List ℝ) (ω : ℕ→(Mark W.n)) (n : ℕ) (t : ℝ) :=
  K n t (init++(List.ofFn (word (n:=n) ω)).flatMap (sites (W:=W) a b))/(n:ℝ)

/-- Infinite half-line hopping sequence from a starting suffix followed by
one fixed stream of iid renewal marks. Cell j only needs j+1 fresh marks. -/
def streamHop (a b : ℝ) (init : List ℝ) (ω : ℕ→(Mark W.n)) (j : ℕ) :=
  hop (init++(List.ofFn (word (n:=j+1) ω)).flatMap (sites (W:=W) a b)) j

/-- The finite experiments giving sampleDensity are precisely the nested
open boxes cut out of one half-line sequence, not independent resamplings. -/
theorem nested_boxes (a b : ℝ) (init : List ℝ) (ω : ℕ→(Mark W.n)) (n : ℕ) :
    boxD (hop (init++(List.ofFn (word (n:=n) ω)).flatMap (sites (W:=W) a b))) n =
    boxD (streamHop a b init ω) n := by
  apply box_congr; intro j hj
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show j+1≤n by omega)
  let cs := List.ofFn (word (n:=j+1) ω)
  let tail := List.ofFn (fun i:Fin k=>ω ((j+1)+i.val))
  have split : List.ofFn (word (n:=n) ω)=cs++tail := by
    subst n; rw [List.ofFn_add]; rfl
  have len := enough_cells (sites (W:=W) a b) (fun c=>by have := (sites_bounds (W:=W) a b c).1; omega) cs
  have lc : cs.length=j+1 := List.length_ofFn
  have jj : j<(init++cs.flatMap (sites (W:=W) a b)).length := by simp only [List.length_append]; omega
  rw [split,List.flatMap_append,←List.append_assoc]
  simp only [hop,List.getElem?_append_left jj]
  rfl

private theorem offset_change (a b : ℝ) {t : ℝ} (ht : 0≤t) (n : ℕ) (init : List ℝ)
    (hi : init.length≤(W.n+1)) (cs : List (Mark W.n)) :
    |K n t (init++cs.flatMap (sites (W:=W) a b))-baseK a b t n cs|≤(2*((W.n:ℝ)+1)+5) := by
  simpa only [Nat.cast_add,Nat.cast_one,List.nil_append,baseK] using
    block_edit (D:=W.n+1) n ht [] init [] (cs.flatMap (sites (W:=W) a b)) hi (by simp)

/-- Annealed stationary start and a fresh renewal start have means within one
uniform constant, including when the deterministic cutoff hits a level. -/
theorem mean_offset {Q : Cube W.n→ℝ} (hQ : law Q) {r : ℝ} (h0 : 0≤r) (h1 : r≤1)
    (a b : ℝ) {t : ℝ} (ht : 0≤t) (n : ℕ) :
    |expCount Q r a b n t-iid (weight Q r) n (baseK a b t n)|≤(2*((W.n:ℝ)+1)+5) := by
  let P := weight Q r
  let M := iid P n (baseK a b t n)
  let A := fun c (i:Fin (sites (W:=W) a b c).length) =>
    iid P n (fun cs=>K n t (path (W:=W) a b c i cs))
  have hp := weight_law hQ h0 h1
  have eq (c : (Mark W.n)) (i : Fin (sites (W:=W) a b c).length) (cs:List (Mark W.n)) :
      |K n t (path (W:=W) a b c i cs)-baseK a b t n cs|≤(2*((W.n:ℝ)+1)+5) := by
    apply offset_change a b ht n; have := (sites_bounds (W:=W) a b c).2
    simp only [List.length_drop]; omega
  have up (c : (Mark W.n)) (i : Fin (sites (W:=W) a b c).length) : A c i≤M+(2*((W.n:ℝ)+1)+5) := by
    have H:=iid_mono P hp.1 n (fun cs=>K n t (path (W:=W) a b c i cs))
      (fun cs=>baseK a b t n cs+(2*((W.n:ℝ)+1)+5)) (fun cs _=>by linarith only [(abs_le.mp (eq c i cs)).2])
    rwa [iid_add,iid_const P hp.2] at H
  have lo (c : (Mark W.n)) (i : Fin (sites (W:=W) a b c).length) : M-(2*((W.n:ℝ)+1)+5) ≤ A c i := by
    have H:=iid_mono P hp.1 n (baseK a b t n)
      (fun cs=>K n t (path (W:=W) a b c i cs)+(2*((W.n:ℝ)+1)+5)) (fun cs _=>by linarith only [(abs_le.mp (eq c i cs)).1])
    rw [iid_add,iid_const P hp.2] at H; dsimp [M,A]; linarith only [H]
  have U:=offset_mono hp.1 a b A (fun _ _=>M+(2*((W.n:ℝ)+1)+5)) up
  have L:=offset_mono hp.1 a b (fun _ _=>M-(2*((W.n:ℝ)+1)+5)) A lo
  rw [offset_const (W:=W) hQ h0 h1] at U L
  change |offsetAvg P a b A-M|≤(2*((W.n:ℝ)+1)+5)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

private theorem negligible (f : ℕ→ℝ) (C : ℝ) (h : ∀n,|f n|≤C) :
    Tendsto (fun n:ℕ => f n/(n:ℝ)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_abs_tendsto_zero]
  apply squeeze_zero (fun _=>abs_nonneg _) _ (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop :
    Tendsto (fun n:ℕ=>C/(n:ℝ)) atTop (𝓝 0))
  intro n; rw [abs_div,show |(n:ℝ)|=n from abs_of_nonneg (Nat.cast_nonneg n)]
  exact div_le_div_of_nonneg_right (h n) (Nat.cast_nonneg n)

/-- Almost surely the actual inclusive open-box counting function tends to
the deterministic Fekete IDOS, simultaneously over every initial suffix of
length at most (W.n+1). No ergodicity, spectrum, concentration, or limit premise. -/
theorem quenched_fixed {Q : Cube W.n→ℝ} (hQ : law Q) {r : ℝ} (h0 : 0≤r) (h1 : r≤1)
    (a b : ℝ) {t : ℝ} (ht : 0≤t) :
    ∀ᵐ ω ∂seqLaw (weight_law hQ h0 h1), ∀ init : List ℝ, init.length≤(W.n+1) →
      Tendsto (fun n=>sampleDensity a b init ω n t) atTop (𝓝 (expectedIDS Q r a b t)) := by
  let P := weight Q r
  let F := fun n : ℕ => fun cs : List (Mark W.n) => (1/(2*((W.n:ℝ)+1)+5):ℝ)*baseK a b t n cs
  have osc (n : ℕ) : Osc (F n) := by
    intro pre tail c d
    have H:=one_mark_edit n ht a b [] pre tail c d
    simp only [List.nil_append] at H
    change |1/(2*((W.n:ℝ)+1)+5)*_-1/(2*((W.n:ℝ)+1)+5)*_|≤1
    rw [←mul_sub,abs_mul,abs_of_nonneg (by positivity : (0:ℝ)≤1/(2*((W.n:ℝ)+1)+5))]
    change |baseK a b t n _-baseK a b t n _|≤(2*((W.n:ℝ)+1)+5) at H
    rw [one_div,inv_mul_le_iff₀ (by positivity)]; simpa only [one_mul,mul_one] using H
  filter_upwards [iid_ae_centered (weight_law hQ h0 h1) F osc] with ω H
  intro init hi
  let cs := fun n:ℕ => List.ofFn (word (n:=n) ω)
  let base := fun n=>baseK a b t n (cs n)
  let M := fun n=>iid P n (baseK a b t n)
  let X := fun n=>K n t (init++(cs n).flatMap (sites (W:=W) a b))
  let E := fun n=>expCount Q r a b n t
  have h1' := negligible (fun n=>X n-base n) (2*((W.n:ℝ)+1)+5) (fun n=>offset_change a b ht n init hi (cs n))
  have h2' := negligible (fun n=>E n-M n) (2*((W.n:ℝ)+1)+5) (mean_offset hQ h0 h1 a b ht)
  have hc : Tendsto (fun n:ℕ=>(base n-M n)/(n:ℝ)) atTop (𝓝 0) := by
    have S := H.const_mul (2*((W.n:ℝ)+1)+5)
    rw [mul_zero] at S; apply S.congr; intro n
    simp only [F,iid_smul]; dsimp [base,M,P,cs]; field_simp [ne_of_gt (by positivity : 0<2*((W.n:ℝ)+1)+5)]
  have sum := ((h1'.add hc).sub h2').add (fixed_energy_limit hQ h0 h1 a b ht)
  rw [zero_add,sub_zero,zero_add] at sum
  apply sum.congr; intro n
  change (X n-base n)/n+(base n-M n)/n-(E n-M n)/n+E n/n=X n/n
  ring

end C186AH
