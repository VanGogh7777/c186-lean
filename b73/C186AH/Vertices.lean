/- SPDX-License-Identifier: Apache-2.0 -/
module
public import C186AH.Competition

@[expose] public section
noncomputable section
namespace C186AH
open C186F
variable {W : C186AG.Width}
theorem vertices {δ : ℝ} (hd : 0<δ) (hc : δ<W.cap) :
    0<W.T (W.stock/δ) ∧ ∃ S V : Cube W.n → ℝ, W.Primary δ S ∧ W.Primary δ V ∧
    (∀ i≤W.n,push S i=W.row δ 0 0 i) ∧
    (∀ i≤W.n,push V i=W.row δ (W.T (W.stock/δ)) (W.T (W.stock/δ)/W.B) i) := by
  have hb : W.rho<W.stock/δ := (lt_div_iff₀ hd).mpr (by linarith only [(lt_div_iff₀ W.weights.2.1).mp hc])
  have ht := W.apex_pos hb
  have Z : W.Face (W.stock/δ) 0 0 := by simpa using (W.along_iff (b:=W.stock/δ) (t:=0)).mpr ⟨le_rfl,ht.le⟩
  have V := (W.along_iff (b:=W.stock/δ) (t:=W.T (W.stock/δ))).mpr ⟨ht.le,le_rfl⟩
  obtain ⟨S,sa,sp,_,sr⟩ := W.realize_face hd Z; obtain ⟨v,va,vp,_,vr⟩ := W.realize_face hd V
  exact ⟨ht,S,v,⟨sa,sp⟩,⟨va,vp⟩,sr,vr⟩

theorem branch_test {δ r a b t : ℝ} {S V : Cube W.n → ℝ}
    (hd : 0<δ) (ht : 0<t) (hS : W.Primary δ S) (hV : W.Primary δ V)
    (hs : ∀ i≤W.n, push S i=W.row δ 0 0 i) (hv : ∀ i≤W.n, push V i=W.row δ t (t/W.B) i)
    (ha : 0<a) (hb : a<b) (h0 : 0≤r) (h1 : r≤1) :
    let z := root S r a b; let x := tiltX r a b z
    (root V r a b<z ↔ 0<W.Hpol.eval x) ∧ (z<root V r a b ↔ W.Hpol.eval x<0) ∧
    (z=root V r a b ↔ W.Hpol.eval x=0) := by
  let z := root S r a b; let x := tiltX r a b z
  have hr := root_is hd hS ha hb h0 h1
  have test := root_test hd hV ha hb h0 h1 hr.1
  have eq := cycle_gap (a:=a) (b:=b) (z:=z) hs hv h0 h1
  have es : psi S r a b z=1 := hr.2.1
  rw [es] at eq
  have hp := mul_pos (mul_pos (amp_pos W.n a b z h0 h1) hd) ht
  have l : root V r a b<z ↔ 0<W.Hpol.eval x := by
    rw [←test.2,←sub_pos,eq]; exact mul_pos_iff_of_pos_left hp
  have h : z<root V r a b ↔ W.Hpol.eval x<0 := by
    rw [←test.1,←sub_neg,eq]; exact ⟨fun k => neg_of_mul_neg_right k hp.le, fun k => mul_neg_of_pos_of_neg hp k⟩
  refine ⟨l,h,?_⟩
  constructor
  · intro e; apply le_antisymm (le_of_not_gt (fun v => (l.mpr v).ne e.symm)) (le_of_not_gt (fun v => (h.mpr v).ne e))
  · intro e; apply le_antisymm (le_of_not_gt (fun v => (l.mp v).ne e.symm)) (le_of_not_gt (fun v => (h.mp v).ne e))

theorem vertex_floor {δ r a b : ℝ} {S V Q : Cube W.n → ℝ}
    (hd : 0<δ) (hS : W.Primary δ S) (hV : W.Primary δ V) (hQ : W.Primary δ Q)
    (hs : ∀ i≤W.n, push S i=W.row δ 0 0 i)
    (hv : ∀ i≤W.n, push V i=W.row δ (W.T (W.stock/δ)) (W.T (W.stock/δ)/W.B) i)
    (ha : 0<a) (hb : a<b) (h0 : 0<r) (h1 : r≤1) :
    min (root S r a b) (root V r a b)≤root Q r a b := by
  let z := root Q r a b; let x := tiltX r a b z
  have qz := root_is hd hQ ha hb h0.le h1
  have xr := tilt_range h0 h1 ha hb qz.1
  obtain ⟨t,s,hf,hr⟩ := (W.global_face hd hQ.1).mp hQ.2
  have pick := W.tilt_selection hf xr.1 xr.2
  have who : W.score t s x≤W.score 0 0 x ∨
      W.score t s x≤W.score (W.T (W.stock/δ)) (W.T (W.stock/δ)/W.B) x := by
    rcases lt_trichotomy (W.Hpol.eval x) 0 with e|e|e
    · exact Or.inl (pick.1 e).1
    · exact Or.inl (pick.2.2 e).1
    · exact Or.inr (pick.2.1 e).1
  have leZ (v : Cube W.n → ℝ) (h : W.Primary δ v) (c d : ℝ) (row : ∀ i≤W.n,push v i=W.row δ c d i)
      (pref : W.score t s x≤W.score c d x) : root v r a b≤z := by
    have E : W.PGF Q x≤W.PGF v x := by
      unfold C186AG.Width.PGF; rw [W.pgf_word hr,W.pgf_word row]
      exact add_le_add_right (mul_le_mul_of_nonneg_left pref hd.le) _
    have E' := mul_le_mul_of_nonneg_left E (amp_pos W.n a b z h0.le h1).le
    change amp W.n r a b z*W.PGF Q (tiltX r a b z)≤amp W.n r a b z*W.PGF v (tiltX r a b z) at E'
    rw [←exact_pgf Q a b z h0.le h1,←exact_pgf v a b z h0.le h1] at E'
    exact le_of_not_gt (fun hn => ((root_test hd h ha hb h0.le h1 qz.1).1.mpr hn).not_ge (qz.2.1 ▸ E'))
  rcases who with e|e
  · exact (min_le_left ..).trans (leZ S hS 0 0 hs e)
  · exact (min_le_right ..).trans (leZ V hV _ _ hv e)
end C186AH
