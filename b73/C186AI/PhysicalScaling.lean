/- SPDX-License-Identifier: Apache-2.0 -/
module
public import C186AI.GapLimit
public import C186AI.Threshold
public import C186AH.FixedSwitch

@[expose] public section
noncomputable section
namespace C186AI
open C186AG C186AH C186F Filter Set
open scoped Topology
def transverse {p : Width} (a b r : ℝ) (S V : Cube p.n→ℝ) :=
  r∈Ioo (0:ℝ) 1 ∧ root S r a b=root V r a b ∧
  deriv (fun s=>root S s a b) r ≠ deriv (fun s=>root V s a b) r ∧
  (∀s,0<s→s<r → root S s a b<root V s a b) ∧ (∀s,r<s→s≤1 → root V s a b<root S s a b)
/-- One fixed physical contrast. No critical point-process hypothesis and no lower bound on the clipped apex. -/
theorem fixed_contrast_scaling {a b : ℝ} (ha : 0<a) (hb : a<b)
    (w : ℕ→Width) (g : Tendsto (fun i=>(w i).j) atTop atTop) (δ : ℕ→ℝ)
    (hd : ∀ i,0<δ i) (hc : ∀ i,δ i<(w i).cap) :
    ∃ (β : ℝ) (S V : (i:ℕ)→Cube (w i).n→ℝ) (r : ℕ→ℝ) (C : ℝ),
      C186X.Crossing (M a b) β ∧ 0≤C ∧ (∀ i,(w i).Primary (δ i) (S i) ∧ (w i).Primary (δ i) (V i)) ∧
      (∀ i, (∀ k≤(w i).n, push (S i) k=(w i).row (δ i) 0 0 k) ∧
          (let T := (w i).T ((w i).stock/δ i); ∀ k≤(w i).n, push (V i) k=(w i).row (δ i) T (T/(w i).B) k)) ∧
      (∀ᶠ i in atTop, transverse (p:=w i) a b (r i) (S i) (V i) ∧
        |r i-tau/(2*nu a b β*(w i).J)|≤C/(w i).J^2 ∧
        ∀ (s : ℝ) (ss : s∈Ioc 0 1) (Q) (H : (w i).Primary (δ i) Q),
            Observed H s a b (root Q s a b) ss.1.le ss.2 ∧
            Tendsto (fun T : ℝ => -Real.log (expectedIDS Q s a b (Real.exp (-T)))/T) atTop (𝓝 (root Q s a b)) ∧
            min (root (S i) s a b) (root (V i) s a b)≤root Q s a b) ∧
      ∀ ℓ : ℝ, 0≤ℓ →
        Tendsto (fun i=> ((w i).J*(((w i).n:ℝ)+1/2)*deriv (M a b) β/(δ i*(w i).T ((w i).stock/δ i)))*
           (root (S i) (ℓ/(w i).J) a b-root (V i) (ℓ/(w i).J) a b)) atTop (𝓝 (L (2*(ℓ*nu a b β)))) := by
  classical
  obtain ⟨β,cross,abv,rise⟩ := iid_root ha hb
  let d : Material := ⟨a,b,β,ha,hb,cross,abv,rise⟩
  choose S V HS HV SR VR using fun i=>(vertices (W:=w i) (hd i) (hc i)).2
  choose x xp x1 xr _ _ _ using fun i=>(w i).unique_tilt
  let Works := fun i r => transverse (p:=w i) a b r (S i) (V i) ∧ r=xof (x i)/nu a b (root (S i) r a b)
  have has : ∀ᶠ i in atTop, ∃ r, Works i r := by
    filter_upwards [fixed_regular ha hb w g δ x S hd HS xp x1 xr] with i h
    obtain ⟨r,hr,eq,diff,l,u,ev⟩ := switch_rule (hd i) (vertices (W:=w i) (hd i) (hc i)).1 (HS i) (HV i) (SR i) (VR i)
       ha hb (xp i) (x1 i) (xr i) (fun s ss=>(h.1 s (Ioo_subset_Icc_self ss)).ne') h.2
    exact ⟨r,⟨hr,eq,diff,l,u⟩,ev⟩
  let r := fun i=> if e : ∃s,Works i s then e.choose else 0
  have ok : ∀ᶠ i in atTop, Works i (r i) := has.mono fun i e=>by simpa only [r,dite_eq_left e] using e.choose_spec
  have bounded (i : ℕ) : r i∈Icc (0:ℝ) 1 := by
    dsimp only [r]; split
    next e => exact Ioo_subset_Icc_self e.choose_spec.1.1
    next => exact ⟨le_rfl,zero_le_one⟩
  let P : Phase w := ⟨δ,r,S,hd,HS,bounded⟩
  obtain ⟨C,c,R⟩ := physical_threshold_rate d P g x xp x1 xr (ok.mono fun i h=>h.2)
  refine ⟨β,S,V,r,C,cross,c,fun i=>⟨HS i,HV i⟩,fun i=>⟨SR i,VR i⟩,?_,?_⟩
  · filter_upwards [R,ok] with i h o
    exact ⟨o.1,h,fun s ss Q hQ=>⟨realizes (hd i) hQ ha hb ss.1.le ss.2,expected_exponent_all (hd i) hQ ha hb ss.1.le ss.2,vertex_floor (hd i) (HS i) (HV i) hQ (SR i) (VR i) ha hb ss.1 ss.2⟩⟩
  · intro ℓ hℓ
    let r' := fun i=>min 1 (ℓ/(w i).J)
    have bnd (i : ℕ) : r' i∈Icc (0:ℝ) 1 := ⟨le_min zero_le_one (div_nonneg hℓ (w i).jpos.le),min_le_left ..⟩
    let P' : Phase w := ⟨δ,r',S,hd,HS,bnd⟩
    have j : Tendsto (fun i=>(w i).J) atTop atTop := tendsto_natCast_atTop_atTop.comp g
    have ev : ∀ᶠ i in atTop,r' i=ℓ/(w i).J := (j.eventually_ge_atTop ℓ).mono fun i h=>min_eq_right ((div_le_one (w i).jpos).mpr h)
    have h := signed_gap_limit g d P' ℓ ev V HV hc SR VR
    apply h.congr'; filter_upwards [ev] with i he
    change _*(root (S i) (r' i) a b-root (V i) (r' i) a b)=_; rw [he]
end C186AI
