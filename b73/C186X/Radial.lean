/- SPDX-License-Identifier: Apache-2.0 -/
module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
public import C186X.Dual
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

@[expose] public section

namespace C186X
open Finset
noncomputable def sq (r : Fin 7) : ℝ := (r.val : ℝ)^2
noncomputable def cert12 (r : Fin 7) : ℝ := (sq r-9)*(sq r-16)
noncomputable def end12 (r : Fin 7) : ℝ := if r=6 then 1 else 0
theorem grid12 (r : Fin 7) :
    (0 ≤ cert12 r-540*end12 r ∧ cert12 r-540*end12 r ≤ 144) ∧
    (cert12 r-540*end12 r=0 ↔ r=3 ∨ r=4 ∨ r=6) ∧
    (cert12 r-540*end12 r=144 ↔ r=0 ∨ r=5) := by
  fin_cases r <;> norm_num [cert12,sq,end12,Fin.ext_iff]
variable {ι : Type*} [Fintype ι]
theorem cert12_matched (r : ι → Fin 7) (p n : ι → ℝ)
    (h₀ : mass p oneF=mass n oneF) (h₂ : mass p (fun i => sq (r i))=mass n (fun i => sq (r i)))
    (h₄ : mass p (fun i => (sq (r i))^2)=mass n (fun i => (sq (r i))^2)) :
    mass p (fun i => cert12 (r i))=mass n (fun i => cert12 (r i)) := by
  have h (v : ι → ℝ) : mass v (fun i => cert12 (r i)) =
      mass v (fun i => (sq (r i))^2)-25*mass v (fun i => sq (r i))+144*mass v oneF := by
    unfold mass oneF cert12
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _; ring
  rw [h,h,h₀,h₂,h₄]
theorem cap12 (r : ι → Fin 7) {p n : ι → ℝ} {δ : ℝ}
    (hp : ∀ i,0≤p i) (hn : ∀ i,0≤n i) (hb : mass n oneF ≤ δ)
    (hc : mass p (fun i => cert12 (r i))=mass n (fun i => cert12 (r i))) :
    mass p (fun i => end12 (r i))-mass n (fun i => end12 (r i)) ≤ (4/15)*δ := by
  have h := endpoint_dual hp hn (by norm_num : (0:ℝ)≤144) hb hc (fun i => (grid12 (r i)).1)
  linarith
theorem contacts12 (r : ι → Fin 7) {p n : ι → ℝ} {δ : ℝ}
    (hp : ∀ i,0≤p i) (hn : ∀ i,0≤n i) (hb : mass n oneF ≤ δ)
    (hc : mass p (fun i => cert12 (r i))=mass n (fun i => cert12 (r i)))
    (he : mass p (fun i => end12 (r i))-mass n (fun i => end12 (r i))=(4/15)*δ) :
    mass n oneF=δ ∧ (∀ i, 0<p i → r i=3 ∨ r i=4 ∨ r i=6) ∧
      (∀ i, 0<n i → r i=0 ∨ r i=5) := by
  obtain ⟨a,b,c⟩ := endpoint_contacts hp hn (by norm_num : (0:ℝ)<144) hb hc (fun i => (grid12 (r i)).1) (by linarith)
  exact ⟨a,fun i hi => (grid12 (r i)).2.1.mp (b i hi),fun i hi => (grid12 (r i)).2.2.mp (c i hi)⟩
end C186X
