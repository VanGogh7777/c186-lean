/- SPDX-License-Identifier: Apache-2.0 -/
module
public import C186AG.TiltOptimum
public import C186AG.Regimes

@[expose] public section
namespace C186AG.Width
open C186F Finset Polynomial
variable (p : Width)
def Wins (b x t s : ℝ) := ∀ u v, p.Face b u v → p.score u v x≤p.score t s x
def Primary (δ : ℝ) (q : Cube p.n → ℝ) := admissible p.n 5 δ q ∧ p.pure q=((2:ℕ):ℝ)/((2:ℕ):ℝ)^p.n+p.c*δ
noncomputable def PGF (q : Cube p.n → ℝ) (x : ℝ) := ∑ w, q w*x^w.card
def WordWins (δ x : ℝ) (q : Cube p.n → ℝ) := ∀ q', p.Primary δ q' → p.PGF q' x≤p.PGF q x
theorem word_max_equiv {δ t s x : ℝ} {q : Cube p.n → ℝ} (hd : 0<δ)
    (hq : ∀ i ≤ p.n, push q i=p.row δ t s i) : p.WordWins δ x q ↔ p.Wins (p.stock/δ) x t s := by
  constructor
  · intro H a b hf
    obtain ⟨q',ha,hp,_,hr⟩ := p.realize_face hd hf
    have e := H q' ⟨ha,hp⟩
    unfold PGF at e; rw [p.pgf_word hr,p.pgf_word hq] at e
    exact (mul_le_mul_iff_right₀ hd).mp (le_of_add_le_add_left e)
  · intro H q' hh; obtain ⟨a,b,hf,hr⟩ := (p.global_face hd hh.1).mp hh.2
    unfold PGF; rw [p.pgf_word hr,p.pgf_word hq]
    have e := mul_le_mul_of_nonneg_left (H a b hf) hd.le; unfold score at e; linarith only [e]
theorem row_identifies {δ t s t' s' : ℝ} (hd : 0<δ)
    (h : ∀ i ≤ p.n, p.row δ t s i=p.row δ t' s' i) : t=t' ∧ s=s' := by
  have eq (a : Fin 9) : p.coords t s a=p.coords t' s' a := by
    have e := h _ (p.site_bound a); unfold row at e; rw [p.spread_site,p.spread_site] at e
    exact mul_left_cancel₀ hd.ne' (add_left_cancel e)
  have e0 := eq 0; have e2 := eq 2; have e6 := eq 6
  simp [coords] at e0 e2 e6; constructor <;> linarith
theorem maxima {b x t s : ℝ} (hb : p.rho<b) (H : p.Face b t s) (hx : 0<x) (h1 : x<1) :
    (p.Hpol.eval x<0 → (p.Wins b x t s ↔ t=0 ∧ s=0)) ∧
    (0<p.Hpol.eval x → (p.Wins b x t s ↔ t=p.T b ∧ s=p.T b/p.B)) ∧
    (p.Hpol.eval x=0 → (p.Wins b x t s ↔ t≤p.T b ∧ s=t/p.B)) := by
  have ht := p.apex_pos hb
  have z : p.Face b 0 0 := by simpa using (p.along_iff (b:=b) (t:=0)).mpr ⟨le_rfl,ht.le⟩
  have v := (p.along_iff (b:=b) (t:=p.T b)).mpr ⟨ht.le,le_rfl⟩
  have pick := p.tilt_selection H hx h1
  refine ⟨?_,?_,?_⟩
  · intro e; obtain ⟨U,I⟩ := pick.1 e
    exact ⟨fun h => I.mp (le_antisymm U (h 0 0 z)),fun h a b hh => ((p.tilt_selection hh hx h1).1 e).1.trans_eq (I.mpr h).symm⟩
  · intro e; obtain ⟨U,I⟩ := pick.2.1 e
    exact ⟨fun h => I.mp (le_antisymm U (h _ _ v)),fun h a b hh => ((p.tilt_selection hh hx h1).2.1 e).1.trans_eq (I.mpr h).symm⟩
  · intro e; obtain ⟨U,I⟩ := pick.2.2 e
    exact ⟨fun h => I.mp (le_antisymm U (h 0 0 z)),fun h a b hh => ((p.tilt_selection hh hx h1).2.2 e).1.trans_eq (I.mpr h).symm⟩
/-- A single simple crossing for the whole positive sub-cap family of unrestricted word-law
optimizations. Count profiles, not arbitrary word-law realizations, are unique off the tie. -/
theorem all_pell_switch : ∃ z : ℝ, 0<z ∧ z<1 ∧ p.Hpol.eval z=0 ∧ rootMultiplicity z p.Hpol=1 ∧
    ∀ (δ x : ℝ) (q : Cube p.n → ℝ), 0<δ → δ<p.cap → 0<x → x<1 → p.Primary δ q →
    ∃ t s, p.Face (p.stock/δ) t s ∧ (∀ i ≤ p.n, push q i=p.row δ t s i) ∧
      (x<z → (p.WordWins δ x q ↔ t=p.T (p.stock/δ) ∧ s=p.T (p.stock/δ)/p.B)) ∧
      (z<x → (p.WordWins δ x q ↔ t=0 ∧ s=0)) ∧
      (x=z → (p.WordWins δ x q ↔ t≤p.T (p.stock/δ) ∧ s=t/p.B)) := by
  obtain ⟨z,hz,h1,er,em,lo,hi⟩ := p.unique_tilt
  refine ⟨z,hz,h1,er,em,?_⟩; intro δ x q hd hc hx h1x hq
  obtain ⟨t,s,hf,hrow⟩ := (p.global_face hd hq.1).mp hq.2
  have hb : p.rho<p.stock/δ := (lt_div_iff₀ hd).mpr (by linarith only [(lt_div_iff₀ p.weights.2.1).mp hc])
  obtain ⟨ms,mv,mt⟩ := p.maxima hb hf hx h1x
  have eqv := p.word_max_equiv (x:=x) hd hrow
  exact ⟨t,s,hf,hrow,fun e => eqv.trans (mv (lo _ hx e)),fun e => eqv.trans (ms (hi _ e h1x)),
         fun e => eqv.trans (mt (e ▸ er))⟩
end C186AG.Width
