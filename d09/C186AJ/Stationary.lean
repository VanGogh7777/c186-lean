module
public import C186AJ.Consistency
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section

noncomputable section
open MeasureTheory Filter Finset
open scoped Topology
namespace C186AJ

abbrev Field := ℤ→Bool
def origin (y : Field) : ℕ→Bool := fun i=>y i
def move (m : ℕ) (y : Field) : Field := fun i=>y (m+i)
def Stationary (μ : Measure Field) : Prop := ∀m : ℕ, MeasurePreserving (move m) μ μ
theorem skip_origin (m : ℕ) (y : Field) : skip m (origin y)=origin (move m y) := by
  funext i; simp [skip,origin,move]

theorem draw_local (γ : ℝ) (n : ℕ) (F : List Bool→ℝ) (y y' : ℕ→Bool)
    (h : ∀i<n, y i=y' i) : draw γ y n F=draw γ y' n F := by
  induction n generalizing F y y' with
  | zero => rfl
  | succ n ih =>
    simp only [draw,h 0 (by omega)]
    apply sum_congr rfl; intro x _
    congr 1; apply ih; intro i hi; exact h (i+1) (by omega)

theorem draw_integrable (μ : Measure Field) [IsProbabilityMeasure μ] (γ : ℝ) (n : ℕ) (F : List Bool→ℝ) :
    Integrable (fun y=>draw γ (origin y) n F) μ := by
  let pick := fun (y : Field) (i : Fin n)=>y (i.val : ℤ)
  let extend := fun (w : Fin n→Bool) (i : ℕ)=>if h : i<n then w ⟨i,h⟩ else false
  let f := fun (w : Fin n→Bool)=>draw γ (extend w) n F
  have hp : Measurable pick := Measurable.of_eval fun i => measurable_pi_apply _
  have mp : MeasurePreserving pick μ (μ.map pick) := ⟨hp,rfl⟩
  have hi : Integrable f (μ.map pick) := Integrable.of_finite
  apply (mp.integrable_comp_of_integrable hi).congr
  apply ae_of_all; intro y
  change draw γ (extend (pick y)) n F=_
  apply draw_local; intro i hi; simp [extend,pick,hi,origin]

def annealed (μ : Measure Field) (γ a b : ℝ) (n : ℕ) (E : ℝ) :=
  ∫ y,frozen γ a b (origin y) n E ∂μ

theorem annealed_cut (μ : Measure Field) [IsProbabilityMeasure μ] (st : Stationary μ)
    {γ : ℝ} (h0 : 0≤γ) (h1 : γ≤1) (a b : ℝ) (m n : ℕ) {E : ℝ} (hE : 0≤E) :
    annealed μ γ a b (m+n) E≤annealed μ γ a b m E+annealed μ γ a b n E+1 := by
  let f := fun (n : ℕ) (y : Field)=>frozen γ a b (origin y) n E
  have hi (k : ℕ) : Integrable (f k) μ := draw_integrable ..
  have hs : Integrable (fun y=>f n (move m y)) μ := (st m).integrable_comp_of_integrable (hi n)
  have ee : (∫ y, f n (move m y) ∂μ)=∫ y, f n y ∂μ := by
    have hh := integral_map (st m).measurable.aemeasurable (f:=f n)
      (show AEStronglyMeasurable (f n) (μ.map (move m)) by rw [(st m).map_eq]; exact (hi n).aestronglyMeasurable)
    rw [(st m).map_eq] at hh; exact hh.symm
  have hh := integral_mono (hi (m+n)) (((hi m).add hs).add (integrable_const (1:ℝ))) (fun y=>by
    have H := frozen_cut h0 h1 a b (origin y) m n hE; rw [skip_origin] at H; exact H)
  change (∫ y,f (m+n) y ∂μ)≤(∫ y,(f m y+f n (move m y))+1 ∂μ) at hh
  have hsum : Integrable (fun y=>f m y+f n (move m y)) μ := (hi m).add hs
  rw [integral_add hsum (integrable_const (1:ℝ)),integral_add (hi m) hs,ee,integral_const] at hh
  have one : μ.real Set.univ=1 := by simp
  rw [one,one_smul] at hh; exact hh

theorem annealed_nonneg (μ : Measure Field) [IsProbabilityMeasure μ] {γ : ℝ} (h0 : 0≤γ) (h1 : γ≤1)
    (a b : ℝ) (n : ℕ) (E : ℝ) : 0≤annealed μ γ a b n E := by
  apply integral_nonneg; intro y; exact frozen_nonneg h0 h1 ..

def idos (μ : Measure Field) (γ a b E : ℝ) :=
  sInf ((fun n : ℕ=>(annealed μ γ a b n E+1)/n) '' Set.Ici 1)

theorem idos_limit (μ : Measure Field) [IsProbabilityMeasure μ] (st : Stationary μ)
    {γ : ℝ} (h0 : 0≤γ) (h1 : γ≤1) (a b : ℝ) {E : ℝ} (hE : 0≤E) :
    Tendsto (fun n : ℕ=>annealed μ γ a b n E/n) atTop (𝓝 (idos μ γ a b E)) := by
  let u := fun n : ℕ=>annealed μ γ a b n E+1
  have h : Subadditive u := by
    intro m n; dsimp [u]; linarith only [annealed_cut μ st h0 h1 a b m n hE]
  have hb : BddBelow (Set.range fun n : ℕ=>u n/n) := by
    refine ⟨0,?_⟩; rintro _ ⟨n,rfl⟩
    exact div_nonneg (by dsimp [u]; linarith only [annealed_nonneg μ h0 h1 a b n E]) (Nat.cast_nonneg n)
  have lim := h.tendsto_lim hb
  have inv : Tendsto (fun n : ℕ=>(1:ℝ)/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have res := lim.sub inv
  rw [sub_zero,Subadditive.lim] at res
  apply res.congr; intro n; change (annealed μ γ a b n E+1)/n-1/n=_; ring
end C186AJ
