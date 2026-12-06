/- SPDX-License-Identifier: Apache-2.0 -/
module
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

-- Accepted model declarations: C186X.Cycle
namespace C186X
def Crossing (F : ℝ → ℝ) (z : ℝ) : Prop := 0<z ∧ F z=1 ∧ ∀ q, 0<q → q<z → F q<1

end C186X

-- Accepted model declarations: C186F.Cramer
namespace C186F
open Finset Filter Set
open scoped Topology
variable {ι : Type*} [Fintype ι]
noncomputable def mgf (p u : ι → ℝ) (s : ℝ) := ∑ i, p i * Real.exp (u i*s)

end C186F

-- Accepted model declarations: C186F.Fibers
namespace C186F
open Finset
abbrev Cube (n : ℕ) := Finset (Fin n)

def layer (n k : ℕ) : Finset (Cube n) := (univ : Finset (Fin n)).powersetCard k

def push {n : ℕ} (q : Cube n → ℝ) (k : ℕ) : ℝ := ∑ w ∈ layer n k, q w

end C186F

-- Accepted model declarations: C186F.PatKernel
namespace C186F
open Finset
def event {n : ℕ} (P A w : Cube n) : ℝ := if P ⊆ w ∧ w ⊆ A then 1 else 0

noncomputable def prob {n : ℕ} (q : Cube n → ℝ) (P A : Cube n) :=
  ∑ w, q w * event P A w

end C186F

-- Accepted model declarations: C186F.HistClosure
namespace C186F
open Finset
def completeMatch {n : ℕ} (d : ℕ) (q r : Cube n → ℝ) :=
  ∀ P Z : Cube n, Disjoint P Z → P.card + Z.card ≤ d → prob q P (univ \ Z) = prob r P (univ \ Z)

end C186F

-- Accepted model declarations: C186F.Symmetrize
namespace C186F
open Finset
noncomputable def flat (n : ℕ) (k : ℕ) : ℝ := (n.choose k:ℝ)/(2:ℝ)^n

noncomputable def uniform (n : ℕ) : Cube n → ℝ := fun _ => 1/(2:ℝ)^n

noncomputable def wordTV {n : ℕ} (p q : Cube n → ℝ) : ℝ := (∑ w, |p w-q w|)/2

def law {α : Type*} [Fintype α] (p : α → ℝ) : Prop := (∀ w, 0 ≤ p w) ∧ ∑ w, p w = 1

def admissible (n d : ℕ) (δ : ℝ) (q : Cube n → ℝ) : Prop :=
  law q ∧ completeMatch d q (uniform n) ∧ wordTV q (uniform n) ≤ δ

end C186F

-- Accepted model declarations: C186F.Channel
namespace C186F
open Finset
noncomputable def productWeight {n : ℕ} (one zero : Fin n → ℝ) (v : Cube n) :=
  (∏ i ∈ v, one i) * ∏ i ∈ univ \ v, zero i

theorem product_total {n : ℕ} (one zero : Fin n → ℝ) :
    ∑ v : Cube n, productWeight one zero v = ∏ i, (one i+zero i) := by
  rw [prod_add]; simp [productWeight]

noncomputable def prOne {n : ℕ} (ret : ℝ) (w : Cube n) (i : Fin n) :=
  if i ∈ w then (1+ret)/((2:ℕ):ℝ) else (1-ret)/((2:ℕ):ℝ)

noncomputable def channel {n : ℕ} (ret : ℝ) (w v : Cube n) :=
  productWeight (prOne ret w) (fun i => 1-prOne ret w i) v

theorem channel_nonnegative {n : ℕ} (r : ℝ) (h0 : 0 ≤ r) (h1 : r ≤ 1) (w v : Cube n) : 0 ≤ channel r w v := by
  unfold channel productWeight; apply mul_nonneg <;> apply prod_nonneg <;> intro i _ <;> unfold prOne <;> split <;> linarith

theorem channel_mass {n : ℕ} (r : ℝ) (w : Cube n) : ∑ v, channel r w v=1 := by
  unfold channel; rw [product_total]; simp

noncomputable def refreshed {n : ℕ} (r : ℝ) (p : Cube n → ℝ) (v : Cube n) := ∑ w, p w*channel r w v

theorem refreshed_law {n : ℕ} {p : Cube n → ℝ} (hp : law p) (r : ℝ) (h0 : 0 ≤ r) (h1 : r ≤ 1) :
    law (refreshed r p) := by
  refine ⟨fun _ => sum_nonneg (fun w _ => mul_nonneg (hp.1 w) (channel_nonnegative r h0 h1 _ _)),?_⟩
  calc
    (∑ v : Cube n, refreshed r p v) =
        ∑ w : Cube n, ∑ v : Cube n, p w * channel r w v := Finset.sum_comm
    _ = ∑ w : Cube n, p w := Finset.sum_congr rfl (fun w _ =>
      ((Finset.mul_sum (s := Finset.univ) (f := channel r w) (a := p w)).symm.trans
        ((congrArg (fun x => p w * x) (channel_mass r w)).trans (mul_one (p w)))))
    _ = 1 := hp.2

end C186F

-- Accepted model declarations: C186F.CycleLaw
namespace C186F
open Finset
noncomputable def padP (j : Fin 3) : ℝ := if j=0 then 1/((2:ℕ):ℝ) else 1/((4:ℕ):ℝ)

def padU (a b : ℝ) (j : Fin 3) : ℝ := if j=0 then 0 else if j=1 then a else -b

end C186F

-- Accepted model declarations: U8X.A01SquareCertificate
namespace U8X
def cert (u v x : ℝ) := (x-u)*(x-v)

end U8X

-- Accepted model declarations: U8X.C21ConsecutiveLegs
namespace U8X
def admissible (s r : ℕ) := r^2=s^2+(s+1)^2

end U8X

-- Accepted model declarations: U8X.B11PrimalWeights
namespace U8X
noncomputable def tau (u v w : ℝ) := u*v / cert u v w

noncomputable def rho (u v w : ℝ) := u*w / ((u+v)*(w-v))

end U8X

-- Accepted model declarations: C186AG.Width
namespace C186AG
structure Width where
  j : ℕ
  r : ℕ
  hj : 3 ≤ j
  pell : U8X.admissible j r

namespace Width
variable (p : Width)
abbrev R := p.r+1

abbrev n := 2*p.R

noncomputable abbrev J : ℝ := p.j

noncomputable abbrev K : ℝ := p.J+1

noncomputable abbrev r' : ℝ := p.r

noncomputable abbrev R' : ℝ := p.r'+1

noncomputable abbrev u : ℝ := p.J^2

noncomputable abbrev v : ℝ := p.K^2

noncomputable abbrev w : ℝ := p.u+p.v

noncomputable abbrev z : ℝ := p.R'^2

noncomputable def c := U8X.tau p.u p.v p.z

noncomputable def rho := U8X.rho p.u p.v p.z

noncomputable def h := (p.v-p.u)/p.w

end Width
end C186AG

-- Accepted model declarations: C186AG.Kernel
namespace C186AG
namespace Width
variable (p : Width)
noncomputable def A := p.R'*(p.z-p.v)*(p.z-p.w)/(p.J*(p.v-p.u)*p.v)

noncomputable def B := p.R'*(p.z-p.u)*(p.z-p.w)/(p.K*(p.v-p.u)*p.u)

noncomputable def C := p.R'*(p.z-p.u)*(p.z-p.v)/(p.r'*p.u*p.v)

noncomputable def massR (t : ℝ) := p.rho+p.h*t

end Width
end C186AG

-- Accepted model declarations: C186AG.Stock
namespace C186AG.Width
variable (p : Width)
noncomputable def stock := ((2:ℕ):ℝ)*C186F.flat p.n 1

noncomputable def cap := p.stock/p.rho

noncomputable def baseS := p.c*p.R'/(p.z-p.J*p.K)

end C186AG.Width

-- Accepted model declarations: C186AG.Face
namespace C186AG.Width
variable (p : Width)
noncomputable def T (b : ℝ) :=
  min (p.B*p.baseS) ((b-p.rho)/(p.h+p.C/p.B))

end C186AG.Width

-- Accepted model declarations: C186AG.Grid
namespace C186AG.Width
open U8X
variable (p : Width)
def rad (i : ℕ) := (p.R-i)+(i-p.R)

def endpoint (i : ℕ) : ℝ := if p.rad i=p.R then 1 else 0

end C186AG.Width

-- Accepted model declarations: C186AG.Sites
namespace C186AG.Width
open Finset
variable (p : Width)
def site : Fin 9 → ℕ := ![0,1,p.R-(p.j+1),p.R-p.j,p.R,p.R+p.j,p.R+(p.j+1),p.R+p.r,p.n]

noncomputable def spread (F : Fin 9 → ℝ) (i : ℕ) := ∑ a, if p.site a=i then F a else 0

end C186AG.Width

-- Accepted model declarations: C186AG.ContactRows
namespace C186AG.Width
open Finset
variable (p : Width)
abbrev V := Fin 9 → ℝ

noncomputable def coords (t s : ℝ) : V :=
  ![(p.c+s)/((2:ℕ):ℝ),(-p.massR t-p.C*s)/((2:ℕ):ℝ),(t+p.B*s)/((2:ℕ):ℝ),(1-p.c-t-p.A*s)/((2:ℕ):ℝ),p.massR t-1,
    (1-p.c-t+p.A*s)/((2:ℕ):ℝ),(t-p.B*s)/((2:ℕ):ℝ),(-p.massR t+p.C*s)/((2:ℕ):ℝ),(p.c-s)/((2:ℕ):ℝ)]

end C186AG.Width

-- Accepted model declarations: C186AG.Primary
namespace C186AG.Width
open C186F Finset
variable (p : Width)
noncomputable def pure (q : Cube p.n → ℝ) := ∑ v, q v*p.endpoint v.card

end C186AG.Width

-- Accepted model declarations: C186AG.Realize
namespace C186AG.Width
open Finset C186F
variable (p : Width)
noncomputable def row (δ t s : ℝ) (i : ℕ) := flat p.n i+δ*p.spread (p.coords t s) i

end C186AG.Width

-- Accepted model declarations: C186AG.GlobalTilt
namespace C186AG.Width
open C186F Finset Polynomial
variable (p : Width)
def Primary (δ : ℝ) (q : Cube p.n → ℝ) := admissible p.n 5 δ q ∧ p.pure q=((2:ℕ):ℝ)/((2:ℕ):ℝ)^p.n+p.c*δ

end C186AG.Width

-- Accepted model declarations: C186AH.Mark
namespace C186AH
open Finset C186F
abbrev Mark (n : ℕ) := Cube n × Fin 3

def weight {n : ℕ} (Q : Cube n → ℝ) (r : ℝ) (c : Mark n) := refreshed r Q c.1 * padP c.2

def wordGain {n : ℕ} (a b : ℝ) (w : Cube n) := a*(n-w.card:ℕ)-b*w.card

def gain {n : ℕ} (a b : ℝ) (c : Mark n) := wordGain a b c.1 + padU a b c.2

def psi {n : ℕ} (q : Cube n → ℝ) (r a b : ℝ) := mgf (weight q r) (gain a b)

theorem weight_law {n : ℕ} {Q : Cube n → ℝ} (hq : law Q) {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) : law (weight Q r) := by
  have h := refreshed_law hq r h0 h1
  refine ⟨fun c => mul_nonneg (h.1 _) (by unfold padP; split <;> norm_num),?_⟩
  have padNorm : (∑ j : Fin 3, padP j)=1 := by
    rw [Fin.sum_univ_three]
    norm_num [padP]
  change (∑ c : Cube n × Fin 3, refreshed r Q c.1 * padP c.2)=1
  calc
    _ = ∑ v : Cube n, ∑ j : Fin 3, refreshed r Q v * padP j := by
      rw [Fintype.sum_prod_type]
    _ = ∑ v : Cube n, refreshed r Q v := Finset.sum_congr rfl (fun v _ =>
      ((Finset.mul_sum (s := Finset.univ) (f := padP) (a := refreshed r Q v)).symm.trans
        ((congrArg (fun x => refreshed r Q v * x) padNorm).trans (mul_one (refreshed r Q v)))))
    _ = 1 := h.2

end C186AH

-- Accepted model declarations: C186AH.Transform
namespace C186AH
open Finset C186X C186F
open Classical in
noncomputable def root {n : ℕ} (p : Cube n → ℝ) (r a b : ℝ) :=
  if h : ∃ z, Crossing (psi p r a b) z then h.choose else 0

end C186AH

-- Accepted model declarations: C186AH.Competition
namespace C186AH
open Finset C186F
variable {W : C186AG.Width}
def low (a z : ℝ) := Real.exp (a*z)

def high (b z : ℝ) := Real.exp (-b*z)

def M (a b z : ℝ) := (low a z+high b z)/((2:ℕ):ℝ)

def nu (a b z : ℝ) := (low a z-high b z)/(low a z+high b z)

end C186AH

-- Accepted model declarations: C186AI.Pairing
namespace C186AI
open C186AG C186AH Finset Real
def L (t : ℝ) := 1+(t+((3:ℕ):ℝ))*sinh t+t*cosh t+(t/((2:ℕ):ℝ)-1)*cosh (√((2:ℕ):ℝ)*t)-(((9:ℕ):ℝ)*√((2:ℕ):ℝ)/((4:ℕ):ℝ))*sinh (√((2:ℕ):ℝ)*t)

end C186AI

-- Accepted model declarations: C186AI.Enclosure
namespace C186AI
open Real
namespace enc
variable {x l h y a b : ℝ}
end enc
def lo : ℝ := 5468/1000

def hi : ℝ := 5469/1000

end C186AI

-- Accepted model declarations: C186B.Prefix
namespace C186B
open Finset
variable {C : Type*} [Fintype C]
def iid (P : C → ℝ) : ℕ → (List C → ℝ) → ℝ
  | 0,F => F []
  | n+1,F => ∑ c,P c * iid P n (fun cs => F (c::cs))

end C186B

-- Accepted model declarations: C186B.Material
namespace C186B
open Finset C186F
def padSites (a b : ℝ) (k : Fin 3) : List ℝ :=
  if k=Fin.rev (Fin.last 2) then [] else
    [if k=Fin.castSucc (Fin.last 1) then a else -b]

end C186B

-- Accepted model declarations: C186AH.Sites
namespace C186AH
open Finset C186F C186B
variable {W : C186AG.Width}
def sites (a b : ℝ) (c : (Mark W.n)) : List ℝ :=
  List.ofFn (fun i : Fin W.n => if i ∈ c.1 then -b else a) ++ padSites a b c.2

def offsetAvg (P : (Mark W.n) → ℝ) (a b : ℝ)
    (F : (c : (Mark W.n)) → Fin (sites (W:=W) a b c).length → ℝ) : ℝ :=
  ∑ c,(P c/(((W.n:ℝ)+1/((2:ℕ):ℝ))))*(∑ i,F c i)

end C186AH

-- Accepted model declarations: U8V.V39SingularEnergy
open scoped BigOperators
namespace U8V
open scoped InnerProductSpace
open Module
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
def svCount (T : E→ₗ[ℝ]F) (t : ℝ) :=
  Fintype.card {i : Fin (finrank ℝ E) // T.singularValues i ≤ t}

end U8V

-- Accepted model declarations: C186B.Box
namespace C186B
open Finset U8V
abbrev BoxE (N : ℕ) := EuclideanSpace ℝ (Fin N)

def boxRaw (h : ℕ→ℝ) (N : ℕ) : (Fin N→ℝ)→ₗ[ℝ](Fin N→ℝ) where
  toFun x i := h i*x i + if 0 < i.val then x ⟨i.val-1, (Nat.sub_le i.val 1).trans_lt i.isLt⟩ else 0
  map_add' x y := by
    funext i
    change h i*(x i+y i)+(if 0 < i.val then x _+y _ else 0)=_
    simp only [Pi.add_apply]; split_ifs <;> ring
  map_smul' k x := by
    funext i; simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply]; split_ifs <;> ring

def boxD (h : ℕ→ℝ) (N : ℕ) : BoxE N→ₗ[ℝ]BoxE N :=
  letI : RingHomCompTriple (RingHom.id ℝ) (RingHom.id ℝ) (RingHom.id ℝ) :=
    RingHomCompTriple.ids
  (WithLp.linearEquiv (↑(2:ℕ) : ENNReal) ℝ _).symm.toLinearMap.comp
    ((boxRaw h N).comp (WithLp.linearEquiv (↑(2:ℕ) : ENNReal) ℝ _).toLinearMap)

/-- The original open-box singular count with a shared canonical finite-dimensional witness. -/
abbrev observedBoxCount (h : ℕ→ℝ) (N : ℕ) (t : ℝ) : ℕ :=
  letI : Module.Finite ℝ (BoxE N) := WithLp.instModuleFinite (↑(2:ℕ) : ENNReal) ℝ (Fin N → ℝ)
  svCount (boxD h N) t

def hop (xs : List ℝ) (i : ℕ) : ℝ := Real.exp (-xs[i]?.getD 0)

end C186B

-- Accepted model declarations: C186AH.Box
namespace C186AH
open Finset C186F C186B U8V
variable {W : C186AG.Width}
def path (a b : ℝ) (c : (Mark W.n)) (i : ℕ) (cs : List (Mark W.n)) :=
  (sites (W:=W) a b c).drop i ++ cs.flatMap (sites (W:=W) a b)

def expCount (Q : Cube W.n → ℝ) (r a b : ℝ) (N : ℕ) (t : ℝ) : ℝ :=
  offsetAvg (W:=W) (weight Q r) a b (fun c i => iid (weight Q r) N (fun cs =>
    (observedBoxCount (hop (path (W:=W) a b c i cs)) N t:ℝ)))

end C186AH

-- Accepted model declarations: C186AH.IDS
namespace C186AH
open Finset C186B C186F U8V Filter
open scoped Topology
variable {W : C186AG.Width}
def expectedIDS (Q : Cube W.n→ℝ) (r a b t : ℝ) :=
  sInf ((fun n : ℕ => (expCount Q r a b n t+1)/n) '' Set.Ici 1)

end C186AH

-- Accepted model declarations: C186Q.Product
namespace C186Q
open C186B C186F Finset MeasureTheory
open scoped ENNReal
def pmass {A : Type*} [Fintype A] {P : A→ℝ} (hP : law P) : PMF A :=
  ⟨fun c=>ENNReal.ofReal (P c), by
    have h := hasSum_fintype (fun c=>ENNReal.ofReal (P c))
    rwa [←ENNReal.ofReal_sum_of_nonneg (fun c _=>hP.1 c),hP.2,ENNReal.ofReal_one] at h⟩

variable {A : Type*} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
def seqLaw {P : A→ℝ} (hP : law P) : Measure (ℕ→A) :=
  Measure.infinitePi (fun _:ℕ => (pmass hP).toMeasure)

def word {n : ℕ} (ω : ℕ→A) : Fin n→A := fun i=>ω i

end C186Q

-- Accepted model declarations: C186AH.Quenched
namespace C186AH
open C186B C186F C186Q Filter MeasureTheory
open scoped Topology
variable {W : C186AG.Width}
scoped instance markSpace {n : ℕ} : MeasurableSpace (Mark n) := ⊤

scoped instance markSingleton {n : ℕ} : MeasurableSingletonClass (Mark n) := ⟨fun _=>trivial⟩

def streamHop (a b : ℝ) (init : List ℝ) (ω : ℕ→(Mark W.n)) (j : ℕ) :=
  hop (init++(List.ofFn (word (n:=j+1) ω)).flatMap (sites (W:=W) a b)) j

end C186AH

-- Accepted model declarations: C186AH.QuenchedExponent
namespace C186AH
open C186B C186F U8V C186Q Filter MeasureTheory
open scoped Topology
variable {W : C186AG.Width}
def sampleIDS (a b : ℝ) (init : List ℝ) (ω : ℕ→(Mark W.n)) (t : ℝ) :=
  limUnder atTop (fun n : ℕ=>(observedBoxCount (streamHop a b init ω) n t:ℝ)/n)

end C186AH

-- Accepted model declarations: C186AH.RealizedSwitch
namespace C186AH
open C186F Set Filter MeasureTheory
open scoped Topology
def Observed {W : C186AG.Width} {δ : ℝ} {Q : Cube W.n → ℝ} (H : W.Primary δ Q)
    (r a b z : ℝ) (h0 : 0≤r) (h1 : r≤1) : Prop :=
  ∀ᵐ ω ∂C186Q.seqLaw (weight_law H.1.1 h0 h1), ∀init:List ℝ, init.length≤W.n+1 →
    Tendsto (fun T : ℝ => -Real.log (sampleIDS (W:=W) a b init ω (Real.exp (-T)))/T) atTop (𝓝 z)

end C186AH

-- Accepted model declarations: C186AI.PhysicalScaling
namespace C186AI
open C186AG C186AH C186F Filter Set
open scoped Topology
def transverse {p : Width} (a b r : ℝ) (S V : Cube p.n→ℝ) :=
  r∈Ioo (0:ℝ) 1 ∧ root S r a b=root V r a b ∧
  deriv (fun s=>root S s a b) r ≠ deriv (fun s=>root V s a b) r ∧
  (∀s,0<s→s<r → root S s a b<root V s a b) ∧ (∀s,r<s→s≤1 → root V s a b<root S s a b)

end C186AI

namespace C186PellPaper
open C186AG C186AH C186F C186AI Filter Set
open scoped Topology

/-- Full fixed-contrast physical Pell conclusion at the selected profile root. -/
def PellOutcome {a b : ℝ} (w : ℕ → Width) (δ : ℕ → ℝ) (τ : ℝ) : Prop :=
    ∃ (β : ℝ) (S V : (i:ℕ)→Cube (w i).n→ℝ) (r : ℕ→ℝ) (C : ℝ),
      C186X.Crossing (M a b) β ∧ 0≤C ∧ (∀ i,(w i).Primary (δ i) (S i) ∧ (w i).Primary (δ i) (V i)) ∧
      (∀ i, (∀ k≤(w i).n, push (S i) k=(w i).row (δ i) 0 0 k) ∧
          (let T := (w i).T ((w i).stock/δ i); ∀ k≤(w i).n, push (V i) k=(w i).row (δ i) T (T/(w i).B) k)) ∧
      (∀ᶠ i in atTop, transverse (p:=w i) a b (r i) (S i) (V i) ∧
        |r i-τ/(((2:ℕ):ℝ)*nu a b β*(w i).J)|≤C/(w i).J^2 ∧
        ∀ (s : ℝ) (ss : s∈Ioc 0 1) (Q) (H : (w i).Primary (δ i) Q),
            Observed H s a b (root Q s a b) ss.1.le ss.2 ∧
            Tendsto (fun T : ℝ => -Real.log (expectedIDS Q s a b (Real.exp (-T)))/T) atTop (𝓝 (root Q s a b)) ∧
            min (root (S i) s a b) (root (V i) s a b)≤root Q s a b) ∧
      ∀ ℓ : ℝ, 0≤ℓ →
        Tendsto (fun i=> ((w i).J*(((w i).n:ℝ)+1/((2:ℕ):ℝ))*deriv (M a b) β/(δ i*(w i).T ((w i).stock/δ i)))*
           (root (S i) (ℓ/(w i).J) a b-root (V i) (ℓ/(w i).J) a b)) atTop (𝓝 (L (((2:ℕ):ℝ)*(ℓ*nu a b β))))
end C186PellPaper

namespace C186PellReview
open C186AG C186AI C186PellPaper Filter Set
open scoped Topology

/-- Fixed-contrast Pell switch and signed scaled gap, with the profile root characterized intrinsically. -/
theorem fixed_contrast_scaling {a b : ℝ} (ha : 0 < a) (hb : a < b)
    (w : ℕ → Width) (g : Tendsto (fun i => (w i).j) atTop atTop) (δ : ℕ → ℝ)
    (hd : ∀ i, 0 < δ i) (hc : ∀ i, δ i < (w i).cap) :
    ∃ τ : ℝ, (τ ∈ Ioo lo hi ∧ L τ = 0) ∧
      (∀ u : ℝ, u ∈ Ioo lo hi ∧ L u = 0 → u = τ) ∧
      PellOutcome (a := a) (b := b) w δ τ := by
  sorry

end C186PellReview


namespace C186AG.Width
open C186F Finset Polynomial
variable (p : Width)

noncomputable def inc (t s : ℝ) (a : Fin 9) := p.coords t s a-p.coords 0 0 a
noncomputable def poly (F : V) : ℝ[X] := ∑ a, monomial (p.site a) (F a)
noncomputable abbrev Hpol := p.poly (p.inc 1 (1/p.B))
noncomputable def PGF (q : Cube p.n → ℝ) (x : ℝ) := ∑ w, q w*x^w.card
def WordWins (δ x : ℝ) (q : Cube p.n → ℝ) := ∀ q', p.Primary δ q' → p.PGF q' x≤p.PGF q x

end C186AG.Width

namespace C186PellReview
open C186AG C186F Finset Polynomial

/-- Eq. (20), including the individual near-endpoint donor constraint. -/
def printedFace (p : Width) (δ t s : ℝ) : Prop :=
  0 ≤ t ∧ t ≤ 1 - p.c ∧ p.A * |s| ≤ 1 - p.c - t ∧ p.B * |s| ≤ t ∧
    p.C * |s| ≤ p.massR t ∧ |s| ≤ p.c ∧
    δ * (p.massR t + p.C * |s|) ≤ p.stock ∧
    δ * (1 - p.massR t) ≤ flat p.n p.R

/-- This count row is realized by a secondary-optimal primary word law. -/
def winningCountRow (p : Width) (δ x t s : ℝ) : Prop :=
  ∃ q : Cube p.n → ℝ, p.Primary δ q ∧ p.WordWins δ x q ∧
    ∀ i ≤ p.n, push q i = p.row δ t s i


/-- Exact first-regime word-law optimum and complete count-law face. -/
theorem first_calibration_regime (p : Width) (δ : ℝ) :
    (∀ q : Cube p.n → ℝ, admissible p.n 5 δ q →
      p.pure q ≤ 2 / (2 : ℝ)^p.n + p.c * δ) ∧
    (0 ≤ δ → δ ≤ p.cap →
      (∃ q : Cube p.n → ℝ, p.Primary δ q) ∧
        sSup (p.pure '' {q : Cube p.n → ℝ | admissible p.n 5 δ q}) =
          2 / (2 : ℝ)^p.n + p.c * δ) ∧
    (p.cap < δ → sSup (p.pure '' {q : Cube p.n → ℝ | admissible p.n 5 δ q}) <
      2 / (2 : ℝ)^p.n + p.c * δ) ∧
    (0 < δ → ∀ q : Cube p.n → ℝ, admissible p.n 5 δ q →
      (p.pure q = 2 / (2 : ℝ)^p.n + p.c * δ ↔
        ∃ t s, printedFace p δ t s ∧ ∀ i ≤ p.n, push q i = p.row δ t s i)) ∧
    (0 < δ → ∀ t s, printedFace p δ t s →
      ∃ q : Cube p.n → ℝ, p.Primary δ q ∧ wordTV q (uniform p.n) = δ ∧
        (∀ i ≤ p.n, push q i = p.row δ t s i) ∧
        (∀ w, q w = p.row δ t s w.card / (p.n.choose w.card : ℝ))) := by
  sorry

/-- Single simple tilt switch and all maximizing count rows. -/
theorem unique_secondary_tilt (p : Width) :
    ∃ z : ℝ, 0 < z ∧ z < 1 ∧ p.Hpol.eval z = 0 ∧ rootMultiplicity z p.Hpol = 1 ∧
      (∀ x : ℝ, 0 < x → x < 1 → p.Hpol.eval x = 0 → x = z) ∧
      ∀ δ x t s : ℝ, 0 < δ → δ < p.cap → 0 < x → x < 1 →
        (winningCountRow p δ x t s ↔
          0 ≤ t ∧ t ≤ p.T (p.stock / δ) ∧ s = t / p.B ∧
            (x < z → t = p.T (p.stock / δ)) ∧ (z < x → t = 0)) := by
  sorry

end C186PellReview


namespace C186AH
open C186F
variable {W : C186AG.Width}
def density (Q : Cube W.n → ℝ) (r a b : ℝ) (N : ℕ) (t : ℝ) :=
  expCount (W:=W) Q r a b N t/N

end C186AH

namespace C186Prop4
open C186AH C186F C186Q Filter MeasureTheory
open scoped C186AH Topology

/-- The standard outer-measure instance for the marked-sequence measure. -/
theorem markOuterMeasure (W : C186AG.Width) :
    OuterMeasureClass (Measure (ℕ → Mark W.n)) (ℕ → Mark W.n) :=
  Measure.instOuterMeasureClass

/-- The ordered open-box limits, for the equilibrium expected count and for one iid
future mark stream simultaneously over all cutoffs and permitted initial fragments. -/
def CountingExponent {W : C186AG.Width} {Q : Cube W.n → ℝ}
    (hQ : law Q) {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) (a b z : ℝ) : Prop :=
  (∀ E : ℝ, 0 ≤ E →
    Tendsto (fun N => density Q r a b N E) atTop (𝓝 (expectedIDS Q r a b E))) ∧
  Tendsto (fun E : ℝ => Real.log (expectedIDS Q r a b E) / Real.log E) (𝓝[>] 0) (𝓝 z) ∧
  Filter.Eventually (fun ω => ∀ init : List ℝ, init.length ≤ W.n + 1 →
    (∀ E : ℝ, 0 ≤ E →
      Tendsto (fun N : ℕ => (C186B.observedBoxCount (streamHop a b init ω) N E : ℝ) / N)
        atTop (𝓝 (expectedIDS Q r a b E))) ∧
    Tendsto (fun E : ℝ => Real.log (sampleIDS (W := W) a b init ω E) / Real.log E)
      (𝓝[>] 0) (𝓝 z))
    (@MeasureTheory.ae _ _ _ (markOuterMeasure W) (seqLaw (weight_law hQ h0 h1)))

/-- Proposition 4 for all admissible fixed widths, primary laws and retentions.
At exact erasure the spectral exponent is the positive iid one-site root. -/
theorem spectral_root {W : C186AG.Width} {Q : Cube W.n → ℝ} {δ r a b : ℝ}
    (hQ : W.Primary δ Q) (ha : 0 < a) (hb : a < b) (h0 : 0 ≤ r) (h1 : r ≤ 1) :
    (∀ z : ℝ, (0 < z ∧ psi Q r a b z = 1) ↔ z = root Q r a b) ∧
    CountingExponent hQ.1.1 h0 h1 a b (root Q r a b) ∧
    (r = 0 → ∃ β : ℝ, (∀ z : ℝ, (0 < z ∧ M a b z = 1) ↔ z = β) ∧
      root Q r a b = β) := by
  sorry

end C186Prop4

