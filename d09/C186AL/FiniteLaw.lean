module
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import C186F.Primary

@[expose] public section


/-! Finite probability calculus for the exact §05–§06 conditional flag law. -/
noncomputable section
namespace C186AL
open Finset C186F
open Classical
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

variable {U V : Type*} [Fintype U] [Fintype V]

def atom (u x : U) : ℝ := if x=u then 1 else 0
def mix (p : ℝ) (a b : U→ℝ) (x : U) := (1-p)*a x+p*b x
def push (f : U→V) (p : U→ℝ) (v : V) := ∑ u,p u*atom (f u) v
def ex (p f : U→ℝ) := ∑ u,p u*f u
def event (p : U→ℝ) (s : Set U) := ex p (fun u => if u∈s then 1 else 0)

omit [Fintype U] in
theorem atom_nonneg (u x : U) : 0≤atom u x := by unfold atom;split <;> norm_num

theorem atom_ex (u : U) (f : U→ℝ) : ex (atom u) f=f u := by
  simp [ex,atom,ite_mul]

theorem atom_law (u : U) : law (atom u) :=
  ⟨atom_nonneg u,by simpa [ex] using atom_ex u (fun _=>1)⟩

theorem mix_law {p : ℝ} (h0 : 0≤p) (h1 : p≤1) {a b : U→ℝ}
    (ha : law a) (hb : law b) : law (mix p a b) := by
  refine ⟨fun x => add_nonneg (mul_nonneg (sub_nonneg.mpr h1) (ha.1 x))
    (mul_nonneg h0 (hb.1 x)),?_⟩
  simp only [mix,sum_add_distrib,←mul_sum,ha.2,hb.2,mul_one,sub_add_cancel]

theorem push_ex (f : U→V) (p : U→ℝ) (g : V→ℝ) :
    ex (push f p) g=ex p (g∘f) := by
  unfold ex push
  simp only [sum_mul, mul_assoc]
  rw [sum_comm]
  congr 1
  ext u
  rw [←mul_sum]
  congr 1
  exact atom_ex _ _

theorem push_law (f : U→V) {p : U→ℝ} (hp : law p) : law (push f p) := by
  refine ⟨fun v => sum_nonneg fun u _ => mul_nonneg (hp.1 u) (atom_nonneg ..),?_⟩
  simpa [ex] using (push_ex f p (fun _=>1)).trans (show ex p (fun _=>1)=1 by simpa [ex] using hp.2)

theorem ex_mix (p : ℝ) (a b f : U→ℝ) :
    ex (mix p a b) f=(1-p)*ex a f+p*ex b f := by
  simp only [ex,mix,add_mul,mul_assoc,sum_add_distrib,mul_sum]

theorem ex_mono {p f g : U→ℝ} (hp : law p) (h : ∀ x,f x≤g x) : ex p f≤ex p g :=
  sum_le_sum fun x _=>mul_le_mul_of_nonneg_left (h x) (hp.1 x)

theorem ex_const {p : U→ℝ} (hp : law p) (c : ℝ) : ex p (fun _=>c)=c := by
  rw [ex,←sum_mul,hp.2,one_mul]

theorem ex_add (p f g : U→ℝ) : ex p (fun x=>f x+g x)=ex p f+ex p g := by
  simp only [ex,mul_add,sum_add_distrib]

theorem ex_mul (p f : U→ℝ) (c : ℝ) : ex p (fun x=>c*f x)=c*ex p f := by
  simp only [ex,mul_sum];congr 1;ext x;ring

theorem ex_sum {J : Type*} [Fintype J] (p : U→ℝ) (f : J→U→ℝ) :
    ex p (fun x=>∑ j,f j x)=∑ j,ex p (f j) := by
  simp only [ex,mul_sum];exact sum_comm

def uniform (U : Type*) [Fintype U] (_ : U) : ℝ := 1/(Fintype.card U:ℝ)

theorem uniform_law [Nonempty U] : law (uniform U) := by
  refine ⟨fun _=>by unfold uniform; positivity,?_⟩
  have h : (Fintype.card U:ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [uniform,Fintype.card_pos,h]

theorem uniform_reindex [Nonempty U] (e : U≃U) (f : U→ℝ) :
    ex (uniform U) (f∘e)=ex (uniform U) f := by
  simpa [ex,uniform,Function.comp_def] using (e.sum_comp (fun u=>uniform U u*f u))

theorem uniform_event {s : Set U} [DecidablePred (·∈s)] :
    event (uniform U) s=((univ.filter (·∈s)).card:ℝ)/(Fintype.card U:ℝ) := by
  rw [event,ex]
  simp only [uniform,mul_ite,mul_one,mul_zero,←sum_filter,sum_const,nsmul_eq_mul]
  ring

theorem uniform_product (f : U→V→ℝ) :
    ex (uniform (U×V)) (fun x => f x.1 x.2)=ex (uniform U) (fun u=>ex (uniform V) (f u)) := by
  rw [ex,Fintype.sum_prod_type]
  simp only [ex,uniform,Fintype.card_prod,Nat.cast_mul,mul_sum]
  apply sum_congr rfl;intro u _;apply sum_congr rfl;intro v _
  rw [one_div,one_div,one_div,mul_inv];ring

section Dependent
variable {J : Type*} [Fintype J] [DecidableEq J] {T : J→Type*} [∀ j,Fintype (T j)]

def independent (p : ∀ j,T j→ℝ) (x : ∀ j,T j) := ∏ j,p j (x j)

theorem independent_law (p : ∀ j,T j→ℝ) (hp : ∀ j,law (p j)) : law (independent p) := by
  refine ⟨fun x => prod_nonneg (fun j _=>(hp j).1 (x j)),?_⟩
  unfold independent
  rw [←Fintype.prod_sum p]
  simp [fun j=>(hp j).2]

theorem independent_factor (p : ∀ j,T j→ℝ) (g : ∀ j,T j→ℝ) :
    ex (independent p) (fun x=>∏ j,g j (x j))=∏ j,ex (p j) (g j) := by
  unfold ex independent
  simp_rw [←prod_mul_distrib]
  exact (Fintype.prod_sum (fun j w=>p j w*g j w)).symm

theorem independent_marginal (p : ∀ j,T j→ℝ) (hp : ∀ j,law (p j)) (j : J) (g : T j→ℝ) :
    ex (independent p) (fun x=>g (x j))=ex (p j) g := by
  let f (i : J) (w : T i) : ℝ := if h : i=j then g (cast (congrArg T h) w) else 1
  have eq (x : ∀ j,T j) : (∏ i,f i (x i))=g (x j) := by
    rw [prod_eq_single j]
    · simp [f]
    · intro i _ h; simp [f,h]
    · simp
  rw [←show (fun x : ∀ j,T j=>∏ i,f i (x i))=(fun x=>g (x j)) from funext eq,independent_factor]
  rw [prod_eq_single j]
  · congr 1;ext w;simp [f]
  · intro i _ h
    simpa [f,h] using ex_const (hp i) 1
  · simp

end Dependent
end C186AL
