module
public import C186AL.FiniteLaw
public import Mathlib.FieldTheory.Finite.Basic

@[expose] public section


/-! The original uniform affine finite-field *flag* draw. In particular
the positive protected endpoint mass is produced by the zero-slope draw,
not taken as a hypothesis about an arbitrary pairwise-independent law. -/
noncomputable section
namespace C186AL
open Classical Finset C186F
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option backward.isDefEq.respectTransparency false

variable {F J : Type*} [Field F] [Fintype F] [Fintype J] [DecidableEq J]

def mark (M : Finset F) (x : F) : Bool := decide (x∈M)
def flagRate (M : Finset F) : ℝ := M.card/(Fintype.card F:ℝ)
def affine (M : Finset F) (arg : J→F) (z : F×F) (j : J) := mark M (z.1*arg j+z.2)
def affineLaw (M : Finset F) (arg : J→F) := push (affine M arg) (uniform (F×F))

def endpoints {U : Type*} (p : ℝ) (lo hi : U) : U→ℝ := mix p (atom lo) (atom hi)

theorem endpoints_law {U : Type*} [Fintype U] {p : ℝ} (h0 : 0≤p) (h1 : p≤1) (lo hi : U) :
    law (endpoints p lo hi) := mix_law h0 h1 (atom_law lo) (atom_law hi)

theorem endpoint_ex {U : Type*} [Fintype U] (p : ℝ) (lo hi : U) (g : U→ℝ) :
    ex (endpoints p lo hi) g=(1-p)*g lo+p*g hi := by rw [endpoints,ex_mix,atom_ex,atom_ex]

theorem rate_unit (M : Finset F) : 0≤flagRate M ∧ flagRate M≤1 := by
  have c : (0:ℝ)<Fintype.card F := by exact_mod_cast Fintype.card_pos
  exact ⟨by unfold flagRate;positivity,(div_le_iff₀ c).mpr (by
    rw [one_mul]; exact_mod_cast Finset.card_le_univ M)⟩

theorem ex_mark (M : Finset F) (g : Bool→ℝ) :
    ex (uniform F) (g∘mark M)=(1-flagRate M)*g false+flagRate M*g true := by
  have e (x : F) : g (mark M x)=g false+(g true-g false)*(if x∈M then 1 else 0) := by
    by_cases h : x∈M <;> simp [mark,h]
  simp only [Function.comp_def,e,ex_add,ex_const (uniform_law (U:=F)),ex_mul]
  have h : ex (uniform F) (fun x => if x∈M then (1:ℝ) else 0)=flagRate M := by
    have H := uniform_event (s:=(↑M:Set F))
    have e : (Finset.univ.filter (· ∈ M))=M := by ext x;simp
    simpa only [event,Finset.mem_coe,e,flagRate] using H
  rw [h];ring

theorem affine_law (M : Finset F) (arg : J→F) : law (affineLaw M arg) :=
  push_law _ uniform_law

def affineOne (x : F) : F×F ≃ F×F where
  toFun z := (z.1,z.1*x+z.2)
  invFun z := (z.1,z.2-z.1*x)
  left_inv z := by ext <;> dsimp <;> ring
  right_inv z := by ext <;> dsimp <;> ring

def affineTwo (x y : F) (h : x≠y) : F×F ≃ F×F where
  toFun z := (z.1*x+z.2,z.1*y+z.2)
  invFun z := ((z.2-z.1)/(y-x),z.1-(z.2-z.1)/(y-x)*x)
  left_inv z := by
    have hn : y-x≠0 := sub_ne_zero.mpr h.symm
    ext <;> dsimp <;> field_simp <;> ring
  right_inv z := by
    have hn : y-x≠0 := sub_ne_zero.mpr h.symm
    ext <;> dsimp <;> field_simp <;> ring

theorem affine_one (M : Finset F) (arg : J→F) (j : J) (g : Bool→ℝ) :
    ex (affineLaw M arg) (fun w=>g (w j))=(1-flagRate M)*g false+flagRate M*g true := by
  unfold affineLaw
  rw [push_ex]
  change ex (uniform (F×F)) ((fun z=>g (mark M z.2))∘affineOne (arg j))=_
  rw [uniform_reindex,uniform_product (fun (_ : F) b=>g (mark M b)),ex_const uniform_law]
  exact ex_mark M g

theorem affine_two (M : Finset F) (arg : J→F) {i j : J}
    (h : arg i≠arg j) (g : Bool→Bool→ℝ) :
    ex (affineLaw M arg) (fun w=>g (w i) (w j))=
      ex (endpoints (flagRate M) false true) (fun a=>
        ex (endpoints (flagRate M) false true) (g a)) := by
  unfold affineLaw
  rw [push_ex]
  change ex (uniform (F×F)) ((fun z=>g (mark M z.1) (mark M z.2))∘affineTwo (arg i) (arg j) h)=_
  rw [uniform_reindex,uniform_product (fun a b=>g (mark M a) (mark M b)),endpoint_ex]
  have e (x : F) : ex (uniform F) (fun b=>g (mark M x) (mark M b))=
      (1-flagRate M)*g (mark M x) false+flagRate M*g (mark M x) true :=
    ex_mark M (g (mark M x))
  simp_rw [e]
  rw [show (fun x : F=>(1-flagRate M)*g (mark M x) false+flagRate M*g (mark M x) true)=
    ((fun a=>(1-flagRate M)*g a false+flagRate M*g a true)∘mark M) from rfl,ex_mark]
  rw [endpoint_ex,endpoint_ex]

theorem affine_zero_slice (M : Finset F) (arg : J→F) (g : (J→Bool)→ℝ) :
    ex (uniform (F×F)) (fun z=>if z.1=0 then g (affine M arg z) else 0)=
      (1/(Fintype.card F:ℝ))*ex (endpoints (flagRate M) (fun _=>false) (fun _=>true)) g := by
  rw [uniform_product (fun (a b : F)=>if a=0 then g (affine M arg (a,b)) else 0)]
  have e (a : F) : ex (uniform F) (fun w => if a=0 then g (affine M arg (a,w)) else 0)=
      if a=0 then ex (uniform F) ((fun b=>g (fun _=>b))∘mark M) else 0 := by
    by_cases h : a=0
    · subst a; simp only [eq_self,ite_true,Function.comp_apply]; apply congrArg (ex (uniform F)); funext w; congr 1; funext j; simp [affine]
    · simp [h,ex_const uniform_law]
  simp_rw [e]
  rw [endpoint_ex,ex_mark]
  simp [ex,uniform,mul_ite]

theorem affine_protected (M : Finset F) (arg : J→F) (w : J→Bool) :
    (1/(Fintype.card F:ℝ))*endpoints (flagRate M) (fun _=>false) (fun _=>true) w≤affineLaw M arg w := by
  change _≤ex (uniform (F×F)) (fun z=>atom (affine M arg z) w)
  have ep : ex (endpoints (flagRate M) (fun _ : J=>false) (fun _=>true)) (fun z=>atom z w) =
      endpoints (flagRate M) (fun _=>false) (fun _=>true) w := by rw [endpoint_ex]; rfl
  rw [←ep,←affine_zero_slice M arg (fun z=>atom z w)]
  · exact ex_mono uniform_law (fun z=>by split <;> simp [atom_nonneg])

end C186AL
