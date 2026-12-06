module
public import C186AL.Activation
public import C186AK.WindowTest

@[expose] public section


/-! Exact original deterministic complete-block capture, and comparison
with the actual centered quartic on rendered overlapping-free prefixes. -/
noncomputable section
namespace C186AL
open Classical Finset C186AK C186F
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

theorem complete_grid_block {a S n L : ℕ} (hn : 0<n) (fit : a+S≤L) (scale : 2*n≤S) :
    ∃ k : Fin (L/n), a≤k.val*n ∧ (k.val+1)*n≤a+S := by
  let k := a/n+1
  have q := Nat.mod_add_div a n
  have r := Nat.mod_lt a hn
  have asq : a≤k*n := by
    dsimp [k];rw [Nat.add_mul,one_mul,Nat.mul_comm (a/n)]
    omega
  have last : (k+1)*n≤a+S := by
    dsimp [k];rw [Nat.add_mul,one_mul,Nat.add_mul,one_mul,Nat.mul_comm (a/n)]
    omega
  have v : k+1≤L/n := (Nat.le_div_iff_mul_le hn).mpr (last.trans fit)
  exact ⟨⟨k,by omega⟩,asq,last⟩

def arranged {J : Type*} (a : J→ℕ) (S : ℕ) : Prop :=
  ∀ i j, i≠j → a i+S≤a j ∨ a j+S≤a i

theorem distinct_prefix_blocks {J : Type*} (a : J→ℕ) {S n L : ℕ} (hn : 0<n)
    (fit : ∀ j,a j+S≤L) (scale : 2*n≤S) (disj : arranged a S) :
    ∃ e : J↪Fin (L/n), ∀ j,a j≤(e j).val*n ∧ ((e j).val+1)*n≤a j+S := by
  let k (j : J) := Classical.choose (complete_grid_block hn (fit j) scale)
  have A (j : J) := Classical.choose_spec (complete_grid_block hn (fit j) scale)
  change ∀ j,a j≤(k j).val*n ∧ ((k j).val+1)*n≤a j+S at A
  refine ⟨⟨k,?_⟩,A⟩
  intro i j eq
  by_contra ne
  have strict : (k j).val*n < ((k j).val+1)*n := by
    rw [Nat.add_mul,one_mul];omega
  have ai := A i
  have aj := A j
  rw [eq] at ai
  rcases disj i j ne with h|h <;> omega

variable {J F : Type*} [Fintype J] [DecidableEq J] [Field F] [Fintype F]

def directTouch {S : ℕ} (a : J→ℕ) (later : ℕ→Option Bool) (j : J) : Bool :=
  decide (∃ i : Fin S, later (a j+i.val)≠none)

def render {S : ℕ} (a : J→ℕ) (base : ℕ→Bool) (later : ℕ→Option Bool)
    (T : F→Bool) (sites : Fin S→F) (c : J→F×Bool) (u : ℕ) : Bool :=
  match later u with
  | some b => b
  | none =>
    if h : ∃ j,a j≤u ∧ u<a j+S then
      let j := h.choose
      have v : a j≤u ∧ u<a j+S := h.choose_spec
      onEmission T sites (c j) ⟨u-a j,by omega⟩
    else base u

theorem render_pristine {S : ℕ} (a : J→ℕ) (disj : arranged a S)
    (base : ℕ→Bool) (later : ℕ→Option Bool) (T : F→Bool) (T0 : T 0=false)
    (sites : Fin S→F) (c : J→F×Bool) (j : J) (pure : pristine (c j))
    (safe : directTouch (S:=S) a later j=false) (u : ℕ) (u0 : a j≤u) (u1 : u<a j+S) :
    render a base later T sites c u=false := by
  have hu : u=a j+(u-a j) := by omega
  have i : u-a j<S := by omega
  have hl : later u=none := by
    by_contra h
    have e : ∃ i : Fin S, later (a j+i.val)≠none := ⟨⟨u-a j,i⟩,by rwa [←hu]⟩
    simp [directTouch,e] at safe
  unfold render
  rw [hl]
  have H : ∃ k,a k≤u ∧ u<a k+S := ⟨j,u0,u1⟩
  rw [dite_eq_left H]
  let k := Classical.choose H
  have A : a k≤u ∧ u<a k+S := Classical.choose_spec H
  have e : k=j := by
    by_contra n
    rcases disj k j n with q|q <;> omega
  have pe : pristine (c k) := by rwa [e]
  have z := pristine_emits_zero T T0 sites (c k) pe
  apply congrFun z

def fairCenter (n : ℕ) : ℝ := (3*(n:ℝ)^2-2*(n:ℝ))/(n:ℝ)^4
def restrictGrid {n L : ℕ} (x : ℕ→Bool) (k : Fin (L/n)) (i : Fin n) := x (k.val*n+i.val)

theorem block_score_centered {n : ℕ} (hn : 0<n) (x : Fin n→Bool) :
    origScore x=(blockSum (Finset.univ : Finset (Fin n)) x/(n:ℝ))^4-fairCenter n := by
  simpa [origScore,fairCenter] using quartic_centered Finset.univ x (by simpa using hn)

theorem pure_raw_quartic {n : ℕ} (hn : 0<n) (x : Fin n→Bool) (zero : ∀ i,x i=false) :
    (blockSum Finset.univ x/(n:ℝ))^4=1 := by
  have h : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp [blockSum,zero,C186AK.spin,h]

theorem rendered_quartic_total {S n L : ℕ} (hn : 0<n) (a : J→ℕ) (fit : ∀ j,a j+S≤L)
    (scale : 2*n≤S) (disj : arranged a S) (base : ℕ→Bool) (later : ℕ→Option Bool)
    (T : F→Bool) (T0 : T 0=false) (sites : Fin S→F) (c : J→F×Bool) :
    survivors (fun (_ : Unit) j=>directTouch (S:=S) a later j) c ()-
      ((L/n:ℕ):ℝ)*fairCenter n ≤
    ∑ k : Fin (L/n),origScore (restrictGrid (render a base later T sites c) k : Fin n→Bool) := by
  obtain ⟨e,E⟩ := distinct_prefix_blocks a hn fit scale disj
  let x (k : Fin (L/n)) : Fin n→Bool := restrictGrid (render a base later T sites c) k
  let P := (Finset.univ : Finset J).filter (fun j=>pristine (c j) ∧ directTouch (S:=S) a later j=false)
  let R (k : Fin (L/n)) := (blockSum Finset.univ (x k)/(n:ℝ))^4
  have valid (j : J) (hj : j∈P) : R (e j)=1 := by
    have hp := (mem_filter.mp hj).2
    apply pure_raw_quartic hn
    intro i
    have hk := E j
    have h4 : i.val<n := i.isLt
    have e0 : a j≤(e j).val*n+i.val := by omega
    have e1 : (e j).val*n+i.val<a j+S := by
      rw [Nat.add_mul,one_mul] at hk
      omega
    exact render_pristine a disj base later T T0 sites c j hp.1 hp.2 _ e0 e1
  have cnt : survivors (fun (_ : Unit) j=>directTouch (S:=S) a later j) c ()=(P.card:ℝ) := by
    calc
      _=∑ j,if j∈P then (1:ℝ) else 0 := by
        unfold survivors
        apply sum_congr rfl
        intro j _
        by_cases h : pristine (c j) <;> cases ht : directTouch (S:=S) a later j <;>
          simp [P,pureScore,h,ht,bitWeight]
      _=_ := by
        rw [←sum_filter]
        have eq : (univ.filter (·∈P))=P := by ext j;simp
        rw [eq];simp
  have raw : (P.card:ℝ)≤∑ k,R k := calc
    _=∑ j∈P,(1:ℝ) := by simp
    _=∑ j∈P,R (e j) := sum_congr rfl (fun j hj=>(valid j hj).symm)
    _=∑ k∈P.map e,R k := (Finset.sum_map ..).symm
    _≤_ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun k _ _=>by unfold R;positivity)
  change _≤∑ k,origScore (x k)
  simp_rw [block_score_centered hn]
  rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,cnt]
  exact sub_le_sub_right raw _

end C186AL
