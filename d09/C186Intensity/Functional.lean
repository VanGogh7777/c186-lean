module
public import C186Intensity.Returns
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

/-! Exact-root tail for the *whole* prefix exponential functional. -/
namespace C186Intensity
open Classical Finset C186F
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2700000

private def cell (a : ℝ) (j : ℕ) (v : ℝ) : Prop :=
  a-(j+1)*Real.log 2<v ∧ v≤a-j*Real.log 2

private theorem cell_cover {a v : ℝ} (h : v≤a) :
    cell a ⌊(a-v)/Real.log 2⌋₊ v := by
  let H := Real.log 2
  have Hp : 0<H := Real.log_pos (by norm_num)
  have D0 : 0≤(a-v)/H := div_nonneg (sub_nonneg.mpr h) Hp.le
  have h₁ := (le_div_iff₀ Hp).mp (Nat.floor_le D0)
  have h₂ := (div_lt_iff₀ Hp).mp (Nat.lt_floor_add_one ((a-v)/H))
  exact ⟨by linarith only [h₂],by linarith only [h₁]⟩

private theorem trace_low (g : Bool→ℝ) (B : ℝ) (B0 : 0≤B) (G : ∀ b,-B≤g b)
    (s : ℝ) (xs : List Bool) (v : ℝ) (h : v∈trace g s xs) :
    s-(xs.length:ℝ)*B≤v := by
  induction xs generalizing s with
  | nil =>
    have eq : v=s := by simpa [trace] using h
    simp [eq]
  | cons b xs ih =>
    simp only [trace,List.mem_cons] at h
    rw [List.length_cons,Nat.cast_succ]
    obtain rfl|hm := h
    · nlinarith only [mul_nonneg (show 0≤(xs.length:ℝ)+1 by positivity) B0]
    · linarith only [ih (s+g b) hm,G b]

private theorem exp_cell {a v : ℝ} {j : ℕ} (h : cell a j v) :
    Real.exp v≤Real.exp a*(1/2:ℝ)^j := by
  apply (Real.exp_le_exp.mpr h.2).trans_eq
  rw [Real.exp_sub,Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ)<2)]
  rw [one_div,inv_pow]
  exact div_eq_mul_inv _ _

private theorem cell_weighted {a : ℝ} {J : ℕ} (xs : List ℝ)
    (fit : ∀ v∈xs,∃ j∈range J,cell a j v) :
    (xs.map Real.exp).sum ≤
      ∑ j∈range J,(Real.exp a*(1/2:ℝ)^j)*((xs.filter (cell a j)).length:ℝ) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨j,hj,hx⟩ := fit x List.mem_cons_self
    have add : Real.exp x≤∑ j∈range J,(Real.exp a*(1/2:ℝ)^j)*indicator (cell a j x) := by
      apply (exp_cell hx).trans
      have s := single_le_sum
        (f:=fun j=>(Real.exp a*(1/2:ℝ)^j)*indicator (cell a j x))
        (fun j _=>mul_nonneg (by positivity) (by unfold indicator;split <;> norm_num)) hj
      simpa only [indicator,ite_eq_left hx,mul_one] using s
    have eq (j : ℕ) : (((x::xs).filter (cell a j)).length:ℝ)=
        indicator (cell a j x)+((xs.filter (cell a j)).length:ℝ) := by
      by_cases e : cell a j x
      · simp [e,indicator,add_comm]
      · simp [e,indicator]
    simp_rw [eq,mul_add,sum_add_distrib]
    simpa using add_le_add add (ih (fun v hv=>fit v (List.mem_cons_of_mem x hv)))

private theorem half_linear (J : ℕ) :
    (∑ j∈range J,((j:ℝ)+1)*(1/2:ℝ)^j) = 4 - 2*((J:ℝ)+2)*(1/2:ℝ)^J := by
  induction J with
  | zero => norm_num
  | succ J ih =>
    rw [sum_range_succ,ih,Nat.cast_succ,pow_succ]
    ring

private theorem half_sum (J : ℕ) : (∑ j∈range J,(1/2:ℝ)^j)≤2 := by
  rw [geom_sum_eq (show (1/2:ℝ)≠1 by norm_num)]
  have E : ((1/2:ℝ)^J - 1)/(1/2-1)=2-2*(1/2:ℝ)^J := by ring
  rw [E]
  linarith only [pow_nonneg (by norm_num : 0≤(1/2:ℝ)) J]

private theorem path_cover (g : Bool→ℝ) (s a : ℝ) (n : ℕ) :
    ∃ J,∀ xs : List Bool,xs.length=n →
      (∀ v∈trace g s xs,v≤a) →
      ∀ v∈trace g s xs,∃ j∈range J,cell a j v := by
  let B := |g true| + |g false|
  let H := Real.log 2
  have Hp : 0<H := Real.log_pos (by norm_num)
  let J := ⌊(a-s+(n:ℝ)*B)/H⌋₊+1
  refine ⟨J,fun xs hx below v hv=>?_⟩
  let j := ⌊(a-v)/H⌋₊
  have low := trace_low g B (by dsimp [B]; positivity) (by
    intro b;cases b
    · linarith only [neg_abs_le (g false),abs_nonneg (g true)]
    · linarith only [neg_abs_le (g true),abs_nonneg (g false)]) s xs v hv
  rw [hx] at low
  have jb : j < J := Nat.lt_succ_of_le (Nat.floor_mono
    (div_le_div_of_nonneg_right (by linarith only [low]) Hp.le))
  exact ⟨j,mem_range.mpr jb,cell_cover (below v hv)⟩

private theorem band_partition (g : Bool→ℝ) (s a : ℝ) (n m : ℕ) :
    ∃ J,∀ xs : List Bool,xs.length=n →
      (List.map Real.exp (trace g s xs)).sum>4*m*Real.exp a →
      (∃ v∈trace g s xs,a<v) ∨ ∃ j∈range J,m*(j+1)<visits g (cell a j) s xs := by
  obtain ⟨J,hw⟩ := path_cover g s a n
  refine ⟨J,fun xs hl big=>?_⟩
  by_contra! none
  obtain ⟨all,counts⟩ := none
  have up := cell_weighted (trace g s xs) (hw xs hl all)
  have bound : (∑ j∈range J,(Real.exp a*(1/2:ℝ)^j)*((m:ℝ)*((j:ℝ)+1)))
      ≤ Real.exp a*((m:ℝ)*4) := by
    calc
      _ = Real.exp a*((m:ℝ)*(∑ j∈range J,((j:ℝ)+1)*(1/2:ℝ)^j)) := by
        rw [mul_sum,mul_sum]
        apply sum_congr rfl;intro j _;ring
      _ ≤ _ := by
        gcongr
        rw [half_linear]
        have non : 0≤2*((J:ℝ)+2)*(1/2:ℝ)^J := by positivity
        linarith
  have H := sum_le_sum (s:=range J) (fun j hj=>mul_le_mul_of_nonneg_left
    (show (((trace g s xs).filter (cell a j)).length:ℝ)≤(m:ℝ)*((j:ℝ)+1) by
      exact_mod_cast counts j hj) (show 0≤Real.exp a*(1/2:ℝ)^j by positivity))
  linarith only [big,up.trans (H.trans bound)]

private theorem draw_add (p : Tape) (i n : ℕ) (f g : List Bool→ℝ) :
    draw p i n (fun xs=>f xs+g xs)=draw p i n f+draw p i n g := by
  induction n generalizing i f g with
  | zero => rfl
  | succ n ih => simp only [draw,ih,mul_add,sum_add_distrib]

/-- Uniform finite whole-prefix functional bound with its exact
root multiplier. No union over individual exponential summands. -/
theorem functional_root
    {R σ q : ℝ} (_R0 : 0≤R) (σ0 : 0≤σ) (q0 : 0≤q) (q1 : q<1) :
    ∃ C>0,∀ (p : Tape) (_lp : ∀ i,law (p i)) (g : Bool→ℝ)
      (_disc : ∀ i,mg p g σ i≤q) {r : ℝ}, 0≤r → r≤R →
      ∀ (i n : ℕ) (s z A : ℝ),
      (∀ j≤n,(∏ b∈range j,mg p g r (i+b))≤A) →
      draw p i n (fun xs=>indicator (Real.exp z < (List.map Real.exp (trace g s xs)).sum))
        ≤ C*A*Real.exp (r*(s-z)) := by
  let H := Real.log 2
  let E := Real.exp (R*H)
  have Hp : 0<H := Real.log_pos (by norm_num)
  have Ep : 0<E := Real.exp_pos _
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one (show 0 < (1/2)/E by positivity) q1
  let m := k+1
  have mp : 0<(m:ℝ) := by dsimp [m]; positivity
  have hm : q^m*E≤1/2 := by
    apply (le_div_iff₀ Ep).mp
    exact ((pow_le_pow_of_le_one q0 q1.le (show k≤m from Nat.le_succ _)).trans hk.le)
  let D := Real.exp (σ*H)/(1-q)
  have D0 : 0≤D := div_nonneg (Real.exp_pos _).le (by linarith)
  let B := Real.log (4*m)
  have B0 : 0≤B := by
    apply Real.log_nonneg
    have M : 1≤(m:ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)
    linarith
  let C := (1+2*D)*Real.exp (R*B)
  refine ⟨C,by dsimp [C];positivity,fun p lp g disc r r0 rR i n s z A roots=>?_⟩
  have A1 : 1≤A := by simpa using roots 0 (Nat.zero_le _)
  have A0 : 0≤A := by linarith
  let a := z-B
  have thres : 4*(m:ℝ)*Real.exp a=Real.exp z := by
    unfold a B
    rw [Real.exp_sub,Real.exp_log (by positivity)]
    field_simp
  obtain ⟨J,part⟩ := band_partition g s a n m
  let top := fun xs=>indicator (∃ v∈trace g s xs,a<v)
  let band := fun j xs=>indicator (m*(j+1)<visits g (cell a j) s xs)
  have union :
      draw p i n (fun xs=>indicator (Real.exp z < (List.map Real.exp (trace g s xs)).sum))
        ≤ draw p i n top+∑ j∈range J,draw p i n (band j) := by
    rw [←draw_sum]
    rw [←draw_add]
    apply draw_mono p lp i n
    intro xs hx
    by_cases large : Real.exp z < (List.map Real.exp (trace g s xs)).sum
    · rw [indicator,ite_eq_left large]
      have b0 (j : ℕ) : 0≤band j xs := by unfold band indicator;split <;> norm_num
      obtain ht|⟨j,hj,hb⟩ := part xs hx (by simpa only [thres] using large)
      · dsimp only [top]; rw [indicator,ite_eq_left ht]
        exact le_add_of_nonneg_right (sum_nonneg fun j _=>b0 j)
      · have l : 1≤∑ j∈range J,band j xs := by
          simpa only [band,indicator,ite_eq_left hb] using (single_le_sum (f:=fun j=>band j xs) (fun j _=>b0 j) hj)
        exact l.trans (le_add_of_nonneg_left (by unfold top indicator;split <;> norm_num))
    · rw [indicator,ite_eq_right large]
      exact add_nonneg (by unfold top indicator;split <;> norm_num)
        (sum_nonneg fun _ _=>by unfold band indicator;split <;> norm_num)
  have top_up : draw p i n top≤A*Real.exp (r*(s-a)) := by
    unfold top
    rw [draw_hit p lp]
    exact hit_root p lp g _ r0 (fun _ h=>h.le) i n s A roots
  have band_up (j : ℕ) : draw p i n (band j)≤
      D*A*Real.exp (r*(s-a))*(1/2:ℝ)^j := by
    have hh : ∀ v,cell a j v→a-((j:ℝ)+1)*H≤v ∧ v≤a-((j:ℝ)+1)*H+H := by
      intro v hy;exact ⟨hy.1.le,by have := hy.2;dsimp [cell,H] at *;linarith⟩
    have one := band_visit_root p lp g (cell a j) σ0 q0 q1 r0 disc hh i n (m*(j+1)) s A roots
    apply one.trans
    have eq : r*(s-(a-((j:ℝ)+1)*H))=r*(s-a)+((j+1:ℕ):ℝ)*(r*H) := by push_cast;ring
    rw [eq,Real.exp_add,Real.exp_nat_mul,pow_mul]
    have base : q^m*Real.exp (r*H)≤1/2 := (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right rR Hp.le)) (pow_nonneg q0 _)).trans hm
    have pw : ((q^m)*Real.exp (r*H))^(j+1)≤(1/2:ℝ)^j :=
      (pow_le_pow_left₀ (by positivity) base _).trans
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ _))
    calc
      _ = (D*A*Real.exp (r*(s-a)))*((q^m)*Real.exp (r*H))^(j+1) := by rw [mul_pow];unfold D;ring
      _ ≤ _ := mul_le_mul_of_nonneg_left pw (by positivity)
  calc
    _ ≤ A*Real.exp (r*(s-a))+∑ j∈range J,D*A*Real.exp (r*(s-a))*(1/2:ℝ)^j :=
      union.trans (add_le_add top_up (sum_le_sum fun j _=>band_up j))
    _ ≤ A*Real.exp (r*(s-a))+(D*A*Real.exp (r*(s-a)))*2 := by
      rw [←mul_sum]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (half_sum J)
        (show 0≤D*A*Real.exp (r*(s-a)) by positivity))
    _ = (1+2*D)*A*Real.exp (r*(s-a)) := by ring
    _ ≤ C*A*Real.exp (r*(s-z)) := by
      have Eeq : r*(s-a)=r*(s-z)+r*B := by unfold a;ring
      rw [Eeq,Real.exp_add,show C=(1+2*D)*Real.exp (R*B) from rfl]
      convert mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right rR B0))
        (show 0≤(1+2*D)*A*Real.exp (r*(s-z)) by positivity) using 1 <;> ring

end
end C186Intensity
