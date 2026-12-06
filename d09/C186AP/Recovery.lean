module
public import C186AP.FirstExit
public import C186AO.TrialIntensity
public import C186AJ.Pure

@[expose] public section

/-! Exact stopped descent, then a genuine fresh recovery. A mark belongs to
the consumed ladder cycle, not to the unused reservoir. -/
namespace C186AP
open Classical Finset C186F C186B C186L C186AJ C186AO
noncomputable section
variable {A : Type*}

def cycleMark (u : A→ℝ) (s H : ℝ) (T : ℕ) (p : List A) : Prop :=
  bottom u H p ∧ p.length≤T ∧
    ∃ j : ℕ,0<j ∧ j<p.length ∧ s≤total u (p.take j)

theorem mark_after_stopped_recovery (u : A→ℝ) {s H U : ℝ} (s0 : 0<s) (H0 : 0<H)
    (U0 : 0≤U) (ub : ∀x,u x≤U) {n m : ℕ} (w : List A)
    (fell : hitHigh u s H w)
    (early : (stopped (exit u s H) w).length≤n)
    (rec : total u ((stopAt (exit u s H) [] w).2.take m)≤ -(s+U+H)) :
    cycleMark u s H (n+m) (stopped (bottom u H) w) := by
  let p := stopped (exit u s H) w
  let q := (stopAt (exit u s H) [] w).2
  let v := p++q.take m
  let e := stopped (bottom u H) v
  have split : p++q=w := by
    simpa [p,q,stopped] using stopAt_split (exit u s H) [] w
  have e1 : bottom u H v := by
    unfold bottom
    dsimp only [v]
    rw [total_append]
    linarith only [stopped_overshoot u s H U s0.le U0 ub w,rec]
  have e2 : bottom u H e := stopped_hit_of_terminal (bottom u H) v e1
  have ext : v++q.drop m=w := by simp [v,List.append_assoc,split]
  have out : stopped (bottom u H) w=e := by
    rw [←ext]
    exact stopped_append_hit _ v _ e2
  rw [out]
  refine ⟨e2,(stopped_le _ _).trans ?_,?_⟩
  · simp only [v,List.length_append]
    have := List.length_take_le m q
    exact Nat.add_le_add early this
  · have pn : 0<p.length := by
      by_contra! h
      have z : p=[] := List.length_eq_zero_iff.mp (by omega)
      change s≤total u p at fell
      rw [z] at fell
      simp only [total,List.map_nil,List.sum_nil] at fell
      linarith only [fell,s0]
    have eq : e=v.take e.length := stopped_take _ _
    have later : p.length<e.length := by
      by_contra! no
      have small : e=p.take e.length :=
        eq.trans (List.take_append_of_le_length no)
      have elow : total u (p.take e.length)≤ -H := by
        simpa only [bottom,←small] using e2
      obtain eqLen|lt := no.eq_or_lt
      · rw [eqLen,List.take_length] at elow
        change s≤total u p at fell
        linarith only [elow,fell,H0,s0]
      · have eh := stopAt_earlier (exit u s H) [] w e.length (by simp)
          (show e.length<p.length from lt)
        exact eh (Or.inr elow)
    refine ⟨p.length,pn,later,?_⟩
    have ep : e.take p.length=p := by
      have h := congrArg (List.take p.length) eq
      simpa only [List.take_take,min_eq_left later.le,v,List.take_left] using h
    rw [ep]
    exact fell

variable [Fintype A]

/-- Integrate recovery from the actual high exit, not from a deterministic
approximation to the exit time. The continuation is still untilted. -/
theorem completed_cycle_law {P u : A→ℝ} {s H U : ℝ} (lp : law P)
    (s0 : 0<s) (H0 : 0<H) (U0 : 0≤U) (ub : ∀x,u x≤U) {n m B : ℕ}
    (fit : n+m≤B) :
    mass P n (hitHigh u s H) * pRight P u m (s+U+H) ≤
      mass P B (fun w=>cycleMark u s H (n+m) (stopped (bottom u H) w)) := by
  let G := exit u s H
  let W := fun p : List A=> p.length≤n ∧ s≤total u p
  let Z := fun z : List A=>total u (z.take m)≤ -(s+U+H)
  let F := fun p z=>if W p ∧ Z z then (1:ℝ) else 0
  have fresh := stopped_restart lp G B [] F
  have mono := iid_mono P lp.1 B
    (fun w=>F (stopAt G [] w).1 (stopAt G [] w).2)
    (fun w=>if cycleMark u s H (n+m) (stopped (bottom u H) w) then (1:ℝ) else 0)
    (by
      intro w _
      by_cases hh : W (stopAt G [] w).1 ∧ Z (stopAt G [] w).2
      · have h := mark_after_stopped_recovery u s0 H0 U0 ub w hh.1.2 hh.1.1 hh.2
        simp only [F,ite_eq_left hh,ite_eq_left h,le_refl]
      · simp only [F,ite_eq_right hh]
        split <;> norm_num)
  rw [fresh] at mono
  have cond : (iid P B fun w=>iid P (stopAt G [] w).2.length (F (stopAt G [] w).1))=
      iid P B (fun w=>pRight P u m (s+U+H)*(if W (stopped G w) then (1:ℝ) else 0)) := by
    apply iid_congr P lp B
    intro w hw
    let p := stopped G w
    let q := (stopAt G [] w).2
    change iid P q.length (F p)=pRight P u m (s+U+H)*(if W p then (1:ℝ) else 0)
    by_cases wh : W p
    · have plen : p.length≤n := wh.1
      have eq := congrArg List.length (stopAt_split G [] w)
      simp only [List.length_append,List.nil_append,hw] at eq
      change p.length+q.length=B at eq
      have fits : m≤q.length := by omega
      simpa only [F,wh,true_and,Z,pRight,mass,ite_true,mul_one] using
        (iid_prefix lp fits (fun v=>if total u v≤ -(s+U+H) then (1:ℝ) else 0))
    · simpa only [F,wh,false_and,ite_false,mul_zero] using iid_const P lp.2 q.length 0
  rw [cond,iid_smul] at mono
  have hreach : mass P n (hitHigh u s H)≤mass P B (fun w=>W (stopped G w)) := by
    unfold mass
    rw [←iid_prefix lp (show n≤B by omega) (fun w=>if hitHigh u s H w then (1:ℝ) else 0)]
    apply iid_mono P lp.1 B
    intro w _
    by_cases high : hitHigh u s H (w.take n)
    · have eq : stopped G w=stopped G (w.take n) := by
        have use := stopped_append_hit G (w.take n) (w.drop n) (show G (stopped G (w.take n)) from Or.inl high)
        rwa [List.take_append_drop] at use
      have e : W (stopped G w) := by
        rw [eq]
        exact ⟨(stopped_le _ _).trans (List.length_take_le n w),high⟩
      simp only [ite_eq_left high,ite_eq_left e,le_refl]
    · rw [ite_eq_right high]; split <;> norm_num
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left hreach (mass_unit lp _ _).1).trans mono

/-- The guard and both inequalities use the literal list of received bits. -/
def completedList (a b s : ℝ) (w : List Bool) : Prop :=
  ∃ l j r : ℕ,0<l ∧ l≤j ∧ j<r ∧ r+1<w.length ∧
    s≤total (gain a b) ((w.drop l).take (j+1-l)) ∧
    total (gain a b) ((w.drop (j+1)).take (r-j))≤-s

theorem completed_list_exact (a b s : ℝ) {B : ℕ} (x : Fin B→Bool) :
    completedList a b s (List.ofFn x) ↔ Completed a b s x := by
  unfold completedList Completed
  simp only [List.length_ofFn,gain_list,←List.map_drop,←List.map_take,total]

/-- One completed, properly guarded stopped cycle inside the original
box. Neither its fall endpoint nor its recovery endpoint is preselected. -/
theorem stopped_mark_is_completed {a b s H : ℝ} (H0 : 0≤H)
    {T L : ℕ} (w : List Bool) (guard : 0<L) (fits : L+T<w.length)
    (z : List Bool) (hz : ∃ tail,w=w.take L++z++tail)
    (h : cycleMark (gain a b) s H T z) :
    completedList a b s w := by
  obtain ⟨bottomHit,tm,j,j0,jl,topHit⟩ := h
  obtain ⟨tail,form⟩ := hz
  have lN : L≤w.length := by omega
  have prefer : (w.take L).length=L := by simp [Nat.min_eq_left lN]
  let q := L+j-1
  let r := L+z.length-1
  refine ⟨L,q,r,guard,by dsimp [q];omega,by dsimp [q,r];omega,
    by dsimp [r];omega,?_⟩
  have aa : q+1-L=j := by dsimp [q];omega
  have ab : q+1=L+j := by dsimp [q];omega
  have ac : r-q=z.length-j := by dsimp [q,r];omega
  rw [aa,ab,ac]
  have shift : w.drop L=z++tail := by
    have eq := congrArg (List.drop L) form
    have d := congrArg (fun k=>(w.take L++(z++tail)).drop k) prefer.symm
    rw [List.drop_append_length] at d
    rw [List.append_assoc] at eq
    exact eq.trans d
  rw [shift,List.take_append_of_le_length jl.le,←List.drop_drop,shift]
  have tailpart : ((z++tail).drop j).take (z.length-j)=z.drop j := by
    rw [List.drop_append_of_le_length jl.le,←List.length_drop,List.take_left]
  rw [tailpart]
  refine ⟨topHit,?_⟩
  have add := total_append (gain a b) (z.take j) (z.drop j)
  rw [List.take_append_drop] at add
  unfold bottom at bottomHit
  linarith only [add,bottomHit,topHit,H0]

end
end C186AP
