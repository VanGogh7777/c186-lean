module
public import C186L.ExpectedLower
public import C186L.Thermal

@[expose] public section

/-! Literal prefix scanning under the native finite product. The suffix
identity and stopped likelihood do not condition on a non-stopping event. -/
namespace C186AP
open Classical Finset C186F C186B C186L
noncomputable section
variable {A : Type*}

def stopAt (H : List A→Prop) [DecidablePred H] (seen : List A) : List A→List A×List A
  | [] => (seen,[])
  | x::xs => if H seen then (seen,x::xs) else stopAt H (seen++[x]) xs

def stopped (H : List A→Prop) [DecidablePred H] (xs : List A) : List A :=
  (stopAt H [] xs).1

theorem stopAt_split (H : List A→Prop) [DecidablePred H] (seen xs : List A) :
    (stopAt H seen xs).1++(stopAt H seen xs).2=seen++xs := by
  induction xs generalizing seen with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : H seen
    · simp [stopAt,h]
    · simpa [stopAt,h,List.append_assoc] using ih (seen++[x])

theorem stopAt_min (H : List A→Prop) [DecidablePred H] (seen xs : List A) :
    seen.length≤(stopAt H seen xs).1.length := by
  induction xs generalizing seen with
  | nil => exact le_rfl
  | cons x xs ih =>
    by_cases h : H seen
    · simp [stopAt,h]
    · rw [stopAt,ite_eq_right h]
      exact (show seen.length≤(seen++[x]).length by simp).trans (ih _)

theorem stopAt_earlier (H : List A→Prop) [DecidablePred H] (seen xs : List A) (j : ℕ)
    (lo : seen.length≤j) (hi : j<(stopAt H seen xs).1.length) :
    ¬H (((stopAt H seen xs).1).take j) := by
  induction xs generalizing seen with
  | nil => change j<seen.length at hi; omega
  | cons x xs ih =>
    by_cases h : H seen
    · simp [stopAt,h] at hi; omega
    · rw [stopAt,ite_eq_right h] at hi ⊢
      by_cases e : seen.length=j
      · subst j
        have e : ((stopAt H (seen++[x]) xs).1).take seen.length=seen := by
          have ex := stopAt_split H (seen++[x]) xs
          have sz := stopAt_min H (seen++[x]) xs
          rw [←List.take_append_of_le_length (l₂:=(stopAt H (seen++[x]) xs).2)
            (show seen.length≤(stopAt H (seen++[x]) xs).1.length by simp only [List.length_append,List.length_singleton] at sz;omega),
            ex,List.append_assoc,List.take_left]
        exact e.symm ▸ h
      · exact ih _ (by simp; omega) hi

theorem stopAt_is_hit (H : List A→Prop) [DecidablePred H] (seen xs : List A)
    (more : (stopAt H seen xs).2≠[]) : H (stopAt H seen xs).1 := by
  induction xs generalizing seen with
  | nil => exact False.elim (more rfl)
  | cons x xs ih =>
    by_cases h : H seen
    · simp [stopAt,h]
    · simp only [stopAt,ite_eq_right h] at more ⊢
      exact ih _ more

theorem stopped_take (H : List A→Prop) [DecidablePred H] (xs : List A) :
    stopped H xs=xs.take (stopped H xs).length := by
  let z := stopAt H [] xs
  have e : z.1++z.2=xs := by simpa [z] using stopAt_split H [] xs
  change z.1=xs.take z.1.length
  exact (show (z.1++z.2).take z.1.length=z.1 from List.take_left).symm.trans (congrArg (List.take z.1.length) e)

theorem stopped_le (H : List A→Prop) [DecidablePred H] (xs : List A) :
    (stopped H xs).length≤xs.length := by
  have q := congrArg List.length (stopAt_split H [] xs)
  simp only [List.length_append,List.length_nil,zero_add] at q
  unfold stopped
  omega

theorem stopped_hit_of_terminal (H : List A→Prop) [DecidablePred H] (xs : List A)
    (h : H xs) : H (stopped H xs) := by
  by_cases e : (stopAt H [] xs).2=[]
  · have q := stopAt_split H [] xs
    simp only [e,List.append_nil,List.nil_append] at q
    simpa [stopped,q] using h
  · exact stopAt_is_hit H [] xs e

theorem stopAt_append_hit (H : List A→Prop) [DecidablePred H] (seen xs ys : List A)
    (hit : H (stopAt H seen xs).1) :
    (stopAt H seen (xs++ys)).1=(stopAt H seen xs).1 := by
  induction xs generalizing seen with
  | nil =>
    have h : H seen := hit
    cases ys <;> simp [stopAt,h]
  | cons x xs ih =>
    by_cases h : H seen
    · simp [stopAt,h]
    · simp only [List.cons_append,stopAt,ite_eq_right h] at hit ⊢
      exact ih _ hit

theorem stopped_append_hit (H : List A→Prop) [DecidablePred H] (xs ys : List A)
    (hit : H (stopped H xs)) : stopped H (xs++ys)=stopped H xs :=
  stopAt_append_hit H [] xs ys hit

theorem stopped_nonempty (H : List A→Prop) [DecidablePred H] (xs : List A)
    (h₀ : ¬H []) (hn : xs≠[]) : stopped H xs≠[] := by
  cases xs with
  | nil => exact False.elim (hn rfl)
  | cons x xs =>
    have z := stopAt_min H [x] xs
    have c : 1≤(stopped H (x::xs)).length := by
      simpa only [stopped,stopAt,ite_eq_right h₀,List.nil_append,List.length_singleton] using z
    exact fun hz=>by simp [hz] at c

variable [Fintype A]

theorem iid_prefix {P : A→ℝ} (hp : law P) {m n : ℕ} (h : m≤n) (F : List A→ℝ) :
    iid P n (fun w=>F (w.take m))=iid P m F := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [iid_append]
  apply iid_congr P hp m
  intro pre ep
  rw [←iid_const P hp.2 k (F pre)]
  apply iid_congr P hp k
  intro tail _
  rw [←ep,List.take_left]

/-- Integrate the suffix after literal prefix stopping using its exact
remaining iid length. This is the finite-word strong restart equality. -/
theorem stopped_restart {P : A→ℝ} (hp : law P) (H : List A→Prop) [DecidablePred H]
    (n : ℕ) (seen : List A) (F : List A→List A→ℝ) :
    iid P n (fun w=>F (stopAt H seen w).1 (stopAt H seen w).2)=
      iid P n (fun w=>iid P (stopAt H seen w).2.length (F (stopAt H seen w).1)) := by
  induction n generalizing seen with
  | zero => rfl
  | succ n ih =>
    by_cases hs : H seen
    · have read (w : List A) (hw : w.length=n+1) : stopAt H seen w=(seen,w) := by
        cases w with
        | nil => simp at hw
        | cons x xs => simp [stopAt,hs]
      calc
        _ = iid P (n+1) (F seen) := iid_congr P hp _ _ _ (fun w hw=>by rw [read w hw])
        _ = iid P (n+1) (fun _=>iid P (n+1) (F seen)) := (iid_const P hp.2 _ _).symm
        _ = _ := iid_congr P hp _ _ _ (fun w hw=>by rw [read w hw,hw])
    · simp only [iid,stopAt,ite_eq_right hs,ih]

/-- Replacing the discarded suffix by a fresh independent reservoir and
taking the original horizon preserves the native word law exactly. -/
theorem stopped_fill {P : A→ℝ} (hp : law P) (H : List A→Prop) [DecidablePred H]
    (n : ℕ) (F : List A→ℝ) :
    iid P n (fun w=>iid P n (fun z=>F (((stopped H w)++z).take n)))=iid P n F := by
  let G (pre z : List A) := F (pre++z)
  have right := stopped_restart hp H n [] G
  have e (w : List A) : G (stopAt H [] w).1 (stopAt H [] w).2=F w := by
    unfold G; rw [stopAt_split,List.nil_append]
  simp_rw [e] at right
  rw [right]
  apply iid_congr P hp n
  intro w len
  let p := stopped H w
  have h : p.length≤n := len ▸ stopped_le H w
  have k : (stopAt H [] w).2.length=n-p.length := by
    have q := congrArg List.length (stopAt_split H [] w)
    simp only [List.length_append,List.nil_append,len] at q
    change p.length+(stopAt H [] w).2.length=n at q
    omega
  change (iid P n fun z=>F ((p++z).take n))=iid P (stopAt H [] w).2.length (G p)
  rw [k,←iid_prefix hp (Nat.sub_le n p.length) (G p)]
  apply iid_congr P hp n
  intro z _
  change F ((p++z).take n)=F (p++z.take (n-p.length))
  rw [List.take_append,List.take_of_length_le h]

omit [Fintype A] in
theorem total_append (u : A→ℝ) (p q : List A) : total u (p++q)=total u p+total u q := by
  simp [total,List.sum_append]

/-- Undo the tilt at the actual first exit (or the deterministic censoring
horizon), never at the end of the unused suffix. -/
theorem stopped_likelihood {P : A→ℝ} {u : A→ℝ} {z : ℝ}
    (lp : law P) (lq : law (tilt P u z)) (H : List A→Prop) [DecidablePred H]
    (n : ℕ) (seen : List A) (F : List A→ℝ) :
    iid P n (fun w=>F (stopAt H seen w).1)=
      iid (tilt P u z) n (fun w=>
        Real.exp (-(total u (stopAt H seen w).1-total u seen)*z)*F (stopAt H seen w).1) := by
  induction n generalizing seen with
  | zero => simp [iid,stopAt]
  | succ n ih =>
    by_cases h : H seen
    · simp only [iid,stopAt,ite_eq_left h,sub_self,neg_zero,zero_mul,Real.exp_zero,one_mul]
      simp only [iid_const _ lp.2, iid_const _ lq.2,←sum_mul,lp.2,lq.2,one_mul]
    · simp only [iid,stopAt,ite_eq_right h]
      apply sum_congr rfl
      intro x _
      rw [ih (seen++[x])]
      let Q := tilt P u z
      have e (w : List A) :
          Real.exp (-(total u (stopAt H (seen++[x]) w).1-total u seen)*z)=
            Real.exp (-(u x*z))*Real.exp (-(total u (stopAt H (seen++[x]) w).1-total u (seen++[x]))*z) := by
        rw [←Real.exp_add,total_append u seen [x]]
        simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
        congr 1; ring
      simp_rw [e,mul_assoc]
      rw [iid_smul]
      rw [tilt,←mul_assoc (P x * Real.exp (u x*z)),mul_assoc (P x),
        ←Real.exp_add,add_neg_cancel,Real.exp_zero,mul_one]

theorem bounded_stop_centered {P u : A→ℝ} (hp : law P) (mean0 : mean P u=0)
    (H : List A→Prop) [DecidablePred H] (n : ℕ) (seen : List A) :
    iid P n (fun w=>total u (stopAt H seen w).1)=total u seen := by
  induction n generalizing seen with
  | zero => rfl
  | succ n ih =>
    by_cases h : H seen
    · simp only [iid,stopAt,ite_eq_left h,iid_const _ hp.2,←sum_mul,hp.2,one_mul]
    · simp only [iid,stopAt,ite_eq_right h,ih,total_append]
      have e (x : A) : total u [x]=u x := by simp [total]
      simp only [e,mul_add,sum_add_distrib,←sum_mul,hp.2,one_mul]
      change total u seen+mean P u=total u seen
      rw [mean0,add_zero]

/-- Exact bounded Wald identity for the consumed steps, including the
censoring branch. -/
theorem bounded_wald {P u : A→ℝ} (hp : law P)
    (H : List A→Prop) [DecidablePred H] (n : ℕ) :
    iid P n (fun w=>total u (stopped H w))=
      mean P u*iid P n (fun w=>((stopped H w).length:ℝ)) := by
  let m := mean P u
  have hz : mean P (fun x=>u x-m)=0 := by
    unfold mean
    simp only [mul_sub,sum_sub_distrib,←sum_mul,hp.2,one_mul]
    exact sub_self _
  have s := bounded_stop_centered hp hz H n []
  change iid P n (fun w=>total (fun x=>u x-m) (stopped H w))=0 at s
  simp only [total_center] at s
  change (iid P n fun w=>total u (stopped H w)-((stopped H w).length:ℝ)*m)=0 at s
  have e (w : List A) : total u (stopped H w)-((stopped H w).length:ℝ)*m=
      total u (stopped H w)+(-m)*((stopped H w).length:ℝ) := by ring
  simp_rw [e] at s
  rw [iid_add,iid_smul] at s
  dsimp only [m] at s
  linarith only [s]

end
end C186AP
