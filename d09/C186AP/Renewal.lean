module
public import C186AP.Stopping
public import C186Q.Product

@[expose] public section

/-! Sample independently only the reservoirs; their stopped prefixes are
glued, with exact equality in law to the original finite observed word.
A first-mark reward preserves the factor B without a second-moment
approximation or a hypothesis on independent overlapping starts. -/
namespace C186AP
open Classical Finset C186B C186F C186L
noncomputable section
variable {A : Type*}

def reward (M : A→Prop) [DecidablePred M] (D : A→ℝ) (R : ℝ) : List A→ℝ
  | [] => 0
  | x::xs => if M x then R else reward M D (R-D x) xs

theorem reward_group (M : A→Prop) [DecidablePred M] (D : A→ℝ)
    (R : ℝ) (w : List A) (win : 0<reward M D R w) :
    ∃ past x later,w=past++x::later ∧ M x ∧ total D past<R := by
  induction w generalizing R with
  | nil => simp [reward] at win
  | cons x xs ih =>
    by_cases h : M x
    · exact ⟨[],x,xs,rfl,h,by simpa [reward,h,total] using win⟩
    · rw [reward,ite_eq_right h] at win
      obtain ⟨past,y,later,e,hy,sh⟩ := ih _ win
      refine ⟨x::past,y,later,by rw [e];rfl,hy,?_⟩
      change D x+total D past<R
      linarith only [sh]

theorem reward_cap (M : A→Prop) [DecidablePred M] (D : A→ℝ)
    (nn : ∀ a,0≤D a) (R : ℝ) (w : List A) :
    reward M D R w≤max R 0 := by
  induction w generalizing R with
  | nil => exact le_max_right _ _
  | cons x xs ih =>
    by_cases h : M x
    · rw [reward,ite_eq_left h]; exact le_max_left _ _
    · rw [reward,ite_eq_right h]
      exact (ih _).trans (max_le_max (sub_le_self _ (nn x)) le_rfl)

variable [Fintype A]

def markProb (P : A→ℝ) (M : A→Prop) [DecidablePred M] :=
  ∑ x,P x*(if M x then (1:ℝ) else 0)

def multi (p : ℝ) (k : ℕ) : ℝ := 1-(1-p)^k

theorem mark_unit {P : A→ℝ} (lp : law P) (M : A→Prop) [DecidablePred M] :
    0≤markProb P M ∧ markProb P M≤1 := by
  unfold markProb
  constructor
  · exact sum_nonneg (fun x _=>mul_nonneg (lp.1 x) (by split <;> norm_num))
  · calc
      _ ≤ ∑ x,P x*1 := sum_le_sum (fun x _=>mul_le_mul_of_nonneg_left (by split <;> norm_num) (lp.1 x))
      _ = _ := by simp [lp.2]

theorem multi_step (p : ℝ) (k : ℕ) : multi p (k+1)=p+(1-p)*multi p k := by
  unfold multi; rw [pow_succ]; ring

theorem multi_pos {p : ℝ} (p0 : 0≤p) (p1 : p≤1) (k : ℕ) : 0≤multi p k := by
  induction k with
  | zero => simp [multi]
  | succ k ih => rw [multi_step]; exact add_nonneg p0 (mul_nonneg (sub_nonneg.mpr p1) ih)

theorem multi_mono_idx {p : ℝ} (p0 : 0≤p) (p1 : p≤1) (k : ℕ) :
    multi p k≤multi p (k+1) := by
  unfold multi
  rw [pow_succ]
  have h := mul_le_mul_of_nonneg_left (show 1-p≤1 by linarith) (pow_nonneg (sub_nonneg.mpr p1) k)
  linarith only [h]

/-- Finite renewal amplification via a signed payoff for the first marked
cycle. A late first mark has a nonpositive payoff. -/
theorem reward_lower {P : A→ℝ} (lp : law P) (M : A→Prop) [DecidablePred M]
    (D : A→ℝ) (d0 : ∀x,0≤D x) {E : ℝ} (E0 : 0≤E) (meanB : mean P D≤E)
    (k : ℕ) (R : ℝ) :
    (R-(k:ℝ)*E)*multi (markProb P M) k≤ iid P k (reward M D R) := by
  let p := markProb P M
  obtain ⟨p0,p1⟩ := mark_unit lp M
  induction k generalizing R with
  | zero => simp [iid,reward,multi]
  | succ k ih =>
    let z := multi p k
    have z0 := multi_pos p0 p1 k
    have zm := multi_mono_idx p0 p1 k
    have h1 : (∑ x,P x*(if M x then (0:ℝ) else 1))=1-p := by
      have e (x : A) : P x*(if M x then (0:ℝ) else 1)=P x-P x*(if M x then 1 else 0) := by
        split_ifs <;> ring
      simp only [e,sum_sub_distrib,lp.2,p,markProb]
    have h2 : (∑ x,P x*(if M x then (0:ℝ) else D x))≤E := by
      apply le_trans _ meanB
      unfold mean
      exact sum_le_sum (fun x _=>mul_le_mul_of_nonneg_left (by split; exact d0 x; exact le_rfl) (lp.1 x))
    have hm : (∑ x,P x*(if M x then R else (R-D x-(k:ℝ)*E)*z))≤
        iid P (k+1) (reward M D R) := by
      rw [iid]
      apply sum_le_sum
      intro x _
      apply mul_le_mul_of_nonneg_left _ (lp.1 x)
      by_cases hx : M x
      · simp only [reward,ite_eq_left hx,iid_const P lp.2,le_refl]
      · simp only [reward,ite_eq_right hx]
        exact ih (R-D x)
    apply le_trans _ hm
    have e (x : A) : P x*(if M x then R else (R-D x-(k:ℝ)*E)*z)=
        P x*(if M x then (1:ℝ) else 0)*R+
          P x*(if M x then (0:ℝ) else 1)*((R-(k:ℝ)*E)*z)-
          P x*(if M x then (0:ℝ) else D x)*z := by split_ifs <;> ring
    simp only [e,sum_sub_distrib,sum_add_distrib,←sum_mul,h1]
    change (R-((k+1:ℕ):ℝ)*E)*multi p (k+1)≤
      p*R+(1-p)*((R-(k:ℝ)*E)*z)-(∑ x,P x*(if M x then 0 else D x))*z
    have hv := mul_le_mul_of_nonneg_right h2 z0
    have hv₂ := mul_le_mul_of_nonneg_right (show 1-p≤1 by linarith) (by positivity : 0≤(k:ℝ)*E*z)
    have hv₃ := mul_le_mul_of_nonneg_left zm (by positivity : 0≤((k+1:ℕ):ℝ)*E)
    rw [Nat.cast_succ]
    rw [multi_step p k]
    rw [multi_step p k,Nat.cast_succ] at hv₃
    change (∑ x,P x*(if M x then 0 else D x))*z≤E*z at hv
    nlinarith only [hv,hv₂,hv₃]

theorem box_law {P : A→ℝ} (lp : law P) (n : ℕ) :
    law (fun w : Fin n→A=>∏i,P (w i)) := by
  refine ⟨fun w=>prod_nonneg (fun i _=>lp.1 (w i)),?_⟩
  have h := C186Q.iid_vector P n (fun _=>1)
  simpa only [iid_const P lp.2,mul_one] using h.symm

def glue {n : ℕ} (H : List A→Prop) [DecidablePred H]
    (w : List (Fin n→A)) (z : List A) : List A :=
  (((w.map fun v=>stopped H (List.ofFn v)).flatten)++z).take n

/-- Independent reservoirs and literal stopping give exactly, not
approximately, the original finite iid box law. -/
theorem glue_iid {P : A→ℝ} (lp : law P) (H : List A→Prop) [DecidablePred H]
    (n k : ℕ) (F : List A→ℝ) :
    iid (fun v : Fin n→A=>∏i,P (v i)) k
      (fun w=>iid P n (fun z=>F (glue H w z)))=iid P n F := by
  let p := fun v : Fin n→A=>∏i,P (v i)
  induction k generalizing F with
  | zero =>
    simp only [iid,glue,List.map_nil,List.flatten_nil,List.nil_append]
    exact iid_prefix lp le_rfl F
  | succ k ih =>
    rw [iid]
    have joinIH (v : Fin n→A) :
        iid p k (fun w=>iid P n (fun z=>F (glue H (v::w) z)))=
          iid P n (fun z=>F (((stopped H (List.ofFn v))++z).take n)) := by
      rw [←ih (fun z=>F (((stopped H (List.ofFn v))++z).take n))]
      apply iid_congr p (box_law lp n) k; intro w _
      apply iid_congr P lp n; intro z _
      unfold glue
      simp only [List.map_cons,List.flatten_cons,List.append_assoc]
      let a := stopped H (List.ofFn v)
      let b := (List.map (fun v=>stopped H (List.ofFn v)) w).flatten++z
      change F ((a++b).take n)=F ((a++b.take n).take n)
      congr 1
      calc
        _ = a.take n++b.take (n-a.length) := List.take_append
        _ = _ := by
          have r : (a++b.take n).take n=a.take n++(b.take n).take (n-a.length) := List.take_append
          rw [r,List.take_take,min_eq_left (Nat.sub_le ..)]
    change (∑v,p v*iid p k (fun w=>iid P n (fun z=>F (glue H (v::w) z))))=_
    simp_rw [joinIH]
    rw [←C186Q.iid_vector P n (fun w=>iid P n (fun z=>F (((stopped H w)++z).take n)))]
    exact stopped_fill lp H n F

end
end C186AP
