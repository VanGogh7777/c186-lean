module
public import C186Intensity.Walk

@[expose] public section

/-! A band visited more than k times must be revisited at least k
steps after its first visit. The discounted inhomogeneous suffix
bounds that long return; no homogeneous restart is used. -/
namespace C186Intensity
open Classical Finset C186F
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

def visits (g : Bool→ℝ) (H : ℝ→Prop) [DecidablePred H] (s : ℝ) (xs : List Bool) : ℕ :=
  ((trace g s xs).filter H).length

theorem long_visit (g : Bool→ℝ) (H : ℝ→Prop) [DecidablePred H]
    (s : ℝ) {xs : List Bool} {k : ℕ} (hk : k<visits g H s xs) :
    ∃ j, k≤j ∧ j≤xs.length ∧ H (s+prefixGain g xs j) := by
  by_contra! none
  let l := trace g s xs
  have emp : ((l.drop k).filter H)=[] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro z hz
    obtain ⟨hm,hy⟩ := List.mem_filter.mp hz
    obtain ⟨j,hj,he⟩ := List.mem_iff_getElem.mp hm
    have hx : k+j<l.length := by rw [List.length_drop] at hj; omega
    have ho : k+j≤xs.length := by unfold l at hx; rw [trace_length] at hx; omega
    have hg : z=s+prefixGain g xs (k+j) := by
      rw [←he,List.getElem_drop,trace_at]
    rw [hg] at hy
    exact none (k+j) (by omega) ho (of_decide_eq_true hy)
  have m : visits g H s xs≤k := by
    change (l.filter H).length≤k
    rw [←List.take_append_drop k l,List.filter_append,emp,List.append_nil]
    exact (List.length_filter_le ..).trans (by rw [List.length_take]; exact min_le_left ..)
  omega

private theorem geo_tail {q : ℝ} (q0 : 0≤q) (q1 : q<1) (k n : ℕ) :
    (∑ j∈Ico k (n+1),q^j)≤q^k/(1-q) := by
  rw [Finset.sum_Ico_eq_sum_range]
  simp_rw [pow_add,←mul_sum]
  rw [div_eq_mul_inv]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg q0 _)
  rw [geom_sum_eq q1.ne]
  have h : (q^(n+1-k)-1)/(q-1)=(1-q^(n+1-k))/(1-q) := by
    rw [show q^(n+1-k)-1=-(1-q^(n+1-k)) by ring,show q-1=-(1-q) by ring,neg_div_neg_eq]
  rw [h,inv_eq_one_div]
  exact div_le_div_of_nonneg_right (by linarith [pow_nonneg q0 (n+1-k)]) (by linarith)

theorem returns_from_in_band (p : Tape) (lp : ∀ i,law (p i)) (g : Bool→ℝ)
    (H : ℝ→Prop) [DecidablePred H] {a W σ q : ℝ} (σ0 : 0≤σ)
    (q0 : 0≤q) (q1 : q<1) (disc : ∀ i,mg p g σ i≤q)
    (bounds : ∀ v,H v→a≤v ∧ v≤a+W)
    (i n k : ℕ) {s : ℝ} (start : H s) :
    draw p i n (fun xs=>indicator (k<visits g H s xs))≤
      Real.exp (σ*W)*(q^k/(1-q)) := by
  let G := fun xs : List Bool=>∑ j∈Ico k (n+1), Real.exp (σ*prefixGain g xs j)
  have base : draw p i n G≤q^k/(1-q) := by
    unfold G
    rw [draw_sum]
    apply le_trans _ (geo_tail q0 q1 k n)
    apply sum_le_sum
    intro j hj
    have jn : j≤n := Nat.lt_succ_iff.mp (mem_Ico.mp hj).2
    rw [moment_exact p lp g σ i n jn]
    calc
      _ ≤ ∏ _v∈range j,q := by
        apply Finset.prod_le_prod₀
        · intro v _
          unfold mg; exact sum_nonneg fun b _=>mul_nonneg ((lp (i+v)).1 b) (Real.exp_pos _).le
        · exact fun v _=>disc (i+v)
      _ = _ := by simp
  apply (draw_mono p lp i n (g:=fun xs=>Real.exp (σ*W)*G xs) (fun xs hx=>?_)).trans
    (by rw [draw_mul]; exact mul_le_mul_of_nonneg_left base (Real.exp_pos _).le)
  unfold indicator
  split_ifs with h
  · obtain ⟨j,jk,jn,jh⟩ := long_visit g H s h
    have r : -W≤prefixGain g xs j := by linarith [(bounds s start).2,(bounds _ jh).1]
    have mem : j∈Ico k (n+1) := mem_Ico.mpr ⟨jk,by omega⟩
    have less : Real.exp (σ*prefixGain g xs j)≤G xs :=
      single_le_sum (f:=fun j=>Real.exp (σ*prefixGain g xs j)) (fun _ _ => (Real.exp_pos _).le) mem
    calc
      1 ≤ Real.exp (σ*(W+prefixGain g xs j)) :=
        Real.one_le_exp_iff.mpr (mul_nonneg σ0 (by linarith))
      _ = Real.exp (σ*W)*Real.exp (σ*prefixGain g xs j) := by rw [mul_add,Real.exp_add]
      _ ≤ _ := mul_le_mul_of_nonneg_left less (Real.exp_pos _).le
  · have g0 : 0≤G xs := sum_nonneg fun _ _ => (Real.exp_pos _).le
    positivity

theorem returns_visit_bound (p : Tape) (lp : ∀ i,law (p i)) (g : Bool→ℝ)
    (H : ℝ→Prop) [DecidablePred H] {a W σ q : ℝ} (σ0 : 0≤σ)
    (q0 : 0≤q) (q1 : q<1) (disc : ∀ i,mg p g σ i≤q)
    (bounds : ∀ v,H v→a≤v ∧ v≤a+W)
    (i n k : ℕ) (s : ℝ) :
    draw p i n (fun xs=>indicator (k<visits g H s xs))≤
      (Real.exp (σ*W)*(q^k/(1-q)))*hitProb p g H i n s := by
  induction n generalizing i s with
  | zero =>
    by_cases h : H s
    · rw [hitProb,ite_eq_left h,mul_one]
      exact returns_from_in_band p lp g H σ0 q0 q1 disc bounds i 0 k h
    · simp [draw,visits,trace,h,hitProb,indicator]
  | succ n ih =>
    by_cases h : H s
    · rw [hitProb,ite_eq_left h,mul_one]
      exact returns_from_in_band p lp g H σ0 q0 q1 disc bounds i _ k h
    · rw [hitProb,ite_eq_right h,draw,mul_sum]
      apply sum_le_sum
      intro b _
      rw [mul_left_comm]
      apply mul_le_mul_of_nonneg_left _ ((lp i).1 b)
      apply le_trans _ (ih (i+1) (s+g b))
      apply le_of_eq (draw_congr p (i+1) n (fun xs _=>?_))
      simp [visits,trace,h]

theorem band_visit_root (p : Tape) (lp : ∀ i,law (p i)) (g : Bool→ℝ)
    (H : ℝ→Prop) [DecidablePred H] {a W σ q r : ℝ}
    (σ0 : 0≤σ) (q0 : 0≤q) (q1 : q<1) (r0 : 0≤r)
    (disc : ∀ i,mg p g σ i≤q)
    (bounds : ∀ v,H v→a≤v ∧ v≤a+W)
    (i n k : ℕ) (s M : ℝ)
    (D : ∀ j≤n,(∏ b∈range j,mg p g r (i+b))≤M) :
    draw p i n (fun xs=>indicator (k<visits g H s xs))≤
       (Real.exp (σ*W)/(1-q))*q^k*M*Real.exp (r*(s-a)) := by
  let c := Real.exp (σ*W)*(q^k/(1-q))
  have c0 : 0≤c := by
    have : 0<1-q := by linarith
    unfold c
    positivity
  calc
    _ ≤ c * hitProb p g H i n s :=
      returns_visit_bound p lp g H σ0 q0 q1 disc bounds i n k s
    _ ≤ c*(M*Real.exp (r*(s-a))) :=
      mul_le_mul_of_nonneg_left (hit_root p lp g H r0 (fun v h=>(bounds v h).1) i n s M D) c0
    _ = _ := by unfold c;ring

end
end C186Intensity
