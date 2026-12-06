module
public import C186AP.Renewal
public import C186AP.Recovery

@[expose] public section

/-! The marked renewal experiment is coupled by equality to the literal
received box, including both guards. -/
namespace C186AP
open Classical Finset C186B C186F C186L C186AJ C186AO
noncomputable section

theorem actual_trial_word {γ a b s : ℝ} (B : ℕ) :
    trialProb γ a b s B=mass (weight γ false) B (completedList a b s) := by
  unfold mass trialProb C186AL.event C186AK.kernel
  rw [C186Q.iid_vector]
  apply sum_congr rfl
  intro x _
  change (∏ i,weight γ false (x i))*(if Completed a b s x then (1:ℝ) else 0)=_
  rw [if_congr (completed_list_exact a b s x).symm rfl rfl]

theorem stitched_mark_in_guard {a b s H : ℝ} (H0 : 0≤H)
    {n R T : ℕ} (fits : R+T≤n) (guard : Bool)
    (past : List (Fin n→Bool)) (box : Fin n→Bool)
    (later : List (Fin n→Bool)) (filler : List Bool) (flen : filler.length=n)
    (mark : cycleMark (gain a b) s H T (stopped (bottom (gain a b) H) (List.ofFn box)))
    (early : total (fun v : Fin n→Bool=>((stopped (bottom (gain a b) H) (List.ofFn v)).length:ℝ)) past < R) :
    completedList a b s (guard::glue (bottom (gain a b) H) (past++box::later) filler) := by
  let stop := fun w : Fin n→Bool=>stopped (bottom (gain a b) H) (List.ofFn w)
  let pre := (past.map stop).flatten
  let seg := stop box
  let suf := (later.map stop).flatten++filler
  have len : (pre.length:ℝ)=total (fun v=>((stop v).length:ℝ)) past := by
    clear early
    induction past with
    | nil => simp [pre,total]
    | cons v vs ih =>
      change ((stop v++(vs.map stop).flatten).length:ℝ)=total _ (v::vs)
      simp only [List.length_append,Nat.cast_add,ih]
      rfl
  have ep : pre.length<R := by
    have e : (pre.length:ℝ)<(R:ℝ) := len.trans_lt early
    exact_mod_cast e
  have st : seg.length≤T := mark.2.1
  let out := guard::glue (bottom (gain a b) H) (past++box::later) filler
  have form : out=guard::((pre++seg)++suf).take n := by
    unfold out glue
    simp only [List.map_append,List.map_cons,List.flatten_append,List.flatten_cons]
    simp only [pre,seg,suf,stop,List.append_assoc]
  have full : (pre++seg).length≤n := by simp only [List.length_append];omega
  have olen : out.length=n+1 := by
    rw [form]
    have big : n≤((pre++seg)++suf).length := by simp only [suf,List.length_append,flen];omega
    simp only [List.length_cons,List.length_take,min_eq_left big]
  let endPart := suf.take (n-(pre++seg).length)
  have d : out=(guard::pre)++seg++endPart := by
    rw [form,List.take_append,List.take_of_length_le full]
    simp only [endPart,List.cons_append]
  have pref : out.take (pre.length+1)=guard::pre := by
    calc
      _ = (((guard::pre)++seg)++endPart).take (guard::pre).length := congrArg (List.take (pre.length+1)) d
      _ = _ := by rw [List.append_assoc,List.take_left]
  apply stopped_mark_is_completed H0 (T:=T) out (L:=pre.length+1) (by omega) (by omega) seg _ mark
  exact ⟨endPart,by rw [pref]; exact d⟩

/-- Quantitative finite box amplification for the original observed law.
Only the mean of a truncated physical ladder cycle pays for starting
opportunities; every counted success completes before the right guard. -/
theorem native_guarded_amplification {γ a b s H D : ℝ}
    (γ0 : 0≤γ) (γ1 : γ≤1) (H0 : 0≤H) (D0 : 0≤D)
    {n R T K : ℕ} (R0 : 0<R) (fits : R+T≤n)
    (meanD : iid (weight γ false) n
      (fun w=>((stopped (bottom (gain a b) H) w).length:ℝ))≤D)
    (budget : (K:ℝ)*D≤(R:ℝ)/2) :
    (1/2:ℝ)*multi (mass (weight γ false) n
      (fun w=>cycleMark (gain a b) s H T (stopped (bottom (gain a b) H) w))) K≤
      trialProb γ a b s (n+1) := by
  let P := weight γ false
  let u := gain a b
  let Q := fun w : Fin n→Bool=>∏i,P (w i)
  let Ht := bottom u H
  let δ := fun v : Fin n→Bool=>((stopped Ht (List.ofFn v)).length:ℝ)
  let M := fun v : Fin n→Bool=>cycleMark u s H T (stopped Ht (List.ofFn v))
  let d := markProb Q M
  let F := fun w : List Bool=>if completedList a b s w then (1:ℝ) else 0
  have lawP := site_law γ0 γ1 false
  have lawQ := box_law lawP n
  have dEq : d=mass P n (fun w=>cycleMark u s H T (stopped Ht w)) :=
    (C186Q.iid_vector P n (fun w=>if cycleMark u s H T (stopped Ht w) then (1:ℝ) else 0)).symm
  have avg : mean Q δ≤D := (C186Q.iid_vector P n (fun w=>((stopped Ht w).length:ℝ))).symm.le.trans meanD
  have rp : 0<(R:ℝ) := by exact_mod_cast R0
  have each (g : Bool) : (1/2:ℝ)*multi d K≤ iid P n (fun z=>F (g::z)) := by
    have low := reward_lower lawQ M δ (fun x=>by dsimp [δ];positivity) D0 avg K (R:ℝ)
    have lower : (R:ℝ)*((1/2:ℝ)*multi d K)≤ iid Q K (reward M δ (R:ℝ)) := by
      have h := multi_pos (mark_unit lawQ M).1 (mark_unit lawQ M).2 K
      have e := mul_le_mul_of_nonneg_right (show (R:ℝ)/2≤(R:ℝ)-(K:ℝ)*D by linarith only [budget]) h
      exact (by linarith only [e] : (R:ℝ)*((1/2:ℝ)*multi d K)≤_).trans low
    have upper : iid Q K (reward M δ (R:ℝ))≤
        iid Q K (fun w=>iid P n (fun z=>(R:ℝ)*F (g::glue Ht w z))) := by
      apply iid_mono Q lawQ.1 K
      intro w _
      calc
        _ = iid P n (fun _=>reward M δ (R:ℝ) w) := (iid_const P lawP.2 n _).symm
        _ ≤ _ := by
          apply iid_mono P lawP.1 n
          intro z zl
          by_cases pos : 0<reward M δ (R:ℝ) w
          · obtain ⟨past,v,later,e,hv,early⟩ := reward_group M δ _ w pos
            have complete := stitched_mark_in_guard H0 fits g past v later z zl hv early
            rw [e]
            simp only [F,Ht,u,ite_eq_left complete,mul_one]
            exact (reward_cap M δ (fun x=>by dsimp [δ];positivity) (R:ℝ) _).trans_eq (max_eq_left rp.le)
          · apply (le_of_not_gt pos).trans
            exact mul_nonneg rp.le (by dsimp [F];split <;> norm_num)
    simp only [iid_smul] at upper
    rw [glue_iid lawP Ht n K (fun z=>F (g::z))] at upper
    exact le_of_mul_le_mul_left (lower.trans upper) rp
  rw [actual_trial_word,dEq.symm]
  change (1/2:ℝ)*multi d K≤ iid P (n+1) F
  rw [iid,←iid_const P lawP.2 1 ((1/2:ℝ)*multi d K)]
  exact sum_le_sum (fun g _=>mul_le_mul_of_nonneg_left (each g) (lawP.1 g))

end
end C186AP
