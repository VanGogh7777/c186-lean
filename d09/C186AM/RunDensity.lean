module
public import C186AM.TopAnchor

@[expose] public section


/-! Actual complete bottom-marker prefixes sampled in disjoint 3S runs.
The top event is not assumed independent of these bottom-level events. -/
noncomputable section
open Classical Finset C186AL C186F
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option backward.isDefEq.respectTransparency false
namespace C186AM

structure Runs (H S M : ℕ) where
  start : Fin M→ℕ
  fits : ∀ j,H≤start j ∧ start j+3*S≤2*H
  sep : ∀ i j,i≠j → start i+3*S≤start j ∨ start j+3*S≤start i

def inWindow {H S : ℕ} (a w : ℕ) (left : H≤a) (right : a+w≤2*H) :
    Runs H S (w/(3*S)) where
  start j := a+j.val*(3*S)
  fits j := by
    have b := Nat.mul_le_mul_right (3*S) (show j.val+1≤w/(3*S) from j.isLt)
    have d := Nat.div_mul_le_self w (3*S)
    rw [Nat.add_mul,one_mul] at b
    omega
  sep i j ne := by
    have e : i.val≠j.val := fun h=>ne (Fin.ext h)
    rcases lt_or_gt_of_ne e with h|h
    · left
      have v:=Nat.mul_le_mul_right (3*S) (show i.val+1≤j.val from h)
      rw [Nat.add_mul,one_mul] at v
      omega
    · right
      have hv : Nat.succ j.val ≤ i.val := h
      have v := Nat.mul_le_mul_right (3*S) hv
      rw [Nat.succ_eq_add_one] at v
      rw [Nat.add_mul,one_mul] at v
      omega

variable {H S M : ℕ}

def firstRun (r : Runs H S M) (j : Fin M) : Finset (Strip H) :=
  zone (r.start j) S (by have := (r.fits j).2;omega)
def checkedRun (r : Runs H S M) (j : Fin M) : Finset (Strip H) :=
  zone (r.start j) (2*S) (by have := (r.fits j).2;omega)

theorem first_in_checked (r : Runs H S M) (j : Fin M) : firstRun r j⊆checkedRun r j := by
  intro x h
  have f := (zone_mem (by have := (r.fits j).2;omega : r.start j+S≤3*H) x).mp h
  exact (zone_mem (by have := (r.fits j).2;omega : r.start j+2*S≤3*H) x).mpr
    ⟨f.1,by omega⟩

theorem checked_disjoint (r : Runs H S M) {i j : Fin M} (ne:i≠j) :
    Disjoint (checkedRun r i) (checkedRun r j) := by
  apply disjoint_left.mpr
  intro x ih jh
  have ii := (zone_mem (by have := (r.fits i).2;omega : r.start i+2*S≤3*H) x).mp ih
  have ji := (zone_mem (by have := (r.fits j).2;omega : r.start j+2*S≤3*H) x).mp jh
  rcases r.sep i j ne with h|h <;> omega

def runWin (r : Runs H S M) (j : Fin M) (z : StripWord H) :=
  oneMarker (H/S) (checkedRun r j) (firstRun r j) z
def runCount (r : Runs H S M) (z : StripWord H) := ∑ j,runWin r j z
def baseChance (S : ℕ) : ℝ := (1-1/(S:ℝ))^(2*S-1)

theorem certified_complete_prefix (r : Runs H S M) (j : Fin M) {z : StripWord H}
    (ok : runWin r j z=1) :
    ∃ l : Strip H,r.start j≤l.val ∧ l.val+S≤r.start j+2*S ∧
      marker (H/S) (z l)=true ∧
      ∀ x : Strip H,l.val<x.val → x.val<l.val+S → marker (H/S) (z x)=false := by
  change oneMarker (H/S) (checkedRun r j) (firstRun r j) z=1 at ok
  rw [one_marker_shape (first_in_checked r j)] at ok
  split at ok
  · rename_i yes
    obtain ⟨l,lm,wp⟩:=yes
    have e := (zone_mem (by have := (r.fits j).2;omega : r.start j+S≤3*H) l).mp lm
    have ml := wp l (first_in_checked r j lm)
    simp at ml
    refine ⟨l,e.1,by omega,ml,?_⟩
    intro x hx1 hx2
    have b : x∈checkedRun r j :=
      (zone_mem (by have := (r.fits j).2;omega : r.start j+2*S≤3*H) x).mpr ⟨by omega,by omega⟩
    have xn : x≠l := fun h=>by rw [h] at hx1;omega
    simpa [xn] using wp x b
  · norm_num at ok

theorem run_mean (hH : 0<H) (hS : 0<S) (dv : S∣H) (r : Runs H S M) (j : Fin M) :
    ex (actualBins (Strip H) H) (runWin r j)=baseChance S := by
  unfold runWin
  rw [one_marker_moment hH (Nat.div_le_self _ _) (first_in_checked r j)]
  simp only [firstRun,checkedRun,zone_card,bottom_cutoff hS dv hH,baseChance]
  have ne : (S:ℝ)≠0 := by exact_mod_cast hS.ne'
  field_simp [ne]

theorem run_pair_mean (hH : 0<H) (hS : 0<S) (dv : S∣H) (r : Runs H S M) (i j : Fin M) :
    ex (actualBins (Strip H) H) (fun z=>runWin r i z*runWin r j z)=
      if i=j then baseChance S else (baseChance S)^2 := by
  by_cases eq:i=j
  · subst j
    rw [ite_eq_left rfl]
    have e (z : StripWord H) : runWin r i z*runWin r i z=runWin r i z := by
      rw [←pow_two]
      exact one_marker_square (first_in_checked r i) z
    simp_rw [e,run_mean hH hS dv]
  · rw [ite_eq_right eq]
    unfold runWin
    rw [disjoint_one_markers hH (Nat.div_le_self _ _) (checked_disjoint r eq)]
    change ex (actualBins (Strip H) H) (runWin r i)*ex (actualBins (Strip H) H) (runWin r j)=_
    rw [run_mean hH hS dv,run_mean hH hS dv,pow_two]

theorem ex_subtract {U : Type*} [Fintype U] (p f g : U→ℝ) :
    ex p (fun x=>f x-g x)=ex p f-ex p g := by
  simp only [ex,mul_sub,sum_sub_distrib]

theorem run_variance (hH : 0<H) (hS : 0<S) (dv : S∣H) (r : Runs H S M) :
    ex (actualBins (Strip H) H) (fun z=>(runCount r z-M*baseChance S)^2)
       =(M:ℝ)*baseChance S*(1-baseChance S) := by
  let p := actualBins (Strip H) H
  let w := baseChance S
  let f (i : Fin M) (z : StripWord H) := runWin r i z-w
  have hp : law p := actual_bins_law hH
  have eq (z : StripWord H) : (runCount r z-M*w)^2=∑ i,∑ j,f i z*f j z := by
    simp only [←mul_sum,←sum_mul,←pow_two,f,runCount,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  change ex p (fun z=>(runCount r z-M*w)^2)=M*w*(1-w)
  simp_rw [eq,ex_sum]
  have term (i j : Fin M) :
      ex p (fun z=>f i z*f j z)=if i=j then w*(1-w) else 0 := by
    have t (z : StripWord H) : f i z*f j z=runWin r i z*runWin r j z-
        w*runWin r i z-w*runWin r j z+w^2 := by unfold f;ring
    simp_rw [t,ex_add,ex_subtract,ex_mul,ex_const hp]
    change ex (actualBins (Strip H) H) (fun z=>runWin r i z*runWin r j z)-
      w*ex (actualBins (Strip H) H) (runWin r i)-w*ex (actualBins (Strip H) H) (runWin r j)+w^2=_
    rw [run_pair_mean hH hS dv,run_mean hH hS dv,run_mean hH hS dv]
    by_cases h:i=j <;> simp [h,w] <;> ring
  simp only [term,sum_ite_eq,mem_univ,ite_true,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

theorem baseChance_pos {S : ℕ} (hS : 2≤S) : 0<baseChance S := by
  unfold baseChance
  have e : (1:ℝ)<S := by exact_mod_cast (show 1<S from hS)
  have h := (div_lt_one (by positivity : (0:ℝ)<S)).mpr e
  exact pow_pos (sub_pos.mpr h) _

theorem low_run_failure (hH : 0<H) (hS : 2≤S) (dv : S∣H) (hM : 0<M) (r : Runs H S M) :
    ex (actualBins (Strip H) H) (fun z=>if runCount r z≤M*baseChance S/2 then 1 else 0)≤
      4/((M:ℝ)*baseChance S) := by
  let w := baseChance S
  let a := (M:ℝ)*w
  let P := actualBins (Strip H) H
  have w0 : 0<w := baseChance_pos hS
  have a0 : 0<a := mul_pos (by exact_mod_cast hM) w0
  have V := run_variance hH (by omega : 0<S) dv r
  change ex P (fun z=>(runCount r z-a)^2)=a*(1-w) at V
  change ex P (fun z=>if runCount r z≤a/2 then 1 else 0)≤4/a
  apply (le_div_iff₀ a0).mpr
  rw [mul_comm _ a,←ex_mul]
  have C : ex P (fun z=>4/a*(runCount r z-a)^2)≤4 := by
    rw [ex_mul,V]
    have eq : 4/a*(a*(1-w))=4*(1-w) := by field_simp [a0.ne']
    rw [eq]
    linarith only [w0]
  refine (ex_mono (actual_bins_law hH) (g:=fun z=>4/a*(runCount r z-a)^2) ?_).trans C
  intro z
  by_cases hh:runCount r z≤a/2
  · simp only [hh,ite_true,mul_one]
    have h : (a/2)^2≤(runCount r z-a)^2 := by
      rw [←neg_sq (runCount r z-a)]
      exact pow_le_pow_left₀ (by positivity) (by linarith only [hh]) 2
    calc
      a=4/a*(a/2)^2 := by field_simp [a0.ne'];ring
      _≤_ := mul_le_mul_of_nonneg_left h (by positivity)
  · simp only [hh,ite_false,mul_zero]
    positivity

end C186AM
