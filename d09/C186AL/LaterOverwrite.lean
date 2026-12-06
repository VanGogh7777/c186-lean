module
public import C186AL.LowCoins

@[expose] public section


/-! Actual conditional protection against later independent layer
draws. No pairwise independence of contamination is used. -/
noncomputable section
namespace C186AL
open Classical Finset C186F
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

variable {U V F J : Type*} [Fintype U] [Fintype V] [Field F] [Fintype F] [Fintype J] [DecidableEq J]

def coupleIndependent (p : U→ℝ) (q : V→ℝ) (x : U×V) := p x.1*q x.2

theorem independent_pair_ex (p : U→ℝ) (q : V→ℝ) (g : U→V→ℝ) :
    ex (coupleIndependent p q) (fun x=>g x.1 x.2)=ex p (fun u=>ex q (g u)) := by
  unfold ex
  rw [Fintype.sum_prod_type]
  simp only [coupleIndependent,mul_sum,mul_assoc]

theorem independent_pair_law {p : U→ℝ} {q : V→ℝ} (hp : law p) (hq : law q) :
    law (coupleIndependent p q) := by
  refine ⟨fun x=>mul_nonneg (hp.1 _) (hq.1 _),?_⟩
  simpa only [ex,mul_one] using
    (independent_pair_ex p q (fun _ _=>1)).trans (by rw [show (fun _ : U=>ex q (fun _=>1))=(fun _=>1) from
      funext (fun _=>ex_const hq 1),ex_const hp])

theorem complement_event {p : U→ℝ} (hp : law p) (s : Set U) :
    event p sᶜ + event p s=1 := by
  unfold event
  rw [←ex_add]
  calc
    _=ex p (fun _=>1) := by
      congr 1;funext x
      by_cases h:x∈s <;> simp [h]
    _=1 := ex_const hp 1

def bitWeight (b : Bool) : ℝ := if b then 1 else 0

def candidates (c : J→F×Bool) := ∑ j,pureScore (c j)
def losses (touch : V→J→Bool) (c : J→F×Bool) (v : V) :=
  ∑ j,pureScore (c j)*bitWeight (touch v j)
def survivors (touch : V→J→Bool) (c : J→F×Bool) (v : V) :=
  ∑ j,pureScore (c j)*(1-bitWeight (touch v j))

theorem surviving_sub (touch : V→J→Bool) (c : J→F×Bool) (v : V) :
    survivors touch c v=candidates c-losses touch c v := by
  simp only [survivors,candidates,losses,mul_sub,mul_one,sum_sub_distrib]

theorem pureScore_nonneg (c : F×Bool) : 0≤pureScore c := by unfold pureScore;split <;> norm_num

theorem losses_nonneg (touch : V→J→Bool) (c : J→F×Bool) (v : V) :
    0≤losses touch c v := sum_nonneg fun j _=>mul_nonneg (pureScore_nonneg _) (by unfold bitWeight;split <;> norm_num)

theorem losses_mean {q : V→ℝ} (touch : V→J→Bool) (c : J→F×Bool) {ε : ℝ}
    (risk : ∀ j, ex q (fun v=>bitWeight (touch v j))≤ε) :
    ex q (losses touch c)≤ε*candidates c := by
  unfold losses candidates
  rw [ex_sum,mul_sum]
  apply sum_le_sum
  intro j _
  rw [ex_mul,mul_comm ε]
  exact mul_le_mul_of_nonneg_left (risk j) (pureScore_nonneg _)

theorem protected_fraction {q : V→ℝ} (hq : law q) (touch : V→J→Bool)
    (c : J→F×Bool) {ε : ℝ} (risk : ∀ j, ex q (fun v=>bitWeight (touch v j))≤ε)
    (c0 : 0<candidates c) :
    event q {v | survivors touch c v≤candidates c/2}≤2*ε := by
  apply (mul_le_mul_iff_right₀ c0).mp
  unfold event
  rw [←ex_mul]
  calc
    _≤ex q (fun v=>2*losses touch c v) := by
      apply ex_mono hq
      intro v
      change (candidates c*(if survivors touch c v≤candidates c/2 then 1 else 0)) ≤ _
      split
      · rename_i h
        rw [surviving_sub] at h
        linarith
      · have h := losses_nonneg touch c v;linarith
    _≤(2*ε)*candidates c := by
      rw [ex_mul,mul_assoc]
      exact mul_le_mul_of_nonneg_left (losses_mean touch c risk) (by norm_num)
    _=candidates c*(2*ε) := mul_comm _ _

theorem surviving_bad {q : V→ℝ} (hq : law q) (touch : V→J→Bool) {ε : ℝ}
    (ε0 : 0≤ε) (risk : ∀ j, ex q (fun v=>bitWeight (touch v j))≤ε) :
    let p := pureRate F
    let M := (Fintype.card J:ℝ)
    event (coupleIndependent (independent (fun _ : J=>uniform (F×Bool))) q)
      {x | survivors touch x.1 x.2≤M*p/4}≤ Real.exp (-M*p/24)+2*ε := by
  intro p M
  let r := independent (fun _ : J=>uniform (F×Bool))
  have hr : law r := independent_law _ (fun _=>uniform_law)
  change ex (coupleIndependent r q) (fun u=>if survivors touch u.1 u.2≤M*p/4 then 1 else 0) ≤ _
  rw [independent_pair_ex r q (fun c v=>if survivors touch c v≤M*p/4 then 1 else 0)]
  calc
    _≤ex r (fun c=>(if candidates c≤M*p/2 then 1 else 0)+2*ε) := by
      apply ex_mono hr
      intro c
      by_cases low : candidates c≤M*p/2
      · have b := ex_mono hq (f:=fun v=>if survivors touch c v≤M*p/4 then (1:ℝ) else 0)
            (g:=fun _=>1) (fun v=>by split <;> norm_num)
        rw [ex_const hq] at b
        simpa only [low,ite_true] using b.trans (by linarith)
      · have h0 : 0≤M*p/2 := div_nonneg (mul_nonneg (by positivity) (pureRate_pos (F:=F)).le) (by norm_num)
        have c0 : 0<candidates c := h0.trans_lt (lt_of_not_ge low)
        have b : ex q (fun v=>if survivors touch c v≤M*p/4 then (1:ℝ) else 0) ≤
            event q {v|survivors touch c v≤candidates c/2} := by
          unfold event
          apply ex_mono hq
          intro v
          by_cases hh:survivors touch c v≤M*p/4
          · have h : survivors touch c v≤candidates c/2 := by linarith only [hh,lt_of_not_ge low]
            simp [hh,h]
          · simp [hh];split <;> norm_num
        simpa [low] using b.trans (protected_fraction hq touch c risk c0)
    _≤_ := by
      rw [ex_add,ex_const hr]
      have h := pure_count_failure (F:=F) (J:=J)
      change ex r (fun c=>if candidates c≤M*p/2 then 1 else 0)≤Real.exp (-M*p/24) at h
      linarith only [h]

end C186AL
