module
public import C186AL.LaterOverwrite

@[expose] public section


/-! Fixed-geometry finite multi-window activation under the original
conditional flag/emission laws. Later layers may contaminate many
prefixes together; only the independent later-world draw is needed. -/
noncomputable section
namespace C186AL
open Classical Finset C186F
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

variable {U V F W J : Type*} [Fintype U] [Fintype V] [Field F] [Fintype F]
  [Fintype W] [DecidableEq W] [Fintype J] [DecidableEq J]

def prefixLaw (F J : Type*) [Fintype F] [Fintype J] [DecidableEq J] :=
  independent (fun _ : J=>uniform (F×Bool))
def windowsLaw (F W J : Type*) [Fintype F] [Fintype W] [DecidableEq W] [Fintype J] [DecidableEq J] :=
  independent (fun _ : W=>prefixLaw F J)

theorem prefix_law : law (prefixLaw F J) := independent_law _ (fun _=>uniform_law)
theorem windows_law : law (windowsLaw F W J) := independent_law _ (fun _=>prefix_law)

theorem event_nonneg {p : U→ℝ} (hp : law p) (s : Set U) : 0≤event p s :=
  sum_nonneg fun u _=>mul_nonneg (hp.1 u) (by
    change 0 ≤ (if u∈s then (1:ℝ) else 0)
    split <;> norm_num)

theorem event_union_index {p : U→ℝ} (hp : law p) (s : W→Set U) :
    event p {u | ∃ w,u∈s w}≤∑ w,event p (s w) := by
  unfold event
  rw [←ex_sum]
  apply ex_mono hp
  intro u
  by_cases h : u∈{v | ∃ w,v∈s w}
  · simp only [h,ite_true]
    obtain ⟨w,hw⟩:=h
    have B := single_le_sum (f:=fun w=>if u∈s w then (1:ℝ) else 0)
      (fun a _=>by split <;> norm_num) (mem_univ w)
    simpa [hw] using B
  · simp only [h,ite_false]
    exact sum_nonneg fun _ _=>by split <;> norm_num

theorem event_product {p : U→ℝ} {q : V→ℝ} (a : Set U) (b : Set V) :
    event (coupleIndependent p q) {x | x.1∈a ∧ x.2∈b}=event p a*event q b := by
  unfold event
  calc
    _=ex (coupleIndependent p q) (fun u=>(if u.1∈a then 1 else 0)*(if u.2∈b then 1 else 0)) := by
      congr 1
      funext u
      by_cases h:u.1∈a <;> by_cases k:u.2∈b <;> simp [h,k]
    _=_ := by
      rw [independent_pair_ex p q (fun u v=>(if u∈a then 1 else 0)*(if v∈b then 1 else 0))]
      have e' (u : U) : ex q (fun v=>(if u∈a then 1 else 0)*(if v∈b then 1 else 0))=
          (ex q (fun v=>if v∈b then 1 else 0))*(if u∈a then 1 else 0) := by rw [ex_mul,mul_comm]
      simp_rw [e',ex_mul]
      exact mul_comm _ _

theorem singleton_event (p : U→ℝ) (u : U) : event p {u}=p u := by
  simp [event,ex,Set.mem_singleton_iff,mul_ite]

def windowFloor (F J : Type*) [Fintype F] [Fintype J] := (Fintype.card J:ℝ)*pureRate F/4
def activationLoss (F W J : Type*) [Fintype F] [Fintype W] [Fintype J] (ε : ℝ) :=
  (Fintype.card W:ℝ)*(Real.exp (-(Fintype.card J:ℝ)*pureRate F/24)+2*ε)

theorem one_window_failure {q : V→ℝ} (hq : law q) (touch : W→V→J→Bool) (w : W) {ε : ℝ}
    (ε0 : 0≤ε) (risk : ∀ j,ex q (fun v=>bitWeight (touch w v j))≤ε) :
    event (coupleIndependent (windowsLaw F W J) q)
      {x | survivors (touch w) (x.1 w) x.2≤windowFloor F J}≤
    Real.exp (-(Fintype.card J:ℝ)*pureRate F/24)+2*ε := by
  change ex (coupleIndependent (windowsLaw F W J) q)
    (fun x=>if survivors (touch w) (x.1 w) x.2≤windowFloor F J then 1 else 0)≤_
  rw [independent_pair_ex (windowsLaw F W J) q (fun a v=>if survivors (touch w) (a w) v≤windowFloor F J then 1 else 0)]
  unfold windowsLaw
  rw [independent_marginal _ (fun _=>prefix_law) w
    (fun c=>ex q (fun v=>if survivors (touch w) c v≤windowFloor F J then 1 else 0))]
  exact (independent_pair_ex _ _ (fun c v=>if survivors (touch w) c v≤windowFloor F J then 1 else 0)).symm.le.trans
      (surviving_bad hq (touch w) ε0 risk)

theorem all_windows_favorable {q : V→ℝ} (hq : law q) (touch : W→V→J→Bool) {ε : ℝ}
    (ε0 : 0≤ε) (risk : ∀ w j,ex q (fun v=>bitWeight (touch w v j))≤ε) :
    1-activationLoss F W J ε≤event (coupleIndependent (windowsLaw F W J) q)
      {x | ∀ w,windowFloor F J<survivors (touch w) (x.1 w) x.2} := by
  let P := coupleIndependent (windowsLaw F W J) q
  have hP : law P := independent_pair_law windows_law hq
  let G := {x : (W→J→F×Bool)×V | ∀ w,windowFloor F J<survivors (touch w) (x.1 w) x.2}
  have GC : Gᶜ={x | ∃ w, x∈{z | survivors (touch w) (z.1 w) z.2≤windowFloor F J}} := by
    ext x
    simp [G,not_forall,not_lt]
  have htail : event P Gᶜ ≤ activationLoss F W J ε := by
    rw [GC]
    refine (event_union_index hP _).trans ?_
    unfold activationLoss
    rw [←show (∑ _ : W, (Real.exp (-(Fintype.card J:ℝ)*pureRate F/24)+2*ε))=
      (Fintype.card W:ℝ)*(Real.exp (-(Fintype.card J:ℝ)*pureRate F/24)+2*ε) from
      by simp only [sum_const,card_univ,nsmul_eq_mul]]
    exact sum_le_sum (fun w _=>one_window_failure hq touch w ε0 (risk w))
  have e := complement_event hP G
  change _≤event P G
  linarith only [e,htail]

theorem root_windows_favorable {p b η : ℝ} (p0 : 0≤p) (p1 : p≤1)
    (b0 : 0<b) (b1 : b<1) (η0 : 0≤η) (T : PacketTree p)
    {q : V→ℝ} (hq : law q) (touch : W→V→J→Bool) {ε : ℝ}
    (ε0 : 0≤ε) (risk : ∀ w j,ex q (fun v=>bitWeight (touch w v j))≤ε) :
    let a := evaluate p0 p1 b0 b1 η0 T
    let _hF := a.finite
    a.certified*p*(1-activationLoss F W J ε) ≤
      event (coupleIndependent a.lawFun (coupleIndependent (windowsLaw F W J) q))
        {x | x.1=a.oneWord ∧ ∀ w,windowFloor F J<survivors (touch w) (x.2.1 w) x.2.2} := by
  intro a _hF
  let G := {x : (W→J→F×Bool)×V | ∀ w,windowFloor F J<survivors (touch w) (x.1 w) x.2}
  change _≤event (coupleIndependent a.lawFun (coupleIndependent (windowsLaw F W J) q))
    {x|x.1∈({a.oneWord}:Set a.Word) ∧ x.2∈G}
  rw [event_product,singleton_event]
  by_cases h : 0≤1-activationLoss F W J ε
  · exact mul_le_mul (evaluated_all_on p0 p1 b0 b1 η0 T)
      (all_windows_favorable hq touch ε0 risk) h (a.goodLaw.1 _)
  · exact (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg a.positive.le p0) (le_of_not_ge h)).trans
      (mul_nonneg (a.goodLaw.1 _) (event_nonneg (independent_pair_law windows_law hq) G))

end C186AL
