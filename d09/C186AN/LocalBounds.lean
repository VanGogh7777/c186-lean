module
public import C186AN.PhysicalTree
public import C186AM.RandomGeometry

@[expose] public section


/-! A two-level tree only needs uniform counts in cells of controlled local
length, not a global bottom population budget. Exact independent-site
moments and a finite union bound produce both conditions, without
conditioning the nested marker process on its top anchor. -/
noncomputable section
open Classical Finset C186AM C186AL C186F
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
namespace C186AN

variable {H S D : ℕ}

def segment (x L : ℕ) (H : ℕ) : Finset (Strip H) :=
  univ.filter (fun i=>x ≤ i.val ∧ i.val<x+L)
def countStarts (S : ℕ) (A : Finset (Strip H)) (z : StripWord H) : ℕ :=
  (A.filter (fun i=>marker (H/S) (z i)=true)).card

theorem in_segment {x L : ℕ} {i : Strip H} : i∈segment x L H ↔ x ≤ i.val ∧ i.val<x+L := by
  simp [segment]

theorem segment_card_le (x L H : ℕ) : (segment x L H).card≤L := by
  have h := Finset.card_le_card_of_injOn (s:=segment x L H) (t:=Finset.Ico x (x+L))
    Fin.val (fun i hi=>(Finset.mem_Ico).mpr (in_segment.mp hi))
    (fun i _ j _ e=>Fin.ext e)
  simpa using h

theorem segment_card (x L H : ℕ) (fit : x+L≤3*H) : (segment x L H).card=L := by
  by_cases hL : L=0
  · subst L; simp [segment]
  have hH : 0<3*H := by omega
  apply le_antisymm (segment_card_le x L H)
  have h := Finset.card_le_card_of_injOn (s:=Finset.Ico x (x+L)) (t:=segment x L H)
    (fun i=>if hi : i<3*H then (⟨i,hi⟩ : Strip H) else ⟨0,hH⟩) ?_ ?_
  · simpa using h
  · intro i hi
    have e := Finset.mem_Ico.mp hi
    have v : i<3*H:=e.2.trans_le fit
    simp only [dite_eq_left v]
    exact in_segment.mpr e
  · intro i hi j hj e
    have vi : i<3*H:=(Finset.mem_Ico.mp hi).2.trans_le fit
    have vj : j<3*H:=(Finset.mem_Ico.mp hj).2.trans_le fit
    simp only [dite_eq_left vi,dite_eq_left vj,Fin.mk.injEq] at e
    exact e

theorem count_two_moment (hH:0<H) (hS:0<S) (sH:S∣H) (A : Finset (Strip H)) :
    ex (actualBins (Strip H) H) (fun z=>(2:ℝ)^(countStarts S A z))=
      (1+1/(S:ℝ))^A.card := by
  let f (i : Strip H) (v : Fin H) : ℝ :=
    if i∈A then (if marker (H/S) v then 2 else 1) else 1
  have eq (z : StripWord H) : (2:ℝ)^(countStarts S A z)=∏ i,f i (z i) := by
    rw [show (∏ i,f i (z i))=∏ i∈A,if marker (H/S) (z i) then (2:ℝ) else 1 from
      by simp [f,prod_ite,←prod_filter]]
    unfold countStarts
    simp [prod_ite,←prod_filter]
  simp_rw [eq]
  unfold actualBins
  rw [independent_factor]
  have e (i : Strip H) : ex (uniform (Fin H)) (f i)=if i∈A then 1+1/(S:ℝ) else 1 := by
    let : Nonempty (Fin H) := ⟨⟨0,hH⟩⟩
    by_cases hi:i∈A
    · rw [ite_eq_left hi,show f i=(fun v=>if marker (H/S) v then (2:ℝ) else 1) by funext v;simp [f,hi]]
      rw [marker_bernoulli hH (Nat.div_le_self _ _) (fun s=>if s then (2:ℝ) else 1),bottom_cutoff hS sH hH]
      norm_num
      ring
    · simp [f,hi,ex_const uniform_law]
  simp [e,prod_ite,←prod_filter]

def countFailure (S B : ℕ) (A : Finset (Strip H)) (z : StripWord H) : ℝ :=
   if B<countStarts S A z then 1 else 0

theorem count_failure (hH:0<H) (hS:0<S) (sH:S∣H) (A : Finset (Strip H)) (B : ℕ) :
    ex (actualBins (Strip H) H) (countFailure S B A)≤
      Real.exp ((A.card:ℝ)/(S:ℝ))/(2:ℝ)^B := by
  apply (le_div_iff₀ (by positivity : (0:ℝ)<2^B)).mpr
  rw [mul_comm _ ((2:ℝ)^B),←ex_mul]
  refine (ex_mono (g:=fun z=>(2:ℝ)^(countStarts S A z)) (actual_bins_law hH) ?_).trans ?_
  · intro z
    by_cases q:B<countStarts S A z
    · simp only [countFailure,q,ite_true,mul_one]
      exact pow_le_pow_right₀ (by norm_num) q.le
    · simp [countFailure,q]
  · rw [count_two_moment hH hS sH A,show ((A.card:ℝ)/(S:ℝ))=(A.card:ℝ)*(1/(S:ℝ)) by ring, Real.exp_nat_mul]
    apply pow_le_pow_left₀ (by positivity)
    linarith only [Real.add_one_le_exp ((1:ℝ)/S)]

theorem no_start_probability (hH:0<H) (hD:0<D) (dH:D∣H) (A : Finset (Strip H)) :
    ex (actualBins (Strip H) H) (patIndicator (H/D) A fun _=>false)=
      (1-1/(D:ℝ))^A.card := by
  rw [pattern_moment hH (Nat.div_le_self _ _),bottom_cutoff hD dH hH]
  simp [bitLaw]

def localVoid (D L : ℕ) (x : Strip H) (z : StripWord H) : ℝ :=
  if x.val+L≤3*H then patIndicator (H/D) (segment x.val L H) (fun _=>false) z else 0

theorem local_void_bound (hH:0<H) (hD:0<D) (dH:D∣H) (L : ℕ) (x : Strip H) :
    ex (actualBins (Strip H) H) (localVoid D L x)≤Real.exp (-(L:ℝ)/(D:ℝ)) := by
  by_cases fit:x.val+L≤3*H
  · have E : localVoid D L x (H:=H)=patIndicator (H/D) (segment x.val L H) (fun _=>false) := by
      funext z
      unfold localVoid
      rw [ite_eq_left fit]
    rw [E,no_start_probability hH hD dH,segment_card _ _ _ fit]
    have D1 : (1:ℝ)≤D := by exact_mod_cast hD
    have h : 0≤1-(1:ℝ)/D := by
      apply sub_nonneg.mpr
      apply (div_le_iff₀ (by positivity)).mpr
      simpa using D1
    rw [show -(L:ℝ)/(D:ℝ)=(L:ℝ)*(-(1:ℝ)/D) by ring, Real.exp_nat_mul]
    apply pow_le_pow_left₀ h
    simpa only [sub_eq_add_neg,neg_div,add_comm] using Real.add_one_le_exp (-((1:ℝ)/D))
  · have eh : localVoid D L x (H:=H)=(fun _=>0) := by funext z;simp [localVoid,fit]
    rw [eh,ex_const (actual_bins_law hH)]
    exact (Real.exp_pos _).le

def NoVoids (D L : ℕ) (z : StripWord H) : Prop :=
    ∀ x : Strip H, x.val+L≤3*H →
      ∃ i∈segment x.val L H,marker (H/D) (z i)=true

def LocalBudget (S L B : ℕ) (z : StripWord H) : Prop :=
    ∀ x : Strip H,countStarts S (segment x.val L H) z≤B

theorem child_width_of_no_void {z : StripWord H} {l r : Strip H}
    (hr : marker (H/D) (z r)=true) (x : ↥(insideStarts D z l r))
    {L : ℕ} (w : NoVoids D L z) :
    (childRight z D l r hr x).val-x.val.val≤L := by
  by_contra hn
  let y := childRight z D l r hr x
  have yy : y.val<3*H:=y.isLt
  let u : Strip H := ⟨x.val.val+1,by change ¬y.val-x.val.val≤L at hn;omega⟩
  have fit : u.val+L≤3*H := by change ¬y.val-x.val.val≤L at hn;dsimp [u];omega
  obtain ⟨i,hi,mi⟩ := w u fit
  have hi := in_segment.mp hi
  have nh := (child_spec hr x).2.2.2 i (by dsimp [u] at hi;omega) (by
    change i.val<y.val
    change ¬y.val-x.val.val≤L at hn
    dsimp [u] at hi
    omega)
  rw [mi] at nh
  cases nh

theorem local_children_budget {z : StripWord H} {l r : Strip H}
    (hr : marker (H/D) (z r)=true) (x : ↥(insideStarts D z l r))
    {L B : ℕ} (w : NoVoids D L z) (f : LocalBudget S L B z) :
    (insideStarts S z x.val (childRight z D l r hr x)).card≤B := by
  apply (card_le_card ?_).trans (f x.val)
  intro i hi
  obtain ⟨le,lt,mi⟩:=mem_inside.mp hi
  have width := child_width_of_no_void hr x w
  exact mem_filter.mpr ⟨in_segment.mpr ⟨le,by omega⟩,mi⟩

end C186AN
