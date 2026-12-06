module
public import C186AR.Markers

@[expose] public section


/-! Locate the whole actual root and encode its finite relative marker table.
The only default is on paths with no bounding root. A finite sleeve agrees
exactly once it contains both ends, including the marker at the right end. -/
namespace C186AS
open Set MeasureTheory C186AR
open scoped Classical ENNReal C186AR
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

abbrev Cell := ℤ×ℤ
scoped instance cellOptMeasurable : MeasurableSpace (Option Cell) := ⊤
scoped instance cellOptSingleton : MeasurableSingletonClass (Option Cell) := ⟨fun _=>by trivial⟩

theorem brackets_unique {z : ℤ→Bool} {x a b c d : ℤ}
    (h : brackets z x a b) (g : brackets z x c d) : (a,b)=(c,d) := by
  obtain ⟨ax,xb,az,bz,hn⟩:=h
  obtain ⟨cx,xd,cz,dz,gn⟩:=g
  have e : a=c := by
    rcases lt_trichotomy a c with hlt|heq|hgt
    · have q:=hn c hlt (by omega)
      rw [cz] at q
      contradiction
    · exact heq
    · have q:=gn a hgt (by omega)
      rw [az] at q
      contradiction
  have f : b=d := by
    rcases lt_trichotomy b d with hlt|heq|hgt
    · have q:=gn b (by omega) hlt
      rw [bz] at q
      contradiction
    · exact heq
    · have q:=hn d (by omega) hgt
      rw [dz] at q
      contradiction
  simp [e,f]

def cellAt (z : ℤ→Bool) (x : ℤ) : Option Cell :=
  if h : ∃ b : Cell,brackets z x b.1 b.2 then some (Classical.choose h) else none

theorem cellAt_some {z : ℤ→Bool} {x l r : ℤ} :
    cellAt z x=some (l,r) ↔ brackets z x l r := by
  unfold cellAt
  split
  · rename_i p
    have h:=Classical.choose_spec p
    constructor
    · intro e
      have v:=Option.some.inj e
      rw [v] at h
      exact h
    · intro g
      congr 1
      exact brackets_unique h g
  · rename_i p
    simp only [reduceCtorEq,false_iff]
    exact fun g=>p ⟨(l,r),g⟩

theorem cellAt_none {z : ℤ→Bool} {x : ℤ} :
    cellAt z x=none ↔ ¬∃ l r,brackets z x l r := by
  constructor
  · rintro h ⟨l,r,q⟩
    rw [cellAt_some.mpr q] at h
    contradiction
  · intro h
    cases e : cellAt z x with
    | none => rfl
    | some b => exact (h ⟨b.1,b.2,cellAt_some.mp e⟩).elim

def moveCell (a : ℤ) (b : Cell) : Cell := (b.1+a,b.2+a)

theorem brackets_move {z : ℤ→Bool} {x l r a : ℤ} :
    brackets (shift a z) x l r ↔ brackets z (x+a) (l+a) (r+a) := by
  unfold brackets shift
  constructor
  · rintro ⟨h,g,hl,hr,H⟩
    refine ⟨by linarith,by linarith,hl,hr,fun k kl kr=>?_⟩
    have e:=H (k-a) (by linarith) (by linarith)
    simpa using e
  · rintro ⟨h,g,hl,hr,H⟩
    exact ⟨by linarith,by linarith,hl,hr,fun k kl kr=>H (k+a) (by linarith) (by linarith)⟩

theorem cellAt_shift (z : ℤ→Bool) (x a : ℤ) :
    (cellAt (shift a z) x).map (moveCell a)=cellAt z (x+a) := by
  cases h : cellAt (shift a z) x with
  | none =>
    simp only [Option.map_none]
    symm
    apply cellAt_none.mpr
    rintro ⟨l,r,hb⟩
    have hh : brackets (shift a z) x (l-a) (r-a) := by
      apply brackets_move.mpr
      simpa using hb
    rw [cellAt_some.mpr hh] at h
    contradiction
  | some v =>
    exact (cellAt_some.mpr (brackets_move.mp (cellAt_some.mp h))).symm

theorem brackets_agree {z w : ℤ→Bool} {x l r : ℤ}
    (h : brackets z x l r) (eq : ∀ k, l≤k→k≤r→z k=w k) :
    brackets w x l r := by
  obtain ⟨a,b,hl,hr,hn⟩:=h
  exact ⟨a,b,(eq l le_rfl (by omega)).symm.trans hl,
    (eq r (by omega) le_rfl).symm.trans hr,
    fun k kl kr=>(eq k kl.le kr.le).symm.trans (hn k kl kr)⟩

theorem cellAt_finite_agreement {z w : ℤ→Bool} {x l r : ℤ}
    (h : cellAt z x=some (l,r)) (eq : ∀ k, l≤k→k≤r→z k=w k) :
    cellAt w x=some (l,r) := cellAt_some.mpr (brackets_agree (cellAt_some.mp h) eq)

theorem brackets_measurable (ρ : UnitRate) (x l r : ℤ) :
    MeasurableSet {u | brackets (marker ρ u) x l r} := by
  have m (k : ℤ) (b : Bool) : MeasurableSet {u | marker ρ u k=b} :=
    ((measurable_pi_apply k).comp (marker_measurable ρ)) (measurableSet_singleton b)
  have e : {u | brackets (marker ρ u) x l r} =
    (if l≤x ∧ x<r then
      ({u | marker ρ u l=true}∩{u | marker ρ u r=true}) ∩
          (⋂ k : ℤ,⋂ (_ : l<k),⋂ (_ : k<r),{u | marker ρ u k=false})
      else ∅) := by
    ext u
    by_cases h : l≤x ∧ x<r
    · simp [h,brackets,and_assoc]
    · rw [ite_eq_right h]
      simp only [Set.mem_ofPred_eq,Set.mem_empty_iff_false,iff_false]
      exact fun B=>h ⟨B.1,B.2.1⟩
  rw [e]
  split
  · exact ((m l true).inter (m r true)).inter
      (MeasurableSet.iInter fun k=>MeasurableSet.iInter fun _=>MeasurableSet.iInter fun _=>m k false)
  · exact MeasurableSet.empty

theorem cellAt_measurable (ρ : UnitRate) (x : ℤ) :
    Measurable (fun u=>cellAt (marker ρ u) x) := by
  apply measurable_to_countable'
  intro b
  cases b with
  | none =>
    have h : (fun u=>cellAt (marker ρ u) x) ⁻¹' {none} =
        (⋃ (b : Cell),{u | brackets (marker ρ u) x b.1 b.2})ᶜ := by
      ext u
      simp [cellAt_none]
    rw [h]
    exact (MeasurableSet.iUnion fun b : Cell=>brackets_measurable ρ x b.1 b.2).compl
  | some b =>
    have h : (fun u=>cellAt (marker ρ u) x) ⁻¹' {some b} =
        {u | brackets (marker ρ u) x b.1 b.2} := by
      rcases b with ⟨l,r⟩
      ext u
      simp [cellAt_some]
    rw [h]
    exact brackets_measurable ρ x _ _

/-- A finite table includes both endpoints, even the unpainted right wall. -/
abbrev Shape (D : ℕ) := Σ n : ℕ,Fin (D+1)→Fin (n+1)→Bool

scoped instance shapeMeasurable (D : ℕ) : MeasurableSpace (Shape D) := ⊤
scoped instance shapeSingleton (D : ℕ) : MeasurableSingletonClass (Shape D) := ⟨fun _=>by trivial⟩

def shapeAt {D : ℕ} (ρ : Fin (D+1)→UnitRate) (u : ℤ→ℝ) (l : ℤ) (n : ℕ) : Shape D :=
  ⟨n,fun j k=>marker (ρ j) u (l+(k.val:ℤ))⟩

def shapeOf {D : ℕ} (ρ : Fin (D+1)→UnitRate) (u : ℤ→ℝ) (l r : ℤ) : Shape D :=
  shapeAt ρ u l (r-l).toNat

theorem shapeOf_measurable {D : ℕ} (ρ : Fin (D+1)→UnitRate) (l r : ℤ) :
    Measurable (fun u=>shapeOf ρ u l r) :=
  (measurable_of_finite (Sigma.mk (r-l).toNat)).comp
    (Measurable.of_eval fun j=>Measurable.of_eval fun k=>
      (measurable_pi_apply (l+(k.val:ℤ))).comp (marker_measurable (ρ j)))

theorem shapeOf_shift {D : ℕ} (ρ : Fin (D+1)→UnitRate) (u : ℤ→ℝ) (l r a : ℤ) :
    shapeOf ρ (shift a u) l r=shapeOf ρ u (l+a) (r+a) := by
  have h : (r+a-(l+a)).toNat=(r-l).toNat := congrArg Int.toNat (by omega)
  unfold shapeOf
  rw [h]
  unfold shapeAt
  congr 1
  funext j k
  change marker (ρ j) u ((l+(k.val:ℤ))+a)=marker (ρ j) u ((l+a)+(k.val:ℤ))
  rw [add_right_comm l]

theorem shapeOf_finite_agreement {D : ℕ} (ρ : Fin (D+1)→UnitRate) {u v : ℤ→ℝ} {l r : ℤ}
    (lr : l≤r) (eq : ∀ k,l≤k→k≤r→u k=v k) :
    shapeOf ρ u l r=shapeOf ρ v l r := by
  have hn : ((r-l).toNat:ℤ)=r-l := Int.toNat_of_nonneg (by omega)
  unfold shapeOf shapeAt
  congr 1
  funext j k
  have p:=k.isLt
  unfold marker
  rw [eq _ (by omega) (by omega)]

end
end C186AS
