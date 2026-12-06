module
public import C186AQ.Contact

@[expose] public section


/-! Finite physical schedule in chronological order. The later stack
runs on its own innovations; its contact bound is for a whole box, and
does not require independent contaminations of different boxes. -/
noncomputable section
namespace C186AQ
open Classical Finset C186AL C186F
set_option maxHeartbeats 2800000
set_option backward.isDefEq.respectTransparency false

structure Layer where
  World : Type
  finite : Fintype World
  mass : World→ℝ
  good : @law World finite mass
  paint : World→ℕ→Option Bool
  risk : ℕ→ℝ
  risk_nonneg : ∀ M,0≤risk M
  contact : ∀ a M,@ex World finite mass (fun z=>bitWeight (hit a M (paint z)))≤risk M

def sparseLayer {N L : ℕ} (Lpos : 0<L) {δ p b η : ℝ}
    (p0 : 0≤p) (p1 : p<1) (b0 : 0<b) (b1 : b<1) (η0 : 0≤η)
    (low : p≤δ) (high : δ≤1) (geometry : Starts N→Forest (Fin N) p)
    (bits : Starts N×Starts N→Fin N→ℕ→Bool) : Layer := by
  let ρ := (1:ℝ)/L
  have ll : (1:ℝ)≤(L:ℝ) := by exact_mod_cast Lpos
  have ρ0 : 0≤ρ := by unfold ρ; positivity
  have ρ1 : ρ≤1 := (div_le_one (by positivity : (0:ℝ)<L)).mpr ll
  exact {
    World := Starts N×Starts N
    finite := inferInstance
    mass := sparseMass (δ:=δ) ρ p0 p1 b0 b1 η0 geometry
    good := sparse_mass_law ρ0 ρ1 p0 p1 b0 b1 η0 low high geometry
    paint := fun z=>paintPrefix L z.1 z.2 (bits z)
    risk := fun M=>δ*(1+(M:ℝ)*ρ)
    risk_nonneg := fun M=>mul_nonneg (p0.trans low) (by positivity)
    contact := fun a M=>actual_sparse_contact ρ0 ρ1 p0 p1 b0 b1 η0 low high geometry bits L a M
  }

def denseLayer {N : ℕ} {θ : ℝ} (θ0 : 0≤θ) (θ1 : θ≤1)
    (T : ℕ) (bits : Starts N→Fin N→ℕ→Bool) : Layer where
  World := Starts N
  finite := inferInstance
  mass := startsMass N θ
  good := starts_law θ0 θ1
  paint := fun z=>paintPrefix T z (fun _=>true) (bits z)
  risk := fun M=>((T+M:ℕ):ℝ)*θ
  risk_nonneg := fun _=>by positivity
  contact := fun a M=>actual_dense_contact θ0 θ1 bits T a M

variable {n : ℕ} (Q : Fin n→Layer)
abbrev ScheduleWorld := ∀ i,(Q i).World
instance layerWorldFinite (i : Fin n) : Fintype (Q i).World := (Q i).finite

instance scheduleFinite : Fintype (ScheduleWorld Q) := inferInstance

def scheduleMass : ScheduleWorld Q→ℝ := independent (fun i=>(Q i).mass)

theorem schedule_mass_law : law (scheduleMass Q) :=
  independent_law _ (fun i=>(Q i).good)

def scheduleRisk (M : ℕ) : ℝ := ∑ i,(Q i).risk M

theorem schedule_risk_nonneg (M : ℕ) : 0≤scheduleRisk Q M :=
  sum_nonneg (fun i _=>(Q i).risk_nonneg M)

def writes (z : ScheduleWorld Q) (x : ℕ) : Finset (Fin n) :=
  univ.filter (fun i=>(Q i).paint (z i) x≠none)

def subsequent (z : ScheduleWorld Q) (x : ℕ) : Option Bool :=
  if h : (writes Q z x).Nonempty then
    let i := (writes Q z x).max' h
    (Q i).paint (z i) x
  else none

theorem subsequent_contact_exact (z : ScheduleWorld Q) (x : ℕ) :
    subsequent Q z x≠none ↔ ∃ i,(Q i).paint (z i) x≠none := by
  by_cases w : (writes Q z x).Nonempty
  · have yes := (mem_filter.mp (max'_mem _ w)).2
    rw [subsequent,dite_eq_left w]
    exact ⟨fun _=>⟨_,yes⟩,fun _=>yes⟩
  · rw [subsequent,dite_eq_right w]
    refine ⟨fun h=>(h rfl).elim,?_⟩
    rintro ⟨i,hi⟩
    exact (w ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩).elim

theorem subsequent_contact_bound (a M : ℕ) :
    ex (scheduleMass Q) (fun z=>bitWeight (hit a M (subsequent Q z)))≤scheduleRisk Q M := by
  have bound_point (z : ScheduleWorld Q) : bitWeight (hit a M (subsequent Q z))≤
      ∑ i,bitWeight (hit a M ((Q i).paint (z i))) := by
    by_cases h : ∃ j : Fin M,subsequent Q z (a+j.val)≠none
    · obtain ⟨j,hj⟩ := id h
      obtain ⟨i,hi⟩ := (subsequent_contact_exact Q z _).mp hj
      have q : ∃ k : Fin M,(Q i).paint (z i) (a+k.val)≠none := ⟨j,hi⟩
      have v := single_le_sum (f:=fun i=>bitWeight (hit a M ((Q i).paint (z i))))
        (fun i _=>by unfold bitWeight;split <;> norm_num) (mem_univ i)
      have hi : bitWeight (hit a M ((Q i).paint (z i)))=1 := by simp [hit,q,bitWeight]
      have h0 : bitWeight (hit a M (subsequent Q z))=1 := by simp [hit,h,bitWeight]
      simpa only [hi,h0] using v
    · simp [hit,h,bitWeight]
  apply (ex_mono (schedule_mass_law Q) bound_point).trans
  rw [ex_sum]
  apply sum_le_sum
  intro i _
  unfold scheduleMass
  rw [independent_marginal _ (fun i=>(Q i).good) i
     (fun z=>bitWeight (hit a M ((Q i).paint z)))]
  exact (Q i).contact a M

end C186AQ
