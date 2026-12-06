module
public import C186AW.Activation

@[expose] public section


/-! Sample complete prefixes from disjoint length-3S runs of the original
longitudinal marker cloud. The last marker in the first S sites wins if
the second S sites are marker-free. The third S sites are not queried. -/
namespace C186AX
open Set MeasureTheory ProbabilityTheory C186AR C186AS C186AW
open scoped Classical ENNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

abbrev RunRead (S : ℕ) := Bool → Fin S → ℝ

def runBase (S : ℕ) (a : ℤ) (k : ℕ) : ℤ := a+(k:ℤ)*(3*(S:ℤ))

def runSite {S : ℕ} (a : ℤ) (k : ℕ) (h : Bool) (i : Fin S) : ℤ :=
  runBase S a k + (if h then (S:ℤ) else 0)+(i.val:ℤ)

private theorem run_site_injective {S n : ℕ} (a : ℤ) :
    Function.Injective (fun p : Σ _ : Fin n, Σ _ : Bool, Fin S =>
      runSite a p.1.val p.2.1 p.2.2) := by
  rintro ⟨k,h,i⟩ ⟨l,j,v⟩ eq
  change runBase S a k.val + (if h then (S:ℤ) else 0)+(i.val:ℤ) =
    runBase S a l.val + (if j then (S:ℤ) else 0)+(v.val:ℤ) at eq
  have si : (i.val:ℤ)<S := by exact_mod_cast i.isLt
  have sv : (v.val:ℤ)<S := by exact_mod_cast v.isLt
  have np : (0:ℤ)≤3*(S:ℤ) := by positivity
  have compare (k l : ℕ) (a : ℤ) {u v : ℤ}
      (ku : k<l) (u0 : u<3*(S:ℤ)) (v0 : 0≤v) :
      runBase S a k+u < runBase S a l+v := by
    have hh : (k:ℤ)+1≤l := by exact_mod_cast (Nat.succ_le_of_lt ku)
    have hh := mul_le_mul_of_nonneg_right hh np
    unfold runBase
    linarith
  let u : ℤ := (if h then (S:ℤ) else 0)+(i.val:ℤ)
  let w : ℤ := (if j then (S:ℤ) else 0)+(v.val:ℤ)
  have ub : 0≤u ∧ u<3*(S:ℤ) := by cases h <;> simp [u] <;> omega
  have wb : 0≤w ∧ w<3*(S:ℤ) := by cases j <;> simp [w] <;> omega
  have same : runBase S a k.val+u = runBase S a l.val+w := by
    dsimp [u,w]
    linarith
  have hkl : k.val=l.val := by
    by_contra ne
    rcases lt_or_gt_of_ne ne with lt|gt
    · exact (compare k.val l.val a lt ub.2 wb.1).ne same
    · exact (compare l.val k.val a gt wb.2 ub.1).ne same.symm
  have ff : k=l := Fin.ext hkl
  subst l
  have hj : h=j := by cases h <;> cases j <;> simp_all <;> omega
  subst j
  have iv : i=v := Fin.ext (by omega)
  subst v
  rfl

def runRead (S : ℕ) (a : ℤ) (k : ℕ) (u : Geometry) : RunRead S :=
  fun h i=>u (runSite a k h i)

private theorem run_read_meas (S : ℕ) (a : ℤ) (k : ℕ) : Measurable (runRead S a k) :=
  Measurable.of_eval fun _=>Measurable.of_eval fun _=>measurable_pi_apply _

/-- Group a true injective read of the iid spatial field into disjoint
chunks, without assuming any new independent randomness. -/
theorem native_chunk_read_law {I J : Type*} (site : I→J→ℤ)
    (inj : Function.Injective (fun p : Σ _ : I, J=>site p.1 p.2)) :
    uniformLine.map (fun u i j=>u (site i j))=iid I (iid J unitUniform) := by
  let f (p : Σ _ : I, J) := site p.1 p.2
  let e := MeasurableEquiv.piCurry (fun (_ : I) (_ : J)=>ℝ)
  have m : Measurable (fun (u : Geometry) (i : Σ _ : I, J)=>u (f i)) :=
    Measurable.of_eval fun _=>measurable_pi_apply _
  have E : (fun (u : Geometry) i j=>u (site i j))=e ∘ (fun (u : Geometry) (i : Σ _ : I, J)=>u (f i)) := rfl
  rw [E,←Measure.map_map e.measurable m]
  change Measure.map e ((iid ℤ unitUniform).map (fun u i=>u (f i)))=_
  rw [iid_read unitUniform (f:=f) inj]
  exact Measure.infinitePi_map_piCurry (fun (_ : I) (_ : J)=>unitUniform)

private theorem run_read_law (S n : ℕ) (a : ℤ) :
    uniformLine.map (fun u (k : Fin n)=>runRead S a k.val u)=iid (Fin n) (iid Bool (iid (Fin S) unitUniform)) := by
  let d := MeasurableEquiv.piCurry (fun (_ : Bool) (_ : Fin S)=>ℝ)
  let F (r : Fin n→(Σ _ : Bool, Fin S)→ℝ) (k : Fin n) := d (r k)
  let read (u : Geometry) (k : Fin n) (j : Σ _ : Bool, Fin S) := u (runSite a k.val j.1 j.2)
  have mF : Measurable F := Measurable.of_eval fun _=>d.measurable.comp (measurable_pi_apply _)
  have mr : Measurable read := Measurable.of_eval fun _=>Measurable.of_eval fun _=>measurable_pi_apply _
  have E : (fun (u : Geometry) (k : Fin n)=>runRead S a k.val u)=F ∘ read := rfl
  rw [E,←Measure.map_map mF mr,native_chunk_read_law _ (run_site_injective a)]
  unfold iid
  rw [show F=(fun (w : Fin n→(Σ _ : Bool, Fin S)→ℝ) i=>d (w i)) from rfl,
      Measure.infinitePi_map_pi _ (fun _=>d.measurable)]
  congr 1
  funext i
  exact Measure.infinitePi_map_piCurry (fun (_ : Bool) (_ : Fin S)=>unitUniform)

def emptyChunk {S : ℕ} (ρ : UnitRate) : Set (Fin S→ℝ) :=
  Set.univ.pi (fun _=>Ioi (ρ:ℝ))

theorem empty_chunk_meas {S : ℕ} (ρ : UnitRate) : MeasurableSet (emptyChunk (S:=S) ρ) := by
  change MeasurableSet (Set.univ.pi (fun _ : Fin S=>Ioi (ρ:ℝ)))
  exact MeasurableSet.pi Set.countable_univ fun _ _=>measurableSet_Ioi

theorem empty_chunk_mass (S : ℕ) (ρ : UnitRate) :
    iid (Fin S) unitUniform (emptyChunk ρ)=(ENNReal.ofReal (1-(ρ:ℝ)))^S := by
  unfold iid
  rw [Measure.infinitePi_eq_pi]
  change Measure.pi (fun _ : Fin S=>unitUniform) (Set.univ.pi (fun _=>Ioi (ρ:ℝ)))=_
  rw [Measure.pi_pi]
  simp [unitUniform_noMarker]

def runGood {S : ℕ} (ρ : UnitRate) (r : RunRead S) : Prop :=
  r false ∉ (emptyChunk ρ) ∧ r true ∈ (emptyChunk ρ)

private theorem run_good_meas {S : ℕ} (ρ : UnitRate) :
    MeasurableSet {r : RunRead S | runGood ρ r} := by
  have e : {r : RunRead S | runGood ρ r}=
      ((fun r : RunRead S=>r false) ⁻¹' emptyChunk ρ)ᶜ ∩ (fun r : RunRead S=>r true) ⁻¹' emptyChunk ρ := rfl
  rw [e]
  exact ((measurable_pi_apply false) (empty_chunk_meas ρ)).compl.inter
    ((measurable_pi_apply true) (empty_chunk_meas ρ))

private theorem run_decide_meas (S : ℕ) (ρ : UnitRate) :
    Measurable (fun r : RunRead S=>decide (runGood ρ r)) := by
  have e : (fun r : RunRead S=>decide (runGood ρ r))=
      (fun r : RunRead S=>if r ∈ {w : RunRead S | runGood ρ w} then true else false) := by
    funext r
    simp
  rw [e]
  exact Measurable.ite (run_good_meas ρ) measurable_const measurable_const

def runRate (S : ℕ) (ρ : UnitRate) : UnitRate :=
  ⟨(1-(1-(ρ:ℝ))^S)*(1-(ρ:ℝ))^S, by
    have q0 : 0≤1-(ρ:ℝ) := sub_nonneg.mpr ρ.2.2
    have q1 : 1-(ρ:ℝ)≤1 := by linarith [ρ.2.1]
    have p0 : 0≤(1-(ρ:ℝ))^S := pow_nonneg q0 _
    have p1 : (1-(ρ:ℝ))^S≤1 := pow_le_one₀ q0 q1
    exact ⟨mul_nonneg (sub_nonneg.mpr p1) p0, by calc
      _≤1*(1-(ρ:ℝ))^S := mul_le_mul_of_nonneg_right (by linarith) p0
      _≤1 := by simpa using p1⟩⟩

private theorem run_good_mass (S : ℕ) (ρ : UnitRate) :
    iid Bool (iid (Fin S) unitUniform) {r | runGood ρ r}=ENNReal.ofReal (runRate S ρ:ℝ) := by
  let Q := iid (Fin S) unitUniform
  let A (b : Bool) : Set (Fin S→ℝ) := if b then emptyChunk ρ else (emptyChunk ρ)ᶜ
  have eq : {r : RunRead S | runGood ρ r}=Set.univ.pi A := by
    ext r
    change runGood ρ r ↔ r ∈ Set.univ.pi A
    rw [Set.mem_univ_pi]
    constructor
    · intro g b
      cases b
      · exact g.1
      · exact g.2
    · intro g
      exact ⟨g false,g true⟩
  rw [eq]
  change Measure.infinitePi (fun _ : Bool=>Q) (Set.univ.pi A)=_
  rw [Measure.infinitePi_eq_pi,Measure.pi_pi,Fintype.prod_bool]
  simp only [show A false=(emptyChunk ρ)ᶜ from rfl,show A true=emptyChunk ρ from rfl]
  rw [measure_compl (empty_chunk_meas ρ) (measure_ne_top _ _),measure_univ,
    show Q (emptyChunk ρ)=(ENNReal.ofReal (1-(ρ:ℝ)))^S from empty_chunk_mass _ _,
    ←ENNReal.ofReal_pow (sub_nonneg.mpr ρ.2.2)]
  rw [←ENNReal.ofReal_one,←ENNReal.ofReal_sub _ (pow_nonneg (sub_nonneg.mpr ρ.2.2) _)]
  rw [←ENNReal.ofReal_mul (pow_nonneg (sub_nonneg.mpr ρ.2.2) _)]
  -- `prod_bool` enumerates the two independent halves.
  first | rfl | rw [mul_comm]; rfl

def bottomRun (C : Config R) (a : ℤ) (k : ℕ) (u : Geometry) : Bool :=
  decide (runGood (C.rates 0) (runRead C.width a k u))

theorem bottom_run_measurable (C : Config R) (a : ℤ) (k : ℕ) :
    Measurable (bottomRun C a k) :=
  (run_decide_meas _ _).comp (run_read_meas _ _ _)

private theorem run_flag_law (S : ℕ) (ρ : UnitRate) :
    (iid Bool (iid (Fin S) unitUniform)).map (fun r=>decide (runGood ρ r))=startCoin (runRate S ρ) := by
  let M := iid Bool (iid (Fin S) unitUniform)
  let f : RunRead S→Bool := fun r=>decide (runGood ρ r)
  have m : Measurable f := run_decide_meas S ρ
  let _ : IsProbabilityMeasure (M.map f) := (Measure.isProbabilityMeasure_map_iff m.aemeasurable).mpr inferInstance
  have e : (M.map f) {true}=(startCoin (runRate S ρ)) {true} := by
    rw [Measure.map_apply m (measurableSet_singleton _)]
    have E : f ⁻¹' {true}={r | runGood ρ r} := by
      ext r
      simp [f]
    rw [E]
    change iid Bool (iid (Fin S) unitUniform) {r | runGood ρ r}=_
    rw [run_good_mass]
    have h := startCoin_true (runRate S ρ)
    rw [measureReal_def] at h
    rw [←h,ENNReal.ofReal_toReal (measure_ne_top _ _)]
  apply Measure.ext_of_singleton
  intro y
  cases y
  · have f' : ({false}:Set Bool)={true}ᶜ := by ext b; cases b <;> simp
    rw [f',measure_compl (measurableSet_singleton _) (measure_ne_top _ _),
      measure_compl (measurableSet_singleton _) (measure_ne_top _ _),measure_univ,measure_univ,e]
  · exact e

/-- Exact Bernoulli product law of native disjoint-run successes. No
independent layer, bottom redraw, or assumption about the top is used. -/
theorem bottom_run_product (C : Config R) (a : ℤ) (n : ℕ) :
    uniformLine.map (fun u (k : Fin n)=>bottomRun C a k.val u)=
      Measure.pi (fun _ : Fin n=>startCoin (runRate C.width (C.rates 0))) := by
  let f (r : RunRead C.width) : Bool := decide (runGood (C.rates 0) r)
  have mf : Measurable f := run_decide_meas _ _
  have mg : Measurable (fun u (k : Fin n)=>runRead C.width a k.val u) :=
    Measurable.of_eval fun _=>run_read_meas _ _ _
  have e : (fun u (k : Fin n)=>bottomRun C a k.val u)=
      (fun r (k : Fin n)=>f (r k)) ∘ (fun u (k : Fin n)=>runRead C.width a k.val u) := rfl
  have mF : Measurable (fun (r : Fin n→RunRead C.width) (k : Fin n)=>f (r k)) :=
    Measurable.of_eval fun k=>mf.comp (measurable_pi_apply k)
  rw [e,←Measure.map_map mF mg, run_read_law]
  change (Measure.infinitePi (fun _ : Fin n=>iid Bool (iid (Fin C.width) unitUniform))).map
    (fun r k=>f (r k))=_
  rw [Measure.infinitePi_map_pi _ (fun _=>mf), Measure.infinitePi_eq_pi]
  congr 1
  funext k
  exact run_flag_law _ _

def firstMarkers (C : Config R) (a : ℤ) (k : ℕ) (u : Geometry) : Finset (Fin C.width) :=
  Finset.univ.filter fun i=>bottomMark C u (runSite a k false i)=true

private theorem bottom_run_nonempty (C : Config R) (a : ℤ) (k : ℕ) (u : Geometry)
    (g : bottomRun C a k u=true) : (firstMarkers C a k u).Nonempty := by
  rw [bottomRun,decide_eq_true_eq] at g
  have H := g.1
  simp only [emptyChunk,Set.mem_univ_pi,Set.mem_Ioi,not_forall,not_lt,runRead] at H
  obtain ⟨i,hi⟩ := H
  exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp [bottomMark,marker,hi]⟩⟩

/-- The selected start is from the actual uniforms, not a prescribed start.
Choosing the last first-third marker makes all later sites in its
S-prefix free of markers on a successful run. -/
def bottomChosen (C : Config R) (a : ℤ) (k : ℕ) (u : Geometry) : ℤ :=
  if h : (firstMarkers C a k u).Nonempty then runSite a k false ((firstMarkers C a k u).max' h)
  else runBase C.width a k

theorem bottom_run_certifies (C : Config R) (a : ℤ) (k : ℕ) (u : Geometry)
    (g : bottomRun C a k u=true) :
    let s := bottomChosen C a k u
    CompletePrefix C u s ∧ runBase C.width a k≤s ∧ s+(C.width:ℤ)≤runBase C.width a (k+1) := by
  let M := firstMarkers C a k u
  let h : M.Nonempty := bottom_run_nonempty C a k u g
  let i := M.max' h
  let b := runBase C.width a k
  have ig : i∈M := Finset.max'_mem _ _
  have st : bottomMark C u (runSite a k false i)=true := (Finset.mem_filter.mp ig).2
  have is : (i.val:ℤ)<C.width := by exact_mod_cast i.isLt
  have ch : bottomChosen C a k u=b+(i.val:ℤ) := by
    unfold bottomChosen
    rw [dite_eq_left h]
    change runSite a k false i=b+(i.val:ℤ)
    simp [runSite,b]
  dsimp only
  rw [ch]
  refine ⟨⟨?_,?_⟩,by omega,?_⟩
  · simpa [runSite,b] using st
  · intro z hz
    change b+(i.val:ℤ)<z ∧ z<b+(i.val:ℤ)+(C.width:ℤ) at hz
    by_cases zl : z<b+(C.width:ℤ)
    · let j : Fin C.width := ⟨(z-b).toNat,by omega⟩
      have jz : (j.val:ℤ)=z-b := Int.toNat_of_nonneg (by omega)
      have zj : runSite a k false j=z := by simp [runSite,←show b=runBase C.width a k from rfl,jz]
      cases t : bottomMark C u z
      · rfl
      · have jm : j∈M := Finset.mem_filter.mpr ⟨Finset.mem_univ _,zj.symm ▸ t⟩
        have hm := Finset.le_max' M j jm
        change j.val ≤ i.val at hm
        omega
    · let j : Fin C.width := ⟨(z-b-(C.width:ℤ)).toNat,by omega⟩
      have jz : (j.val:ℤ)=z-b-(C.width:ℤ) := Int.toNat_of_nonneg (by omega)
      have zj : runSite a k true j=z := by simp [runSite,←show b=runBase C.width a k from rfl,jz]
      rw [bottomRun,decide_eq_true_eq] at g
      have m := Set.mem_univ_pi.mp g.2 j
      change (C.rates 0:ℝ)<u (runSite a k true j) at m
      rw [zj] at m
      simp [bottomMark,marker,not_le.mpr m]
  · have e : runBase C.width a (k+1)=b+3*(C.width:ℤ) := by
      simp only [runBase,b,Nat.cast_add,Nat.cast_one]
      ring
    rw [e]
    omega

def bottomRuns (C : Config R) (a : ℤ) (n : ℕ) (u : Geometry) : Finset (Fin n) :=
  Finset.univ.filter fun k=>bottomRun C a k.val u=true

/-- One valid disjoint full prefix per successful run, on actual sites
in the physical window. A partial run at its right edge is not counted. -/
theorem bottom_run_prefixes (C : Config R) (a : ℤ) (n N : ℕ) (fits : n*(3*C.width)≤N) (u : Geometry) :
    ∃ s : (bottomRuns C a n u) → ℤ, Function.Injective s ∧
      (∀ i, CompletePrefix C u (s i) ∧ a≤s i ∧ s i+(C.width:ℤ)≤a+(N:ℤ)) ∧
      (∀ i j, i≠j → Disjoint (Ico (s i) (s i+(C.width:ℤ))) (Ico (s j) (s j+(C.width:ℤ)))) := by
  let s (i : bottomRuns C a n u) := bottomChosen C a i.1.val u
  have h (i : bottomRuns C a n u) := bottom_run_certifies C a i.1.val u (Finset.mem_filter.mp i.2).2
  have B : Monotone (runBase C.width a) := by
    intro k l kl
    unfold runBase
    have klz : (k:ℤ)≤(l:ℤ) := by exact_mod_cast kl
    have nneg : (0:ℤ)≤3*(C.width:ℤ) := by positivity
    exact add_le_add_right (mul_le_mul_of_nonneg_right klz nneg) _
  have si : Function.Injective s := by
    intro i j he
    apply Subtype.ext
    apply Fin.ext
    by_contra ne
    have pos : (0:ℤ)<C.width := by exact_mod_cast C.positiveWidth
    rcases lt_or_gt_of_ne ne with lt|gt
    · have W := (h i).2.2.trans ((B (Nat.succ_le_of_lt lt)).trans (h j).2.1)
      change s i+(C.width:ℤ)≤s j at W
      omega
    · have W := (h j).2.2.trans ((B (Nat.succ_le_of_lt gt)).trans (h i).2.1)
      change s j+(C.width:ℤ)≤s i at W
      omega
  refine ⟨s,si,?_,fun i j ne=>distinct_complete_prefix_disjoint C u (h i).1 (h j).1 (fun e=>ne (si e))⟩
  intro i
  have left : a≤runBase C.width a i.1.val := by
    have p := B (Nat.zero_le i.1.val)
    simpa [runBase] using p
  have right : runBase C.width a n≤a+(N:ℤ) := by
    unfold runBase
    have h : (n:ℤ)*(3*(C.width:ℤ))≤N := by exact_mod_cast fits
    omega
  exact ⟨(h i).1,left.trans (h i).2.1,(h i).2.2.trans ((B (Nat.succ_le_of_lt i.1.isLt)).trans right)⟩

end
end C186AX
