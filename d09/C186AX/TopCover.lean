module
public import C186AX.TypicalSupply

@[expose] public section


/-! Intersect true whole-window top coverage with typical bottom supply
on the very same marker cloud. The lower bound spends the bottom
failure probability, not an artificial product of nested levels. -/
namespace C186AX
open Set MeasureTheory ProbabilityTheory C186AR C186AS C186AW
open scoped Classical ENNReal BigOperators
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

def topSite {H : ℕ} (a : ℤ) (j : Fin 3) (i : Fin H) : ℤ :=
  a+(j.val:ℤ)*(H:ℤ)-(H:ℤ)+(i.val:ℤ)

private theorem top_site_injective (H : ℕ) (a : ℤ) :
    Function.Injective (fun p : Σ _ : Fin 3, Fin H=>topSite a p.1 p.2) := by
  rintro ⟨j,i⟩ ⟨k,h⟩ he
  change topSite a j i=topSite a k h at he
  have ih : (i.val:ℤ)<H := by exact_mod_cast i.isLt
  have hh : (h.val:ℤ)<H := by exact_mod_cast h.isLt
  have cmp (j k : Fin 3) (i h : Fin H) (ih : (i.val:ℤ)<H) (e : j.val<k.val) :
      topSite a j i<topSite a k h := by
    have e' : (j.val:ℤ)+1≤k.val := by exact_mod_cast (Nat.succ_le_of_lt e)
    have E := mul_le_mul_of_nonneg_right e' (by positivity : (0:ℤ)≤H)
    unfold topSite
    linarith
  rcases lt_trichotomy j.val k.val with lt|eq|gt
  · exact ((cmp j k i h ih lt).ne he).elim
  · have := Fin.ext eq
    subst k
    unfold topSite at he
    have e : i.val=h.val := by omega
    obtain rfl : i=h := Fin.ext e
    rfl
  · exact ((cmp k j h i hh gt).ne he.symm).elim

def topRead (H : ℕ) (a : ℤ) (u : Geometry) (j : Fin 3) (i : Fin H) :=
  u (topSite a j i)

def topChunk (H : ℕ) (ρ : UnitRate) (j : Fin 3) : Set (Fin H→ℝ) :=
  if j=1 then emptyChunk ρ else (emptyChunk ρ)ᶜ

def topCover (C : Config R) (H : ℕ) (a : ℤ) : Set Geometry :=
  topRead H a ⁻¹' Set.univ.pi (topChunk H (C.rates (Fin.last R)))

private theorem top_read_meas (H : ℕ) (a : ℤ) : Measurable (topRead H a) :=
  Measurable.of_eval fun _=>Measurable.of_eval fun _=>measurable_pi_apply _

theorem top_cover_meas (C : Config R) (H : ℕ) (a : ℤ) : MeasurableSet (topCover C H a) := by
  apply top_read_meas
  apply MeasurableSet.pi Set.countable_univ
  intro i _
  unfold topChunk
  split
  · exact empty_chunk_meas _
  · exact (empty_chunk_meas _).compl

private theorem top_cover_mass (C : Config R) (H : ℕ) (a : ℤ) :
    uniformLine (topCover C H a)=
      ENNReal.ofReal ((1-(C.rates (Fin.last R):ℝ))^H*
        (1-(1-(C.rates (Fin.last R):ℝ))^H)^2) := by
  let ρ := C.rates (Fin.last R)
  let W := Set.univ.pi (topChunk H ρ)
  have mW : MeasurableSet W := by
    apply MeasurableSet.pi Set.countable_univ
    intro i _
    unfold topChunk
    split
    · exact empty_chunk_meas _
    · exact (empty_chunk_meas _).compl
  change uniformLine (topRead H a ⁻¹' W)=_
  rw [←Measure.map_apply (top_read_meas H a) mW]
  change (uniformLine.map (fun u j i=>u (topSite a j i))) W=_
  rw [native_chunk_read_law _ (top_site_injective H a)]
  change (Measure.infinitePi (fun _ : Fin 3=>iid (Fin H) unitUniform)) W=_
  rw [Measure.infinitePi_eq_pi]
  unfold W
  rw [Measure.pi_pi,Fin.prod_univ_three]
  rw [show topChunk H ρ 0=(emptyChunk ρ)ᶜ from rfl,show topChunk H ρ 1=emptyChunk ρ from rfl,
      show topChunk H ρ 2=(emptyChunk ρ)ᶜ from rfl]
  rw [measure_compl (empty_chunk_meas _) (measure_ne_top _ _),measure_univ,empty_chunk_mass]
  let q : ℝ := (1-(ρ:ℝ))^H
  have z : 0≤q := pow_nonneg (sub_nonneg.mpr ρ.2.2) _
  have l : q≤1 := pow_le_one₀ (sub_nonneg.mpr ρ.2.2) (by linarith [ρ.2.1])
  rw [←ENNReal.ofReal_pow (sub_nonneg.mpr ρ.2.2),←ENNReal.ofReal_one,←ENNReal.ofReal_sub _ z]
  change ENNReal.ofReal (1-q)*ENNReal.ofReal q*ENNReal.ofReal (1-q)=ENNReal.ofReal (q*(1-q)^2)
  rw [←ENNReal.ofReal_mul (sub_nonneg.mpr l),
    ←ENNReal.ofReal_mul (mul_nonneg (sub_nonneg.mpr l) z)]
  congr 1
  ring

def topCoverFloor : ℝ := Real.exp (-2)*(1-Real.exp (-1))^2

theorem top_cover_floor_pos : 0<topCoverFloor := by
  unfold topCoverFloor
  have h := sub_pos.mpr (Real.exp_lt_one_iff.mpr (show (-1:ℝ)<0 by norm_num))
  positivity

theorem top_cover_probability (C : Config R) {H : ℕ} (H2 : 1<H) (a : ℤ)
    (rate : (C.rates (Fin.last R):ℝ)=1/(H:ℝ)) :
    ENNReal.ofReal topCoverFloor≤uniformLine (topCover C H a) := by
  rw [top_cover_mass,rate]
  apply ENNReal.ofReal_le_ofReal
  obtain ⟨l,h⟩ := reciprocal_empty_bounds H2
  unfold topCoverFloor
  apply mul_le_mul l
  · have m := sub_le_sub_left h 1
    have p : 0≤1-Real.exp (-1) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by norm_num))
    exact pow_le_pow_left₀ p m 2
  · positivity
  · exact (Real.exp_nonneg _).trans l

/-- The event uses real enclosing walls, not an anchor at the window edge. -/
theorem top_cover_exact_root (C : Config R) (H : ℕ) (a : ℤ) {u : Geometry}
    (good : u∈topCover C H a) :
    ∃ l r : ℤ, a-(H:ℤ)≤l ∧ l<a ∧ a+(H:ℤ)≤r ∧ r<a+2*(H:ℤ) ∧
      ∀ x∈Ico a (a+(H:ℤ)),rootAt C u x=some (l,r) := by
  let ρ := C.rates (Fin.last R)
  have test (j : Fin 3) : topRead H a u j∈topChunk H ρ j := Set.mem_univ_pi.mp good j
  have side (j : Fin 3) (ne : j≠1) : ∃ i : Fin H,marker ρ u (topSite a j i)=true := by
    have e := test j
    rw [topChunk,ite_eq_right ne] at e
    simp only [Set.mem_compl_iff,emptyChunk,Set.mem_univ_pi,Set.mem_Ioi,not_forall,not_lt,topRead] at e
    obtain ⟨i,hi⟩ := e
    exact ⟨i,by simp [marker,hi]⟩
  obtain ⟨il,hl⟩ := side 0 (by decide)
  obtain ⟨ir,hr⟩ := side 2 (by decide)
  let L := topSite a 0 il
  let U := topSite a 2 ir
  have Ql : a-(H:ℤ)≤L ∧ L<a := by
    have hh : (il.val:ℤ)<H := by exact_mod_cast il.isLt
    simp [L,topSite]; omega
  have Qr : a+(H:ℤ)≤U ∧ U<a+2*(H:ℤ) := by
    have hh : (ir.val:ℤ)<H := by exact_mod_cast ir.isLt
    norm_num [U,topSite]; omega
  have Hpos : (0:ℤ)<H := by
    exact_mod_cast (Nat.zero_lt_of_lt il.isLt)
  have central (x : ℤ) (s : a≤x) (t : x<a+(H:ℤ)) : marker ρ u x=false := by
    let i : Fin H := ⟨(x-a).toNat,by omega⟩
    have e : (i.val:ℤ)=x-a := Int.toNat_of_nonneg (by omega)
    have f : topSite a (1:Fin 3) i=x := by norm_num [topSite,e]
    have v : topRead H a u 1∈emptyChunk ρ := test 1
    have v := Set.mem_univ_pi.mp v i
    change (ρ:ℝ)<u (topSite a 1 i) at v
    rw [f] at v
    simp [marker,not_le.mpr v]
  obtain ⟨l,r,br⟩ := brackets_of_two_rays (marker ρ u) (x:=a)
    Ql.2.le (by omega : a<U) hl hr
  obtain ⟨la,ar,lm,rm,nm⟩ := br
  have ll : L≤l := by
    by_contra! e
    have n := nm L e (Ql.2.trans ar)
    exact Bool.false_ne_true (n ▸ hl)
  have rr : r≤U := by
    by_contra! e
    have n := nm U (la.trans_lt (by omega : a<U)) e
    exact Bool.false_ne_true (n ▸ hr)
  have lg : l<a := by
    by_contra! e
    have n := central l e (by omega)
    exact Bool.false_ne_true (n ▸ lm)
  have rg : a+(H:ℤ)≤r := by
    by_contra! e
    have n := central r ar.le e
    exact Bool.false_ne_true (n ▸ rm)
  refine ⟨l,r,Ql.1.trans ll,lg,rg,rr.trans_lt Qr.2,?_⟩
  intro x xw
  exact cellAt_some.mpr ⟨lg.le.trans xw.1,xw.2.trans_le rg,lm,rm,nm⟩

/-- At positive native depth the top rate is the original 1/H. -/
theorem original_top_threshold {H S R : ℕ} (S0 : 0<S) (SH : S≤H) (R0 : 0<R) :
    (actualThreshold S0 SH R (Fin.last R):ℝ)=1/(H:ℝ) := by
  change 1/markerLength H S R (Fin.last R)=_
  unfold markerLength
  have d : (R:ℝ)≠0 := by exact_mod_cast R0.ne'
  have s : (S:ℝ)≠0 := by exact_mod_cast S0.ne'
  rw [show ((Fin.last R).val:ℝ)=(R:ℝ) from rfl,div_self d,Real.rpow_one,mul_div_cancel₀ _ s]

/-- The top event and the complements of every window failure are
intersected in the one true cloud. Loss is the sum of absolute
failure probabilities, with no top/bottom independence hypothesis. -/
theorem top_and_window_supply {J : Type*} [Fintype J] (C : Config R)
    {H : ℕ} (H2 : 1<H) (a : ℤ) (w : J→ℤ) (N : J→ℕ) (S2 : 1<C.width)
    (rate : (C.rates (Fin.last R):ℝ)=1/(H:ℝ)) (runs : ∀ j,0<N j/(3*C.width)) :
    ENNReal.ofReal topCoverFloor -
      (∑ j,ENNReal.ofReal (1/(prefixFraction^2*((N j/(3*C.width):ℕ):ℝ)))) ≤
      uniformLine (topCover C H a \ ⋃ j,windowFailure C (w j) (N j)) := by
  have loss := (measure_iUnion_fintype_le uniformLine (fun j=>windowFailure C (w j) (N j))).trans
    (Finset.sum_le_sum fun j _=>window_failure_bound C S2 (w j) (N j) (runs j))
  exact (tsub_le_tsub (top_cover_probability C H2 a rate) loss).trans le_measure_sdiff

/-- The disjoint prefixes certified by each contained window all have the
same actual parent root. This says nothing yet about the protected weight
of that root's intermediate child tree. -/
theorem covered_windows_share_root {J : Type*} (C : Config R) (H : ℕ) (a : ℤ)
    (w : J→ℤ) (N : J→ℕ) (left : ∀ j,a≤w j)
    (right : ∀ j,w j+(N j:ℤ)≤a+(H:ℤ)) {u : Geometry}
    (good : u∈topCover C H a \ ⋃ j,windowFailure C (w j) (N j)) :
    ∃ l r : ℤ, a-(H:ℤ)≤l ∧ l<a ∧ a+(H:ℤ)≤r ∧ r<a+2*(H:ℤ) ∧
      ∀ j,∃ m : ℕ, prefixFraction*((N j/(3*C.width):ℕ):ℝ)/2≤(m:ℝ) ∧
        ∃ s : Fin m→ℤ,Function.Injective s ∧
          (∀ i,CompletePrefix C u (s i) ∧ w j≤s i ∧ s i+(C.width:ℤ)≤w j+(N j:ℤ) ∧
            rootAt C u (s i)=some (l,r)) ∧
          (∀ i k, i≠k→Disjoint (Ico (s i) (s i+(C.width:ℤ))) (Ico (s k) (s k+(C.width:ℤ)))) := by
  obtain ⟨l,r,ll,la,rr,ra,root⟩ := top_cover_exact_root C H a good.1
  refine ⟨l,r,ll,la,rr,ra,?_⟩
  intro j
  have g : u∉windowFailure C (w j) (N j) := fun e=>good.2 (Set.mem_iUnion.mpr ⟨j,e⟩)
  obtain ⟨m,hm,s,injs,hs,hd⟩ := window_has_prefix_supply C (w j) (N j) u g
  refine ⟨m,hm,s,injs,?_,hd⟩
  intro i
  obtain ⟨cp,wl,wr⟩ := hs i
  have p : (0:ℤ)<C.width := by exact_mod_cast C.positiveWidth
  exact ⟨cp,wl,wr,root (s i) ⟨(left j).trans wl,by have := right j;omega⟩⟩

end
end C186AX
