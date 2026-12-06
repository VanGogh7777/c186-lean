module
public import C186BE.Completions

@[expose] public section


/-! Actual original fixed-depth sparse marked layer. A shared top
marker isolates a tested half from the independently completed side.
The bound depends on the top scale: it is not the original
scale-uniform protected update estimate. -/
namespace C186BE
open Set MeasureTheory ProbabilityTheory C186AR C186AS C186AQ C186AX
open scoped Classical ENNReal C186AR C186AS symmDiff
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

def markedPast (a : ℤ) (z : ℤ → Option Bool) (i : ℕ) := z (a-(i:ℤ))

def markedFuture (b : ℤ) (z : ℤ → Option Bool) (i : ℕ) := z (b+(i:ℤ))

private theorem past_measurable (a : ℤ) : Measurable (markedPast a) :=
  Measurable.of_eval fun _=>measurable_pi_apply _

private theorem future_measurable (b : ℤ) : Measurable (markedFuture b) :=
  Measurable.of_eval fun _=>measurable_pi_apply _

private theorem all_root_walls (C : Config D) (Q₁ Q₀ : Measure (Grain C.width))
    [IsProbabilityMeasure Q₁] [IsProbabilityMeasure Q₀] :
    ∀ᵐ w ∂sparseWorldLaw C Q₁ Q₀,∀ x,∃ l r,rootAt C w.1 x=some (l,r) := by
  have F : ∀ᵐ u ∂uniformLine,∀ x : ℤ,∃ l r,rootAt C u x=some (l,r) := by
    filter_upwards [native_all_cells_finite (fun _ : Unit=>C.rates (Fin.last D))
      (fun _=>C.topPositive)] with u hu x
    obtain ⟨l,r,h⟩:=hu () x
    exact ⟨l,r,cellAt_some.mpr h⟩
  have h : MeasurePreserving Prod.fst (sparseWorldLaw C Q₁ Q₀) uniformLine := by
    refine ⟨measurable_fst,?_⟩
    unfold sparseWorldLaw
    rw [Measure.map_fst_prod,measure_univ,one_smul]
  exact h.quasiMeasurePreserving.ae F

private theorem root_right_le_wall (C : Config D) {u : Geometry} {k l r m : ℤ}
    (z : rootAt C u k=some (l,r))
    (mark : marker (C.rates (Fin.last D)) u m=true) (km : k<m) : r≤m := by
  obtain ⟨kl,kr,_,_,inside⟩ := cellAt_some.mp z
  by_contra! h
  have f := inside m (kl.trans_lt km) h
  rw [mark] at f
  contradiction

private theorem wall_le_root_left (C : Config D) {u : Geometry} {k l r m : ℤ}
    (z : rootAt C u k=some (l,r))
    (mark : marker (C.rates (Fin.last D)) u m=true) (mk : m≤k) : m≤l := by
  obtain ⟨_,kr,_,_,inside⟩ := cellAt_some.mp z
  by_contra! h
  have f := inside m h (mk.trans_lt kr)
  rw [mark] at f
  contradiction

/-- The actual marked left field, including its transparent entries,
cannot see a change on the other side of a shared enclosing top wall. -/
theorem native_past_barrier (C : Config D) {a h m : ℤ} (am : a<m) (mh : m≤h)
    (w v : SparseWorld C) (roots : ∀ x,∃ l r,rootAt C w.1 x=some (l,r))
    (mark : marker (C.rates (Fin.last D)) w.1 m=true) :
    markedPast a (renderSparse C w)=markedPast a (renderSparse C (splice C h w v)) := by
  funext i
  let x := a-(i:ℤ)
  have xm : x<m := by dsimp [x];omega
  have hside : ∀ k∈sleeve C.width x,k≤h := fun k hk=>
    (mem_sleeve.mp hk).1.trans (xm.le.trans mh)
  change renderSparse C w x=renderSparse C (splice C h w v) x
  apply render_eq_on_exact_sleeve
  · intro k hk
    simp only [splice,ite_eq_left (hside k hk)]
  · intro k hk
    obtain ⟨l,r,z⟩ := roots k
    have rr := root_right_le_wall C z mark ((mem_sleeve.mp hk).1.trans_lt xm)
    have wL := (cellAt_some.mp z).1
    apply anchoredFlag_closed_sleeve C z
    · intro j _ jr
      simp only [splice,ite_eq_left (jr.trans (rr.trans mh))]
    · simp only [splice,ite_eq_left (wL.trans (hside k hk))]
  · intro k hk
    simp only [splice,ite_eq_left (hside k hk)]

/-- On the right, the shared marker must occur before the entire
actual emission sleeve of the first tested site, not just before the site. -/
theorem native_future_barrier (C : Config D) {b h m : ℤ} (hm : h<m)
    (mb : m+(C.width:ℤ)≤b+1) (w v : SparseWorld C)
    (roots : ∀ x,∃ l r,rootAt C w.1 x=some (l,r))
    (mark : marker (C.rates (Fin.last D)) w.1 m=true) :
    markedFuture b (renderSparse C w)=markedFuture b (renderSparse C (splice C h v w)) := by
  funext i
  let x := b+(i:ℤ)
  have bx : b≤x := by dsimp [x];omega
  have hside : ∀ k∈sleeve C.width x,m≤k := by
    intro k hk
    have l := (mem_sleeve.mp hk).2
    omega
  change renderSparse C w x=renderSparse C (splice C h v w) x
  apply render_eq_on_exact_sleeve
  · intro k hk
    simp only [splice,ite_eq_right (not_le_of_gt (hm.trans_le (hside k hk)))]
  · intro k hk
    obtain ⟨l,r,z⟩ := roots k
    have ll := wall_le_root_left C z mark (hside k hk)
    apply anchoredFlag_closed_sleeve C z
    · intro j lj _
      simp only [splice,ite_eq_right (not_le_of_gt (hm.trans_le (ll.trans lj)))]
    · simp only [splice,ite_eq_right (not_le_of_gt (hm.trans_le ll))]
  · intro k hk
    simp only [splice,ite_eq_right (not_le_of_gt (hm.trans_le (hside k hk)))]

private def noTop (ρ : UnitRate) (a : ℤ) (m : ℕ) : Set Geometry :=
  (fun u (i : Fin m)=>u (a+1+(i:ℤ))) ⁻¹' emptyChunk ρ

private theorem noTop_measurable (ρ : UnitRate) (a : ℤ) (m : ℕ) :
    MeasurableSet (noTop ρ a m) :=
  (Measurable.of_eval (fun _=>measurable_pi_apply _)) (empty_chunk_meas ρ)

private theorem noTop_mass (ρ : UnitRate) (a : ℤ) (m : ℕ) :
    uniformLine (noTop ρ a m)=(ENNReal.ofReal (1-(ρ:ℝ)))^m := by
  let f := fun (i : Fin m)=>a+1+(i:ℤ)
  have inj : Function.Injective f := by
    intro i j e
    apply Fin.ext
    change a+1+(i:ℤ)=a+1+(j:ℤ) at e
    omega
  unfold noTop
  rw [←Measure.map_apply (Measurable.of_eval (fun _=>measurable_pi_apply _)) (empty_chunk_meas ρ)]
  change ((iid ℤ unitUniform).map (fun u i=>u (f i))) (emptyChunk ρ)=_
  rw [iid_read _ inj,empty_chunk_mass]

private theorem marker_of_good_gap {ρ : UnitRate} {a : ℤ} {m : ℕ} {u : Geometry}
    (good : u∉noTop ρ a m) :
    ∃ k : ℤ,a<k ∧ k≤a+(m:ℤ) ∧ marker ρ u k=true := by
  simp only [noTop,Set.mem_preimage,emptyChunk,Set.mem_univ_pi,Set.mem_Ioi,not_forall,not_lt] at good
  obtain ⟨i,q⟩ := good
  let k := a+1+(i:ℤ)
  have e : (i:ℤ)<m := by exact_mod_cast i.isLt
  refine ⟨k,by unfold k;omega,by unfold k;omega,?_⟩
  simp only [marker,decide_eq_true_eq]
  exact q

/-- Joint original and independently completed marked half-lines for
the exact native root-register world. Both marginals and the union
bound on disagreement use that world, including its marker masks.
At a fixed positive top rate this is exponential in buffer length. -/
theorem native_sparse_half_line_coupling (C : Config D) (Q₁ Q₀ : Measure (Grain C.width))
    [IsProbabilityMeasure Q₁] [IsProbabilityMeasure Q₀] {a h b : ℤ} (m : ℕ)
    (left : a+(m:ℤ)≤h) (right : h+(m:ℤ)+(C.width:ℤ)≤b+1) :
    let P := sparseWorldLaw C Q₁ Q₀
    let L := sparseLaw C Q₁ Q₀
    let A := fun (p : SparseWorld C×SparseWorld C)=> (markedPast a (renderSparse C p.1),
      markedFuture b (renderSparse C p.1))
    let B := fun (p : SparseWorld C×SparseWorld C)=> (markedPast a (renderSparse C (splice C h p.1 p.2)),
      markedFuture b (renderSparse C (splice C h p.2 p.1)))
    (P.prod P).map A=L.map (fun z=>(markedPast a z,markedFuture b z)) ∧
    (P.prod P).map B=(L.map (markedPast a)).prod (L.map (markedFuture b)) ∧
    (P.prod P) {p | A p≠B p}≤2*(ENNReal.ofReal (1-(C.rates (Fin.last D):ℝ)))^m := by
  dsimp only
  let P := sparseWorldLaw C Q₁ Q₀
  let M := P.prod P
  let f := markedPast a ∘ renderSparse C
  let g := markedFuture b ∘ renderSparse C
  let T : SparseWorld C×SparseWorld C→SparseWorld C×SparseWorld C :=
    fun z=>(splice C h z.1 z.2,splice C h z.2 z.1)
  have mf : Measurable f := (past_measurable a).comp (renderSparse_measurable C)
  have mg : Measurable g := (future_measurable b).comp (renderSparse_measurable C)
  have mt : Measurable T := (splice_measurable C h).prodMk ((splice_measurable C h).comp measurable_swap)
  have fst : M.map Prod.fst=P := by unfold M;rw [Measure.map_fst_prod,measure_univ,one_smul]
  refine ⟨?_,?_,?_⟩
  · let F := fun z=>(markedPast a z,markedFuture b z)
    have mF : Measurable F := (past_measurable a).prodMk (future_measurable b)
    change M.map (F ∘ renderSparse C ∘ Prod.fst)=(P.map (renderSparse C)).map F
    rw [←Measure.map_map mF ((renderSparse_measurable C).comp measurable_fst),
      ←Measure.map_map (renderSparse_measurable C) measurable_fst,fst]
  · change M.map (Prod.map f g ∘ T)=((P.map (renderSparse C)).map (markedPast a)).prod
        ((P.map (renderSparse C)).map (markedFuture b))
    have q := native_splice_product C Q₁ Q₀ h
    change M.map T=M at q
    rw [←Measure.map_map (mf.prodMap mg) mt,q,←Measure.map_prod_map _ _ mf mg,
      Measure.map_map (past_measurable a) (renderSparse_measurable C),
      Measure.map_map (future_measurable b) (renderSparse_measurable C)]
  · let ρ := C.rates (Fin.last D)
    let V := fun (p : SparseWorld C×SparseWorld C)=>p.1.1
    let F := V ⁻¹' noTop ρ a m
    let G := V ⁻¹' noTop ρ h m
    have w1 : MeasurePreserving Prod.fst M P := ⟨measurable_fst,fst⟩
    have w2 : MeasurePreserving Prod.fst P uniformLine := by
      refine ⟨measurable_fst,?_⟩
      unfold P sparseWorldLaw
      rw [Measure.map_fst_prod,measure_univ,one_smul]
    have wV : MeasurePreserving V M uniformLine := w2.comp w1
    have two : M F+M G=2*(ENNReal.ofReal (1-(ρ:ℝ)))^m := by
      rw [←Measure.map_apply wV.measurable (noTop_measurable _ _ _),
        ←Measure.map_apply wV.measurable (noTop_measurable _ _ _),wV.map_eq,
        noTop_mass,noTop_mass,two_mul]
    have fs : ∀ᵐ p ∂M,∀ x,∃ l r,rootAt C p.1.1 x=some (l,r) :=
      w1.quasiMeasurePreserving.ae (all_root_walls C Q₁ Q₀)
    refine (measure_mono_ae ?_).trans ((measure_union_le F G).trans_eq two)
    filter_upwards [fs] with p roots
    intro bad
    by_contra! no
    have nF : p.1.1∉noTop ρ a m := fun hh=>no (Or.inl hh)
    have nG : p.1.1∉noTop ρ h m := fun hh=>no (Or.inr hh)
    obtain ⟨i,ia,ih,mi⟩ := marker_of_good_gap nF
    obtain ⟨j,jh,jb,mj⟩ := marker_of_good_gap nG
    apply bad
    exact Prod.ext (native_past_barrier C ia (ih.trans left) p.1 p.2 roots mi)
      (native_future_barrier C jh (by omega) p.1 p.2 roots mj)

private theorem coupled_test_abs {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (M : Measure X) [IsProbabilityMeasure M] {F G : X→Y} (mF : Measurable F) (mG : Measurable G)
    {E : Set Y} (mE : MeasurableSet E) :
    |(M.map F).real E-(M.map G).real E| ≤ M.real {x | F x≠G x} := by
  let A := F ⁻¹' E
  let B := G ⁻¹' E
  have ma : MeasurableSet A := mF mE
  have mb : MeasurableSet B := mG mE
  have a := measureReal_inter_add_sdiff (μ:=M) (s:=A) mb
  have b := measureReal_inter_add_sdiff (μ:=M) (s:=B) ma
  rw [Set.inter_comm B A] at b
  have incl : A ∆ B ⊆ {x | F x≠G x} := by
    intro x z h
    change (F x∈E ∧ G x∉E) ∨ (G x∈E ∧ F x∉E) at z
    rcases z with ⟨inF,notG⟩|⟨inG,notF⟩
    · exact notG (h ▸ inF)
    · exact notF (h.symm ▸ inG)
  have c := measureReal_mono (μ:=M) incl
  rw [measureReal_symmDiff_eq ma mb] at c
  unfold Measure.real
  rw [Measure.map_apply mF mE,Measure.map_apply mG mE]
  change |M.real A-M.real B|≤M.real _
  have an : 0≤M.real (A\B) := measureReal_nonneg
  have bn : 0≤M.real (B\A) := measureReal_nonneg
  exact abs_le.mpr ⟨by linarith only [a,b,c,an],by linarith only [a,b,c,bn]⟩

/-- The bound is for every measurable test of the two complete native
marked halves, including tests involving the transparent mask. Here
the leaf laws are the literal finite-field flagged/unflagged emissions. -/
theorem original_eight_marked_half_line_TV (C : Config D) (q : ℕ) (hq : 0<q)
    (hS : C.width=2^q) (bit : BinaryRead q) {a h b : ℤ} (m : ℕ)
    (left : a+(m:ℤ)≤h) (right : h+(m:ℤ)+(C.width:ℤ)≤b+1)
    {E : Set ((ℕ→Option Bool)×(ℕ→Option Bool))} (mE : MeasurableSet E) :
    let L := (originalEightMarked C q hq hS bit).law
    |(L.map (fun z=>(markedPast a z,markedFuture b z))).real E -
      ((L.map (markedPast a)).prod (L.map (markedFuture b))).real E| ≤
        2*(1-(C.rates (Fin.last D):ℝ))^m := by
  let e := actualFields q hq C.width hS
  let Q₁ := flaggedWordLaw e bit
  let Q₀ := unflaggedCodeLaw e bit
  let P := sparseWorldLaw C Q₁ Q₀
  let M := P.prod P
  let L := sparseLaw C Q₁ Q₀
  let f := markedPast a ∘ renderSparse C
  let g := markedFuture b ∘ renderSparse C
  let F (p : SparseWorld C×SparseWorld C) := (f p.1,g p.1)
  let G (p : SparseWorld C×SparseWorld C) := (f (splice C h p.1 p.2),g (splice C h p.2 p.1))
  have mf : Measurable f := (past_measurable a).comp (renderSparse_measurable C)
  have mg : Measurable g := (future_measurable b).comp (renderSparse_measurable C)
  have mF : Measurable F := (mf.comp measurable_fst).prodMk (mg.comp measurable_fst)
  have mG : Measurable G := (mf.comp (splice_measurable C h)).prodMk
    (mg.comp ((splice_measurable C h).comp measurable_swap))
  obtain ⟨hF,hG,err⟩ := native_sparse_half_line_coupling C Q₁ Q₀ m left right
  have hb := coupled_test_abs M mF mG mE
  change M.map F=L.map (fun z=>(markedPast a z,markedFuture b z)) at hF
  change M.map G=(L.map (markedPast a)).prod (L.map (markedFuture b)) at hG
  rw [hF,hG] at hb
  refine hb.trans ?_
  have err' := ENNReal.toReal_mono (b:=2*(ENNReal.ofReal (1-(C.rates (Fin.last D):ℝ)))^m)
    (by finiteness) err
  change M.real {x | F x≠G x}≤_
  rw [ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofReal (sub_nonneg.mpr (C.rates (Fin.last D)).2.2),
    ENNReal.toReal_ofNat] at err'
  exact err'

end
end C186BE
