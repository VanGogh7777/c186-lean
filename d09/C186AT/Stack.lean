module
public import C186AT.Walsh
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section


/-! Independence of the literal finite overwrite from the next layer,
and passage to the actual a.s. stabilized whole line. No inferred mixing. -/
namespace C186AT
open Set Finset Filter MeasureTheory ProbabilityTheory C186AR C186AS
open scoped Classical ENNReal Topology C186AR C186AS
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option maxHeartbeats 4300000

theorem fairCoin_atom (b : Bool) : fairCoin {b}=(1/2:ℝ≥0∞) := by
  have H : ENNReal.ofReal (fairCoin.real {b})=fairCoin {b} :=
    ENNReal.ofReal_toReal (measure_ne_top _ _)
  rw [←H]
  cases b with
  | true =>
    rw [show fairCoin.real {true}=1/2 from startCoin_true _]
    norm_num [ENNReal.ofReal_div_of_pos (by norm_num : 0 < (2:ℝ))]
  | false =>
    rw [show fairCoin.real {false}=1-(1/2:ℝ) from startCoin_false _]
    norm_num [ENNReal.ofReal_div_of_pos (by norm_num : 0 < (2:ℝ))]

theorem native_background_fair : C186AJ.FairK (iid ℤ fairCoin) 8 := by
  intro s w _
  rw [iid,Measure.infinitePi_pi _ (fun _ _=>measurableSet_singleton _)]
  simp [fairCoin_atom]

def finiteLayerPast (n : ℕ) (y : ℕ → MarkedLine) : (k : (Finset.range n : Finset ℕ)) → MarkedLine :=
  fun k=>y k.val

def pastRebuild (n : ℕ) (f : (k : (Finset.range n : Finset ℕ)) → MarkedLine) : ℕ → MarkedLine :=
  fun k=>if h : k∈Finset.range n then f ⟨k,h⟩ else (fun _=>none)

theorem pastRebuild_measurable (n : ℕ) : Measurable (pastRebuild n) := by
  apply Measurable.of_eval
  intro k
  by_cases h : k∈Finset.range n
  · simpa [pastRebuild,h] using (measurable_pi_apply (⟨k,h⟩ : (Finset.range n : Finset ℕ)))
  · simpa [pastRebuild,h] using (measurable_const :
      Measurable (fun _ : ((k : (Finset.range n : Finset ℕ)) → MarkedLine)=>fun _ : ℤ=>none))

theorem stagePaint_eq_of_same_past {n : ℕ} (u v : StackWorld) (hb : u.1=v.1)
    (h : ∀ j < n,u.2 j=v.2 j) : stagePaint n u=stagePaint n v := by
  induction n with
  | zero => exact hb
  | succ n ih =>
    funext x
    change (u.2 n x).getD (stagePaint n u x)=(v.2 n x).getD (stagePaint n v x)
    rw [h n (Nat.lt_succ_self _),ih (fun j hj=>h j (hj.trans (Nat.lt_succ_self _)))]

theorem stagePaint_field_measurable (n : ℕ) : Measurable (stagePaint n) :=
  Measurable.of_eval (prefix_measurable n)

theorem stagePaint_joint_next (L : ℕ → MarkLayer) (n : ℕ) :
    (stackLaw L).map (fun w=>(stagePaint n w,w.2 n))=
      ((stackLaw L).map (stagePaint n)).prod (L n).law := by
  let muL := Measure.infinitePi (fun k=>(L k).law)
  let a := finiteLayerPast n
  let g := fun y : ℕ → MarkedLine=>y n
  have m_a : Measurable a := Measurable.of_eval (fun k=>measurable_pi_apply k.val)
  have m_g : Measurable g := measurable_pi_apply n
  have P : IndepFun a g muL := by
    have I : iIndepFun (fun k (y : ℕ → MarkedLine)=>y k) muL :=
      iIndepFun_infinitePi (X:=fun _ (y : MarkedLine)=>y) (fun _=>measurable_id)
    have D : Disjoint (Finset.range n) ({n}:Finset ℕ) := by simp [Finset.disjoint_singleton_right]
    have J := I.indepFun_finset (Finset.range n) ({n}:Finset ℕ) D (fun k=>measurable_pi_apply k)
    exact J.comp measurable_id (measurable_pi_apply ⟨n,Finset.mem_singleton_self _⟩)
  let A := muL.map a
  let B := (L n).law
  let U := iid ℤ fairCoin
  have Inde : muL.map (fun y=>(a y,g y))=A.prod B := by
    have h:=P.map_prod_eq_prod_map_map m_a.aemeasurable m_g.aemeasurable
    rw [show muL.map g=B from Measure.infinitePi_map_eval _ _] at h
    exact h
  have m_p : Measurable (fun w : StackWorld=>
      (w.1,(a w.2,g w.2))) := measurable_fst.prodMk ((m_a.prodMk m_g).comp measurable_snd)
  have image : (stackLaw L).map (fun w=>(w.1,(a w.2,g w.2))) = U.prod (A.prod B) := by
    change (U.prod muL).map (Prod.map id (fun y=>(a y,g y)))=_
    rw [←Measure.map_prod_map _ _ measurable_id (m_a.prodMk m_g),Measure.map_id,Inde]
  let R := fun (z : BinaryLine×((k : (Finset.range n : Finset ℕ)) → MarkedLine))=>
    stagePaint n (z.1,pastRebuild n z.2)
  have mr : Measurable R := (stagePaint_field_measurable n).comp
    (measurable_fst.prodMk ((pastRebuild_measurable n).comp measurable_snd))
  have H (w : StackWorld) : R (w.1,a w.2)=stagePaint n w := by
    change stagePaint n (w.1,pastRebuild n (a w.2))=stagePaint n w
    apply stagePaint_eq_of_same_past (w.1,pastRebuild n (a w.2)) w rfl
    intro j hj
    simp [R,a,finiteLayerPast,pastRebuild,Finset.mem_range.mpr hj]
  let e := (MeasurableEquiv.prodAssoc :
    ((BinaryLine×((k : (Finset.range n : Finset ℕ)) → MarkedLine))×MarkedLine) ≃ᵐ _)
  have m₁ : Measurable (Prod.map R id ∘ e.symm) :=
    (mr.prodMap measurable_id).comp e.symm.measurable
  have Hmap : (stackLaw L).map (fun w=>(stagePaint n w,w.2 n))=((U.prod A).map R).prod B := by
    have Q : (fun w : StackWorld=>(stagePaint n w,w.2 n))=
        (Prod.map R id ∘ e.symm) ∘ (fun w=>(w.1,(a w.2,g w.2))) := by
      funext w
      exact Prod.ext (H w).symm rfl
    rw [Q,←Measure.map_map m₁ m_p,image]
    have E : (U.prod (A.prod B)).map e.symm=(U.prod A).prod B :=
      (measurePreserving_prodAssoc U A B).symm.map_eq
    rw [←Measure.map_map (mr.prodMap measurable_id) e.symm.measurable,E,
      ←Measure.map_prod_map _ _ mr measurable_id,Measure.map_id]
  have Hleft : (stackLaw L).map (stagePaint n)=(U.prod A).map R := by
    have m₂ : Measurable (fun w : StackWorld=>(stagePaint n w,w.2 n)) :=
      (stagePaint_field_measurable n).prodMk (m_g.comp measurable_snd)
    have Q := congrArg (fun d : Measure (BinaryLine×MarkedLine)=>d.map Prod.fst) Hmap
    rw [Measure.map_map measurable_fst m₂,Measure.map_fst_prod,measure_univ,one_smul] at Q
    exact Q
  rw [Hleft]
  exact Hmap

theorem stagePaint_walsh (L : ℕ → MarkLayer) (ok : ∀ j,MarkWalsh8 (L j).law)
    (n : ℕ) : FairWalsh8 ((stackLaw L).map (stagePaint n)) := by
  induction n with
  | zero =>
    change FairWalsh8 ((stackLaw L).map Prod.fst)
    unfold stackLaw
    rw [Measure.map_fst_prod,measure_univ,one_smul]
    exact fairK_walsh _ native_background_fair
  | succ n ih =>
    let f := fun w : StackWorld=>(stagePaint n w,w.2 n)
    have m : Measurable f :=
      (stagePaint_field_measurable n).prodMk ((measurable_pi_apply n).comp measurable_snd)
    let _ : IsProbabilityMeasure ((stackLaw L).map (stagePaint n)) :=
      (Measure.isProbabilityMeasure_map_iff (stagePaint_field_measurable n).aemeasurable).2 inferInstance
    change FairWalsh8 ((stackLaw L).map (overlay ∘ f))
    rw [←Measure.map_map overlay_measurable m,stagePaint_joint_next]
    exact independent_overlay_walsh _ _ ih (ok n)

theorem stabilized_finite_site_eventually (L : ℕ → MarkLayer)
    (summable : (∑' j,(L j).risk 1)≠∞) (s : Finset ℤ) :
    ∀ᵐ w ∂stackLaw L,∀ᶠ n : ℕ in atTop,∀ x∈s,stagePaint n w x=settled w x := by
  filter_upwards [stack_sites_eventually_fixed L summable] with w hw
  have e (x : ℤ) : ∀ᶠ n : ℕ in atTop,stagePaint n w x=settled w x := eventually_atTop.mpr (hw x)
  exact (s.eventually_all).2 (fun i _=>e i)

theorem native_stabilized_stack_eight (L : ℕ → MarkLayer) (ok : ∀ j,MarkWalsh8 (L j).law)
    (summable : (∑' j,(L j).risk 1)≠∞) : C186AJ.FairK (stationaryStack L) 8 := by
  have M : IsProbabilityMeasure (stationaryStack L) :=
    (Measure.isProbabilityMeasure_map_iff settled_measurable.aemeasurable).2 inferInstance
  apply walsh_fairK
  intro s hn h8
  unfold stationaryStack
  rw [integral_map settled_measurable.aemeasurable (ws_measurable s).aestronglyMeasurable]
  have fixed (n : ℕ) : (∫ w,ws s (stagePaint n w) ∂stackLaw L)=0 := by
    rw [←integral_map (stagePaint_field_measurable n).aemeasurable (ws_measurable s).aestronglyMeasurable]
    exact stagePaint_walsh L ok n s hn h8
  have H : Tendsto (fun n=>∫ w,ws s (stagePaint n w) ∂stackLaw L) atTop
      (𝓝 (∫ w,ws s (settled w) ∂stackLaw L)) := by
    apply tendsto_integral_of_dominated_convergence (fun _=>1)
    · intro n
      exact ((ws_measurable s).comp (stagePaint_field_measurable n)).aestronglyMeasurable
    · exact integrable_const _
    · intro n
      exact ae_of_all _ (fun w=>by rw [Real.norm_eq_abs,ws_abs])
    · filter_upwards [stabilized_finite_site_eventually L summable s] with w hw
      have Q : ∀ᶠ n : ℕ in atTop,ws s (stagePaint n w)=ws s (settled w) :=
        hw.mono (fun n hn=>Finset.prod_congr rfl (fun i hi=>by rw [hn i hi]))
      exact tendsto_const_nhds.congr' (Q.mono fun _ h=>h.symm)
  simp_rw [fixed] at H
  exact tendsto_nhds_unique H tendsto_const_nhds

end
end C186AT
