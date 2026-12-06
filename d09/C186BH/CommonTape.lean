module
public import C186BH.Rebase

@[expose] public section


/-! Native local closed subcell shapes, and one physical field of
independent, level-specific tapes chosen before the geometry. -/
namespace C186BH
open Set MeasureTheory ProbabilityTheory C186AR C186AL C186AS C186BF C186BG
open scoped Classical ENNReal C186AR C186AS C186BF C186BG ProbabilityTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option linter.style.haveILetI false

/-- Lower levels use the identical physical threshold cloud, and all
packet and emission parameters are unchanged. -/
def prefixConfig (C : Config D) (k : Fin (D+1)) : Config k.val where
  s:=C.s
  s0:=C.s0
  width:=C.width
  positiveWidth:=C.positiveWidth
  delta:=C.delta
  pBelow:=C.pBelow
  b:=C.b
  b0:=C.b0
  b1:=C.b1
  eta:=C.eta
  eta0:=C.eta0
  rates:=fun j=>C.rates ⟨j.val,by have := j.isLt;have := k.isLt;omega⟩
  descending:=fun i j h=>C.descending _ _ (by exact h)
  topPositive:=C.topPositive.trans_le (C.descending k (Fin.last D) (Fin.le_last k))
  bottom:=C.bottom

private theorem table_actual_offset {D : ℕ} (ρ : Fin (D+1)→UnitRate)
    (u : Geometry) (L R : ℤ) {n j : ℕ} (hj : j≤D) (hn : n≤(R-L).toNat) :
    table (shapeOf ρ u L R) j n=marker (ρ ⟨j,Nat.lt_succ_of_le hj⟩) u (L+(n:ℤ)) := by
  rw [table_inside (Nat.lt_succ_of_le hj) (Nat.lt_succ_of_le hn)]
  rfl

private theorem true_local_walls (C : Config D) (k : Fin (D+1)) (u : Geometry) (L R : ℤ)
    {a b : ℕ} (fit : b≤(R-L).toNat)
    (w : Walls (table (shapeOf C.rates u L R) k.val) a b) :
    brackets (marker ((prefixConfig C k).rates (Fin.last k.val)) u) (L+(a:ℤ)) (L+(a:ℤ)) (L+(b:ℤ)) := by
  let z := marker (C.rates k) u
  change brackets z (L+(a:ℤ)) (L+(a:ℤ)) (L+(b:ℤ))
  have kD : (k:ℕ)≤D := Nat.le_of_lt_succ k.isLt
  have av : (a:ℤ)<(b:ℤ) := by exact_mod_cast w.1
  refine ⟨le_rfl,by omega,?_,?_,?_⟩
  · have e := table_actual_offset C.rates u L R kD (w.1.le.trans fit)
    exact e.symm.trans w.2.1
  · have e := table_actual_offset C.rates u L R kD fit
    exact e.symm.trans w.2.2.1
  · intro x hx hr
    let i := (x-L).toNat
    have h : (i:ℤ)=x-L := Int.toNat_of_nonneg (by omega)
    have lo : a < i := by
      apply (Int.ofNat_lt.mp)
      omega
    have hi : i < b := by
      apply (Int.ofNat_lt.mp)
      omega
    have e := table_actual_offset C.rates u L R kD (hi.le.trans fit)
    have n := e.symm.trans (w.2.2.2 i lo hi)
    change z (L+(i:ℤ))=false at n
    rwa [show L+(i:ℤ)=x by omega] at n

/-- An actually located descendant node evaluates to the same tree
when parsed from its own closed physical table, with no dependence
on the old enclosing root origin or exterior geometry. -/
theorem physical_local_subparser (C : Config D) (k : Fin (D+1)) (u : Geometry) (L R : ℤ)
    {a b : ℕ} (fit : b≤(R-L).toNat) (w : Walls (table (shapeOf C.rates u L R) k.val) a b) :
    let A := prefixConfig C k
    let c := shapeOf A.rates u (L+(a:ℤ)) (L+(b:ℤ))
    (parseCore C.s C.s0 (table (shapeOf C.rates u L R))
      (table_nested C.rates C.descending u L R) k.val a b w).tree=
      shapeTree A.s A.s0 c := by
  let A := prefixConfig C k
  let f := table (shapeOf C.rates u L R)
  let c := shapeOf A.rates u (L+(a:ℤ)) (L+(b:ℤ))
  let g := table c
  have good : admissible c := actual_shape_admissible A.rates A.descending (true_local_walls C k u L R fit w)
  have cLen : c.1=b-a := by
    change ((L+(b:ℤ))-(L+(a:ℤ))).toNat=b-a
    omega
  have nA : a+0=a := Nat.add_zero a
  have nB : a+c.1=b := by rw [cLen];have ab := w.1;omega
  have F : Walls (f k.val) (a+0) (a+c.1) := by rw [nA,nB];exact w
  have e : ∀ j x,j≤k.val → 0≤x → x≤c.1 → f j (a+x)=g j x := by
    intro j x jk _ xb
    have hJ : j≤D := jk.trans (Nat.le_of_lt_succ k.isLt)
    have hX : a+x≤(R-L).toNat := (Nat.add_le_add_left xb _).trans (nB ▸ fit)
    have p := table_actual_offset C.rates u L R hJ hX
    have q := table_actual_offset A.rates u (L+(a:ℤ)) (L+(b:ℤ)) jk xb
    rw [Int.natCast_add,←add_assoc] at p
    exact p.trans q.symm
  have eq := native_subparser_rebase C.s C.s0 f g
    (table_nested C.rates C.descending u L R) good.1 a k.val 0 c.1 F good.2 e
  change (parseCore C.s C.s0 f _ k.val a b w).tree=shapeTree A.s A.s0 c
  rw [shapeTree,dite_eq_left good]
  have outE : (parseCore C.s C.s0 f (table_nested C.rates C.descending u L R) k.val a b w).tree=
      (parseCore C.s C.s0 f (table_nested C.rates C.descending u L R)
        k.val (a+0) (a+c.1) F).tree := by
    let B := {q : ℕ×ℕ // Walls (f k.val) q.1 q.2}
    let p : B := ⟨(a,b),w⟩
    let q : B := ⟨(a+0,a+c.1),F⟩
    have he : p=q := Subtype.ext (Prod.ext (α:=ℕ) (β:=ℕ) nA.symm nB.symm)
    exact congrArg (fun z : B=>
      (parseCore C.s C.s0 f (table_nested C.rates C.descending u L R)
        k.val z.1.1 z.1.2 z.2).tree) he
  exact outE.trans eq

/-- Identical closed local marker tables give literally the same
relative key, even if the ambient real tapes differ inside either
threshold category or outside the cell. -/
theorem local_shape_marker_agreement (A : Config k) {u w : Geometry} {a b : ℤ} (ab : a≤b)
    (same : ∀ (j : Fin (k+1)) x,a≤x → x≤b → marker (A.rates j) u x=marker (A.rates j) w x) :
    shapeOf A.rates u a b=shapeOf A.rates w a b := by
  have len : ((b-a).toNat:ℤ)=b-a := Int.toNat_of_nonneg (sub_nonneg.mpr ab)
  unfold shapeOf shapeAt
  congr 1
  funext j q
  have hi : (q.val:ℤ)≤((b-a).toNat:ℤ) := by exact_mod_cast Nat.le_of_lt_succ q.isLt
  exact same j _ (le_add_of_nonneg_right (by exact_mod_cast Nat.zero_le q.val)) (by linarith only [hi,len])

abbrev PhysicalNode (D : ℕ) := Fin (D+1)×ℤ

abbrev LocalUpdateTape (A : Config k) := TaggedRegister A→TaggedRegister A

abbrev PhysicalUpdateField (C : Config D) :=
  ∀ v : PhysicalNode D, (Bool→Bool)×LocalUpdateTape (prefixConfig C v.1)

def physicalSiteLaw (C : Config D) (v : PhysicalNode D) :
    Measure ((Bool→Bool)×LocalUpdateTape (prefixConfig C v.1)) :=
  (iid Bool (startCoin (flagRateUnit C))).prod (updateTapeLaw (prefixConfig C v.1))

private instance fullUpdateTape_prob (A : Config k) :
    IsProbabilityMeasure (updateTapeLaw A) := by
  letI (x : TaggedRegister A) : IsProbabilityMeasure (shapeKernel A x) := IsMarkovKernel.isProbabilityMeasure x
  unfold updateTapeLaw
  infer_instance

instance physicalSiteLaw_prob (C : Config D) (v : PhysicalNode D) :
    IsProbabilityMeasure (physicalSiteLaw C v) := by
  unfold physicalSiteLaw
  infer_instance

/-- One law of the entire field, independent of the geometries that
will select local closed shapes and proposal words. -/
def physicalUpdateLaw (C : Config D) : Measure (PhysicalUpdateField C) :=
  Measure.infinitePi (physicalSiteLaw C)

instance physicalUpdateLaw_prob (C : Config D) : IsProbabilityMeasure (physicalUpdateLaw C) := by
  unfold physicalUpdateLaw
  infer_instance

def coordinateUpdate (C : Config D) (v : PhysicalNode D)
    (x : TaggedRegister (prefixConfig C v.1)) (w : PhysicalUpdateField C) :
    TaggedRegister (prefixConfig C v.1) := (w v).2 x

theorem coordinate_update_measurable (C : Config D) (v : PhysicalNode D) :
    Measurable (fun (p : TaggedRegister (prefixConfig C v.1)×PhysicalUpdateField C)=>
      coordinateUpdate C v p.1 p.2) := by
  let H (p : TaggedRegister (prefixConfig C v.1)×PhysicalUpdateField C) :=
    (p.1,(p.2 v).2)
  have m : Measurable H := measurable_fst.prodMk
    (measurable_snd.comp ((measurable_pi_apply v).comp measurable_snd))
  exact (update_tape_address_measurable _).comp m

abbrev CompleteReadAddress (C : Config D) :=
  Σ v : PhysicalNode D,TaggedRegister (prefixConfig C v.1)

scoped instance completeReadMeasurable (C : Config D) : MeasurableSpace (CompleteReadAddress C) := ⊤
scoped instance completeReadSingleton (C : Config D) : MeasurableSingletonClass (CompleteReadAddress C) :=
  ⟨fun _=>by trivial⟩

/-- Variable physical addresses, shape tags and entire proposal words
can all be selected measurably. The read keeps the physical address. -/
def readCompleteAddress (C : Config D) (p : CompleteReadAddress C×PhysicalUpdateField C) :
    CompleteReadAddress C :=
  ⟨p.1.1,coordinateUpdate C p.1.1 p.1.2 p.2⟩

theorem read_complete_address_measurable (C : Config D) : Measurable (readCompleteAddress C) := by
  let F (q : CompleteReadAddress C) (p : CompleteReadAddress C×PhysicalUpdateField C) :
      CompleteReadAddress C := ⟨q.1,coordinateUpdate C q.1 q.2 p.2⟩
  have m (q : CompleteReadAddress C) : Measurable (F q) := by
    let tag (x : TaggedRegister (prefixConfig C q.1.1)) : CompleteReadAddress C := ⟨q.1,x⟩
    have mT : Measurable tag := measurable_of_countable _
    have g : Measurable (fun p : CompleteReadAddress C×PhysicalUpdateField C=>(q.2,p.2)) :=
      measurable_const.prodMk measurable_snd
    exact mT.comp ((coordinate_update_measurable C q.1).comp g)
  exact switch_measurable measurable_fst F m

private theorem physical_site_update (C : Config D) (v : PhysicalNode D)
    (x : TaggedRegister (prefixConfig C v.1)) :
    (physicalSiteLaw C v).map
      (fun (w : (Bool→Bool)×LocalUpdateTape (prefixConfig C v.1))=>w.2 x)=
      shapeKernel (prefixConfig C v.1) x := by
  change (physicalSiteLaw C v).map ((fun w : LocalUpdateTape (prefixConfig C v.1)=>w x) ∘ Prod.snd)=_
  rw [←Measure.map_map (measurable_pi_apply x) measurable_snd]
  unfold physicalSiteLaw
  rw [Measure.map_snd_prod,measure_univ,one_smul,update_tape_eval]

theorem exact_coordinate_update (C : Config D) (v : PhysicalNode D)
    (x : TaggedRegister (prefixConfig C v.1)) :
    (physicalUpdateLaw C).map (coordinateUpdate C v x)=shapeKernel (prefixConfig C v.1) x := by
  let g (w : (Bool→Bool)×LocalUpdateTape (prefixConfig C v.1)) := w.2 x
  let f (w : PhysicalUpdateField C) := w v
  have mg : Measurable g := (measurable_pi_apply x).comp measurable_snd
  have mf : Measurable f := measurable_pi_apply v
  change (physicalUpdateLaw C).map (g ∘ f)=_
  rw [←Measure.map_map mg mf,show (physicalUpdateLaw C).map f=physicalSiteLaw C v from
      Measure.infinitePi_map_eval _ _,physical_site_update]

/-- Literal physical reads at distinct node addresses use genuinely
independent fresh tapes, including when their shape/word keys agree. -/
theorem distinct_coordinate_updates (C : Config D) {I : Type*} {addr : I→PhysicalNode D}
    (inj : Function.Injective addr) (words : ∀ i,TaggedRegister (prefixConfig C (addr i).1)) :
    (physicalUpdateLaw C).map (fun w i=>coordinateUpdate C (addr i) (words i) w)=
      Measure.infinitePi (fun i=>shapeKernel (prefixConfig C (addr i).1) (words i)) := by
  let f (w : PhysicalUpdateField C) (i : I) := w (addr i)
  let g (w : ∀ i : I,(Bool→Bool)×LocalUpdateTape (prefixConfig C (addr i).1)) (i : I) :=
    (w i).2 (words i)
  have mf : Measurable f := Measurable.of_eval fun _=>measurable_pi_apply _
  have m (i : I) : Measurable (fun (x : (Bool→Bool)×LocalUpdateTape (prefixConfig C (addr i).1))=>
    x.2 (words i)) := (measurable_pi_apply _).comp measurable_snd
  have mg : Measurable g := Measurable.of_eval fun i=>(m i).comp (measurable_pi_apply i)
  change (physicalUpdateLaw C).map (g ∘ f)=_
  rw [←Measure.map_map mg mf,show (physicalUpdateLaw C).map f=Measure.infinitePi
    (fun i=>physicalSiteLaw C (addr i)) from Measure.map_infinitePi_infinitePi_of_inj inj]
  rw [Measure.infinitePi_map_pi _ m]
  simp_rw [physical_site_update]

def untagFor (A : Config k) (c : Shape k) (x : RootRegister A c)
    (v : TaggedRegister A) : RootRegister A c :=
  if h : v.1=c then h ▸ v.2 else x

private theorem untag_tag (A : Config k) (c : Shape k) (x y : RootRegister A c) :
    untagFor A c x ⟨c,y⟩=y := by simp [untagFor]

/-- Read all the conditional rows for one local closed shape from
the common addressed tape. No choice based on geometry changes
the underlying field or its coordinates. -/
def physicalShapeRows (C : Config D) (v : PhysicalNode D) (c : Shape v.1.val)
    (w : PhysicalUpdateField C) (x : RootRegister (prefixConfig C v.1) c) :
    RootRegister (prefixConfig C v.1) c :=
  untagFor _ c x (coordinateUpdate C v ⟨c,x⟩ w)

theorem physical_shape_rows_law (C : Config D) (v : PhysicalNode D) (c : Shape v.1.val) :
    (physicalUpdateLaw C).map (physicalShapeRows C v c)=
      Measure.infinitePi (fun x=>finiteRowKernel (shapeUpdate (prefixConfig C v.1) c) x) := by
  let A := prefixConfig C v.1
  let X := RootRegister A c
  let load (w : PhysicalUpdateField C) : LocalUpdateTape A := (w v).2
  have ml : Measurable load := measurable_snd.comp (measurable_pi_apply v)
  have l : (physicalUpdateLaw C).map load=updateTapeLaw A := by
    change (physicalUpdateLaw C).map (Prod.snd ∘ fun w : PhysicalUpdateField C=>w v)=_
    rw [←Measure.map_map measurable_snd (measurable_pi_apply v),
      show (physicalUpdateLaw C).map (fun w : PhysicalUpdateField C=>w v)=physicalSiteLaw C v from
        Measure.infinitePi_map_eval _ _]
    unfold physicalSiteLaw
    rw [Measure.map_snd_prod,measure_univ,one_smul]
  let tag (x : X) : TaggedRegister A := ⟨c,x⟩
  have inj : Function.Injective tag := fun x y h=>eq_of_heq (Sigma.mk.inj_iff.mp h).2
  let read (w : LocalUpdateTape A) (x : X) := w (tag x)
  let dec (w : X→TaggedRegister A) (x : X) := untagFor A c x (w x)
  have mr : Measurable read := Measurable.of_eval fun _=>measurable_pi_apply _
  have mi (x : X) : Measurable (untagFor A c x) := measurable_of_countable _
  have md : Measurable dec := Measurable.of_eval fun x=>(mi x).comp (measurable_pi_apply x)
  have r : (updateTapeLaw A).map read=Measure.infinitePi (fun x=>shapeKernel A (tag x)) :=
    Measure.map_infinitePi_infinitePi_of_inj inj
  have out (x : X) :
      (shapeKernel A (tag x)).map (untagFor A c x)=finiteRowKernel (shapeUpdate A c) x := by
    have mt : Measurable tag := measurable_of_finite _
    change ((finiteRowKernel (shapeUpdate A c) x).map tag).map (untagFor A c x)=_
    rw [Measure.map_map (mi x) mt]
    have e : untagFor A c x ∘ tag=id := funext (untag_tag A c x)
    rw [e,Measure.map_id]
  change (physicalUpdateLaw C).map ((dec ∘ read) ∘ load)=_
  rw [←Measure.map_map (md.comp mr) ml,l,←Measure.map_map md mr,r,
    Measure.infinitePi_map_pi _ mi]
  simp_rw [out]
  rfl

/-- The actual singleton Bernoulli flag at a bottom cell uses its
own original level-zero physical address; leaf emission is separate. -/
theorem native_leaf_coordinate_law (C : Config D) (a : ℤ) (x : Bool) :
    (physicalUpdateLaw C).map (fun w=>(w (0,a)).1 x)=startCoin (flagRateUnit C) := by
  let v : PhysicalNode D := (0,a)
  let f (w : PhysicalUpdateField C) := w v
  let g (w : (Bool→Bool)×LocalUpdateTape (prefixConfig C v.1)) := w.1 x
  have mf : Measurable f := measurable_pi_apply v
  have mg : Measurable g := (measurable_pi_apply x).comp measurable_fst
  change (physicalUpdateLaw C).map (g ∘ f)=_
  rw [←Measure.map_map mg mf,show (physicalUpdateLaw C).map f=physicalSiteLaw C v from
    Measure.infinitePi_map_eval _ _]
  change (physicalSiteLaw C v).map ((fun w : Bool→Bool=>w x) ∘ Prod.fst)=_
  rw [←Measure.map_map (measurable_pi_apply x) measurable_fst]
  unfold physicalSiteLaw
  rw [Measure.map_fst_prod,measure_univ,one_smul]
  exact Measure.infinitePi_map_eval _ _

/-- Sampling the actual fresh node address after a proposal uses its
exact original shape-kernel row. Geometry enters only through its
literal local table and proposed register word. -/
def physicalAddressKernel (C : Config D) (v : PhysicalNode D) :
    Kernel (TaggedRegister (prefixConfig C v.1)) (TaggedRegister (prefixConfig C v.1)) :=
  ⟨fun x=>(physicalUpdateLaw C).map (coordinateUpdate C v x),measurable_of_countable _⟩

theorem physical_address_kernel_exact (C : Config D) (v : PhysicalNode D) :
    physicalAddressKernel C v=shapeKernel (prefixConfig C v.1) := by
  ext x E mE
  exact congrArg (fun q=>q E) (exact_coordinate_update C v x)

/-- The real wall table and independent physical address are used in
the literal conditional output measure. Not a recursive join. -/
theorem physical_parsed_coordinate_output (C : Config D) (v : PhysicalNode D) (r : ℤ) (u : Geometry) :
    let A := prefixConfig C v.1
    let c := shapeOf A.rates u v.2 r
    (physicalAddressKernel C v ∘ₖ nativeProposalKernel A v.2 r) u=
      (rootRegisterLaw A c).map (Sigma.mk c) := by
  rw [physical_address_kernel_exact]
  exact native_shape_kernel_output _ _ _ _

end
end C186BH
