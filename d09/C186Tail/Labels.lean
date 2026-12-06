module
public import C186Factorial.Bound
public import C186Environment.Rare

@[expose] public section

/-! Literal latent excess census of the original three-bin label domain.
Every test observes actual positions of the same stationary material; no
independent padding or alternate maximal statistic is introduced. -/
noncomputable section
namespace C186Tail
open Classical Finset MeasureTheory C186AR C186Factorial C186Intensity C186AO C186Pivot C186AT
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

abbrev labelWidth (k : ℕ) : ℕ := 2^k

def starts (N k : ℕ) : Finset ℕ :=
  (range N).filter (fun b=>b*labelWidth k<N)

theorem starts_mem_tag {N b k : ℕ} (hk : k∈scales N) :
    b∈starts N k ↔ (b,k)∈tagDomain N := by
  simp [starts,tagDomain,hk]

theorem start_two_right {N b k : ℕ} (hb : b∈starts N k) (hk : k∈scales N) :
    b*labelWidth k+3*labelWidth k≤4*N :=
  tag_fit_of_padding (by rfl) ((starts_mem_tag hk).1 hb)

def localWord (a : ℤ) (b k : ℕ) (y : BinaryLine) : Fin (3*labelWidth k)→Bool :=
  C186AR.view (a+(b*labelWidth k:ℕ)) _ y

theorem local_word_is_actual_padded_label {N b k : ℕ} (hb : b∈starts N k) (hk : k∈scales N)
    (a : ℤ) (y : BinaryLine) :
    localWord a b k y =
      C186Intensity.view (start_two_right hb hk) (C186AR.view a (4*N) y) := by
  funext j
  simp [localWord,C186AR.view,C186Intensity.view,C186Intensity.viewEmbedding,Nat.cast_add,add_assoc]

def badLabels (a : ℤ) (N k : ℕ) (t : ℝ) (y : BinaryLine) : Finset ℕ :=
  (starts N k).filter (fun b=>(labelWidth k:ℝ)/Real.log t < discrepancy (localWord a b k y))

def badFraction (a : ℤ) (N k : ℕ) (t : ℝ) (y : BinaryLine) : ℝ :=
  ((badLabels a N k t y).card:ℝ)/(starts N k).card

def middleScales (N : ℕ) (lo hi t : ℝ) : Finset ℕ :=
  (scales N).filter (fun k=>lo*t≤(labelWidth k:ℝ) ∧ (labelWidth k:ℝ)≤hi*t)

def excessCandidates (a : ℤ) (N : ℕ) (lo hi t : ℝ) (y : BinaryLine) : Finset ℝ :=
  insert 0 ((middleScales N lo hi t).image (fun k=>badFraction a N k t y))

def nativeB (a : ℤ) (N : ℕ) (lo hi t : ℝ) (y : BinaryLine) : ℝ :=
  (excessCandidates a N lo hi t y).max' (by unfold excessCandidates; exact insert_nonempty _ _)

theorem nativeB_excess {a : ℤ} {N : ℕ} {lo hi t ε : ℝ} (ep : 0≤ε) (y : BinaryLine) :
    ε<nativeB a N lo hi t y ↔
    ∃ k∈middleScales N lo hi t,ε<badFraction a N k t y := by
  unfold nativeB excessCandidates
  constructor
  · intro h
    have m := Finset.max'_mem (excessCandidates a N lo hi t y)
      (by unfold excessCandidates; exact insert_nonempty _ _)
    change (insert 0 ((middleScales N lo hi t).image (fun k=>badFraction a N k t y))).max' _ ∈
      insert 0 ((middleScales N lo hi t).image (fun k=>badFraction a N k t y)) at m
    rcases Finset.mem_insert.mp m with z|z
    · rw [z] at h
      exact (not_lt_of_ge ep h).elim
    · obtain ⟨k,km,e⟩:=Finset.mem_image.mp z
      exact ⟨k,km,e ▸ h⟩
  · rintro ⟨k,km,kk⟩
    apply kk.trans_le
    apply Finset.le_max'
    exact mem_insert_of_mem (mem_image.mpr ⟨k,km,rfl⟩)

def roundDown (q x : ℕ) : ℕ := (x/q)*q

private theorem round_le (q x : ℕ) : roundDown q x≤x := Nat.div_mul_le_self _ _

private theorem round_loss {q : ℕ} (qp : 0<q) (x : ℕ) : x-roundDown q x<q := by
  have R := Nat.mod_lt x qp
  have Q := Nat.mod_add_div x q
  unfold roundDown
  rw [Nat.mul_comm] at Q
  omega

private theorem rectangular_sum {n : ℕ} (y : Fin n→Bool) {a b : ℕ} :
    |(∑ i∈Ico a b, siteSpin y i)|≤((b-a:ℕ):ℝ) := by
  have H (i : ℕ) : |siteSpin y i|≤1 := by
    unfold siteSpin spin
    split_ifs <;> norm_num
  calc
    _ ≤ ∑ i∈Ico a b,|siteSpin y i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i∈Ico a b,(1:ℝ) := Finset.sum_le_sum (fun i _=>H i)
    _ = _ := by simp [Nat.card_Ico]

/-- Exact deterministic audit of greatest-over-all-subinterval discrepancy:
at the same original label and endpoints rounded down on its relative
integer mesh, signed sum loses at most two mesh lengths in absolute value. -/
theorem round_actual_discrepancy {L q : ℕ} (qp : 0<q) (y : Fin (3*L)→Bool)
    {δ : ℝ} (d0 : 0≤δ) (large : δ<discrepancy y) :
    ∃ i j : ℕ, i≤j ∧ j≤(3*L)/q ∧
      δ-2*(q:ℝ) < |(∑ k∈Ico (i*q) (j*q), siteSpin y k)| := by
  let z := discrepancy y
  have zmem : z∈discrepancySamples y := Finset.max'_mem _ _
  unfold discrepancySamples at zmem
  obtain ⟨⟨u,v⟩,_,uv⟩:=Finset.mem_image.mp zmem
  have lv : (v:ℕ)≤3*L := Nat.le_of_lt_succ v.isLt
  have order : u.val≤v.val := by
    by_contra! rev
    have emp : Ico u.val v.val=∅ := Ico_eq_empty (not_lt.mpr rev.le)
    change |(∑ k∈Ico u.val v.val,siteSpin y k)|=z at uv
    rw [emp,Finset.sum_empty,abs_zero] at uv
    exact (not_lt_of_ge d0) (uv ▸ large)
  refine ⟨u.val/q,v.val/q,Nat.div_le_div_right order,Nat.div_le_div_right lv,?_⟩
  let i := roundDown q u.val
  let j := roundDown q v.val
  have ia : i≤u.val := round_le _ _
  have jb : j≤v.val := round_le _ _
  have ij : i≤j := Nat.mul_le_mul_right q (Nat.div_le_div_right order)
  have A := rectangular_sum y (a:=i) (b:=u.val)
  have B := rectangular_sum y (a:=j) (b:=v.val)
  have au : (u.val-i:ℕ)<q := round_loss qp _
  have bv : (v.val-j:ℕ)<q := round_loss qp _
  have ar : ((u.val-i:ℕ):ℝ)<(q:ℝ) := by exact_mod_cast au
  have br : ((v.val-j:ℕ):ℝ)<(q:ℝ) := by exact_mod_cast bv
  have decomp : (∑ k∈Ico u.val v.val,siteSpin y k)=
      (∑ k∈Ico i j,siteSpin y k)+(∑ k∈Ico j v.val,siteSpin y k)-
        (∑ k∈Ico i u.val,siteSpin y k) := by
    have h1 := Finset.sum_Ico_consecutive (siteSpin y) ia order
    have h2 := Finset.sum_Ico_consecutive (siteSpin y) ij jb
    linarith only [h1,h2]
  have tri : |(∑ k∈Ico i j,siteSpin y k)+(∑ k∈Ico j v.val,siteSpin y k)-
      (∑ k∈Ico i u.val,siteSpin y k)| ≤ |(∑ k∈Ico i j,siteSpin y k)|+
        ((v.val-j:ℕ):ℝ)+((u.val-i:ℕ):ℝ) := by
    rw [sub_eq_add_neg]
    calc
      _ ≤ |(∑ k∈Ico i j,siteSpin y k)+(∑ k∈Ico j v.val,siteSpin y k)| +
          |-(∑ k∈Ico i u.val,siteSpin y k)| := abs_add_le _ _
      _ ≤ _ := by
        rw [abs_neg]
        linarith only [abs_add_le (∑ k∈Ico i j,siteSpin y k) (∑ k∈Ico j v.val,siteSpin y k),A,B]
  have t' := tri
  change |(∑ k∈Ico u.val v.val,siteSpin y k)|=z at uv
  rw [←decomp,uv] at t'
  change δ-2*(q:ℝ) < |(∑ k∈Ico i j,siteSpin y k)|
  change δ<z at large
  linarith only [t',ar,br,large]

/-- Real sites of an exact label subinterval in its way into the
four-times padded word. A single mesh type is shared by all labels. -/
def labelPosition (a : ℤ) (b k : ℕ) : ℕ ↪ ℤ :=
  ⟨fun n=>a+((b*labelWidth k+n:ℕ):ℤ),fun n m e=>by
    exact Nat.add_left_cancel (Int.ofNat.inj (add_left_cancel e))⟩

def testSites (a : ℤ) (b k l u : ℕ) : Finset ℤ :=
  (Finset.Ico l u).map (labelPosition a b k)

theorem test_sites_card (a : ℤ) (b k l u : ℕ) :
    (testSites a b k l u).card=u-l := by simp [testSites,Nat.card_Ico]

theorem test_sites_in_pad {N b k l u : ℕ} (hb : b∈starts N k) (hk : k∈scales N)
    (hu : u≤3*labelWidth k) (a x : ℤ) (hx : x∈testSites a b k l u) :
    a≤x ∧ x<a+(4*N:ℕ) := by
  obtain ⟨n,hn,rfl⟩:=Finset.mem_map.mp hx
  have small := (Finset.mem_Ico.mp hn).2
  have fit := start_two_right hb hk
  have le : b*labelWidth k+n<4*N := by omega
  have nz : (0:ℤ)≤((b*labelWidth k+n:ℕ):ℤ) := by positivity
  change _ ≤ a+((b*labelWidth k+n:ℕ):ℤ) ∧ a+((b*labelWidth k+n:ℕ):ℤ)<_
  have ez : ((b*labelWidth k+n:ℕ):ℤ)<((4*N:ℕ):ℤ) := by exact_mod_cast le
  exact ⟨by omega,by omega⟩

theorem test_sites_sign (a : ℤ) (b k l u : ℕ) (hu : u≤3*labelWidth k) (y : BinaryLine) :
    (∑ i∈Ico l u,siteSpin (localWord a b k y) i)=
      ∑ x∈testSites a b k l u,C186AT.sign (y x) := by
  rw [testSites,Finset.sum_map]
  apply Finset.sum_congr rfl
  intro i hi
  have lt := ((Finset.mem_Ico.mp hi).2).trans_le hu
  simp [siteSpin,lt,localWord,labelPosition,C186AR.view,spin,C186AT.sign,Nat.cast_add,add_assoc]

def meshTypes (L q : ℕ) : Finset (ℕ×ℕ) :=
  ((range (3*L/q+1)) ×ˢ (range (3*L/q+1))).filter (fun i => i.1 ≤ i.2)

theorem mesh_types_bound (L q : ℕ) :
    (meshTypes L q).card≤(3*L/q+1)^2 := by
  unfold meshTypes
  refine (Finset.card_filter_le _ _).trans_eq ?_
  rw [Finset.card_product,Finset.card_range,pow_two]

/-- Scalar threshold for the exact statistic implies a mesh test on the same
three-bin physical sites; later probability estimates may union over
the bounded mesh family without changing the environmental event. -/
theorem actual_bad_forces_mesh {a : ℤ} {N b k q : ℕ} {t : ℝ} {y : BinaryLine}
    (qt : 0<q) (lt : 0<Real.log t) (bad : b∈badLabels a N k t y) :
    ∃ j∈meshTypes (labelWidth k) q,
      (labelWidth k:ℝ)/Real.log t-2*(q:ℝ) <
        |(∑ x∈testSites a b k (j.1*q) (j.2*q),C186AT.sign (y x))| := by
  have dd := (Finset.mem_filter.mp bad).2
  have pp : 0≤(labelWidth k:ℝ)/Real.log t := by positivity
  obtain ⟨i,j,ij,jv,hh⟩:=round_actual_discrepancy qt (localWord a b k y) pp dd
  have jt : j*q≤3*labelWidth k :=
    (Nat.mul_le_mul_right q jv).trans (Nat.div_mul_le_self _ _)
  refine ⟨(i,j),?_,?_⟩
  · apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (ij.trans jv)),
      Finset.mem_range.mpr (Nat.lt_succ_of_le jv)⟩,ij⟩
  · rwa [test_sites_sign a b k (i*q) (j*q) jt y] at hh

end C186Tail
