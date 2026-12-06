module
public import C186Tail.Moments
public import C186Tail.Groups

@[expose] public section

/-! Deterministic rounded-test census for the very same adverse labels.
It selects a color and mesh interval type without changing the event. -/
noncomputable section
namespace C186Tail
open Classical Finset MeasureTheory C186AT C186Intensity C186Pivot
open scoped ENNReal C186AR
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000

abbrev MeshColor := (ℕ×ℕ)×ℕ

def meshColors (k q : ℕ) : Finset MeshColor :=
  meshTypes (labelWidth k) q ×ˢ range 4

def colorLabels (U : Finset ℕ) (c : ℕ) : Finset ℕ :=
  U.filter (fun b=>b%4=c)

def cellSites (a : ℤ) (k q : ℕ) (c : MeshColor) (b : ℕ) : Finset ℤ :=
  testSites a b k (c.1.1*q) (c.1.2*q)

theorem cell_sites_upper {k q : ℕ} {c : MeshColor} (h : c∈meshColors k q) :
    c.1.2*q≤3*labelWidth k := by
  have s := (Finset.mem_product.mp h).1
  have r : c.1.2≤3*labelWidth k/q :=
    Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_filter.mp s).1).2)
  exact (Nat.mul_le_mul_right q r).trans (Nat.div_mul_le_self _ _)

theorem cell_sites_card {k q : ℕ} {c : MeshColor} (h : c∈meshColors k q) (a : ℤ) (b : ℕ) :
    (cellSites a k q c b).card≤3*labelWidth k := by
  rw [cellSites,test_sites_card]
  exact (Nat.sub_le _ _).trans (cell_sites_upper h)

/-- Same relative mesh type and residue-class labels have disjoint real
site sets. No restriction to an independent proxy word is being made. -/
theorem native_mesh_cells_disjoint {k q : ℕ} {c : MeshColor} (h : c∈meshColors k q)
    (a : ℤ) (U : Finset ℕ) :
    Pairwise (fun (b b' : colorLabels U c.2)=>Disjoint (cellSites a k q c b.val) (cellSites a k q c b'.val)) := by
  intro b b' ne
  have nb : b.val≠b'.val := fun t=>ne (Subtype.ext t)
  have bC := (Finset.mem_filter.mp b.property).2
  have b'C := (Finset.mem_filter.mp b'.property).2
  let width := labelWidth k
  have wp : 0<width := pow_pos (by decide : 0<(2:ℕ)) k
  have upper := cell_sites_upper h
  have ordered (b₁ b₂ : ℕ) (apart : b₁+4≤b₂) :
      Disjoint (cellSites a k q c b₁) (cellSites a k q c b₂) := by
    apply Finset.disjoint_left.mpr
    intro x x1 x2
    obtain ⟨i,hi,eq1⟩:=Finset.mem_map.mp x1
    obtain ⟨j,_,eq2⟩:=Finset.mem_map.mp x2
    have up := ((Finset.mem_Ico.mp hi).2).trans_le upper
    change i < 3*width at up
    have D := Nat.mul_le_mul_right width apart
    rw [Nat.add_mul] at D
    have E : b₁*width+i<b₂*width+j := by omega
    have Z : (labelPosition a b₁ k) i < (labelPosition a b₂ k) j := by
      change a+((b₁*width+i:ℕ):ℤ)<a+((b₂*width+j:ℕ):ℤ)
      have C : ((b₁*width+i:ℕ):ℤ)<((b₂*width+j:ℕ):ℤ) := by exact_mod_cast E
      omega
    exact (not_lt_of_ge (eq1.trans eq2.symm).symm.le) Z
  rcases lt_or_gt_of_ne nb with lt|lt
  · exact ordered b.val b'.val (by omega)
  · exact (ordered b'.val b.val (by omega)).symm

def meshEnergy (a : ℤ) (k q p : ℕ) (U : Finset ℕ) (c : MeshColor) (y : BinaryLine) : ℝ :=
  ∑ b∈colorLabels U c.2,(C186AK.blockSum (cellSites a k q c b) y/(labelWidth k:ℝ))^(2*p)

private theorem even_energy_nonneg (x : ℝ) (p : ℕ) : 0≤x^(2*p) := by
  rw [pow_mul]
  exact pow_nonneg (sq_nonneg _) _

/-- A large exact native bad count places its stated mass in at least
one actual same-color mesh row, for either the quadratic or quartic
test power. Every selected relative point is one of the native sites. -/
theorem native_bad_mass_forces_mesh_row {a : ℤ} {N k q p : ℕ} {t v : ℝ}
    {y : BinaryLine} (U : Finset ℕ)
    (qt : 0<q) (lt : 0<Real.log t)
    (gap : 0<(labelWidth k:ℝ)/Real.log t-2*(q:ℝ))
    (excess : v*(meshColors k q).card <
      ((U∩badLabels a N k t y).card:ℝ)*
        (((labelWidth k:ℝ)/Real.log t-2*(q:ℝ))/(labelWidth k:ℝ))^(2*p)) :
    ∃ c∈meshColors k q,v<meshEnergy a k q p U c y := by
  let Z := meshColors k q
  let B := badLabels a N k t y
  let δ := ((labelWidth k:ℝ)/Real.log t-2*(q:ℝ))/(labelWidth k:ℝ)
  let P (b : ℕ) (c : MeshColor) : ℝ :=
    if b%4=c.2 then (C186AK.blockSum (cellSites a k q c b) y/(labelWidth k:ℝ))^(2*p) else 0
  have p0 (b : ℕ) (c : MeshColor) : 0≤P b c := by
    unfold P
    split <;> first | exact even_energy_nonneg _ _ | exact le_rfl
  have each (b : ℕ) (_ : b∈U) : (if b∈B then δ^(2*p) else 0)≤∑ c∈Z,P b c := by
    by_cases h : b∈B
    · rw [ite_eq_left h]
      obtain ⟨r,hr,w⟩:=actual_bad_forces_mesh qt lt h
      let c : MeshColor := (r,b%4)
      have cz : c∈Z := Finset.mem_product.mpr ⟨hr,Finset.mem_range.mpr (Nat.mod_lt _ (by decide))⟩
      apply le_trans _ (single_le_sum (fun j _=>p0 b j) cz)
      have L : (0:ℝ)<(labelWidth k:ℝ) := by exact_mod_cast pow_pos (by decide : 0<(2:ℕ)) k
      have D : 0≤δ := div_nonneg gap.le L.le
      have W : δ≤|(C186AK.blockSum (cellSites a k q c b) y)/(labelWidth k:ℝ)| := by
        rw [abs_div,abs_of_pos L]
        apply div_le_div_of_nonneg_right _ L.le
        simpa only [C186AK.blockSum,C186AK.spin,C186AT.sign,cellSites,c] using w.le
      rw [show P b c=(C186AK.blockSum (cellSites a k q c b) y/(labelWidth k:ℝ))^(2*p) by simp [P,c]]
      have R := pow_le_pow_left₀ D W (2*p)
      rw [show |(C186AK.blockSum (cellSites a k q c b) y/(labelWidth k:ℝ))|^(2*p)=
          (C186AK.blockSum (cellSites a k q c b) y/(labelWidth k:ℝ))^(2*p) by
        rw [pow_mul,pow_mul,sq_abs]] at R
      exact R
    · rw [ite_eq_right h]
      exact Finset.sum_nonneg (fun c _=>p0 b c)
  have eq (c : MeshColor) : (∑ b∈U,P b c)=meshEnergy a k q p U c y := by
    unfold P meshEnergy colorLabels
    rw [Finset.sum_filter]
  have F : (((U∩B).card:ℕ):ℝ)*δ^(2*p) ≤ ∑ c∈Z,meshEnergy a k q p U c y := by
    calc
      _ = ∑ b∈U,if b∈B then δ^(2*p) else 0 := by
        rw [←Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.sum_const,nsmul_eq_mul]
      _ ≤ ∑ b∈U,∑ c∈Z,P b c := Finset.sum_le_sum each
      _ = _ := by rw [Finset.sum_comm]; exact Finset.sum_congr rfl (fun c _=>eq c)
  by_contra! absent
  have G := Finset.sum_le_sum (s:=Z) absent
  rw [Finset.sum_const,nsmul_eq_mul,mul_comm] at G
  exact (not_lt_of_ge (F.trans G)) excess

end C186Tail
