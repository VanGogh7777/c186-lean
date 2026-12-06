module
public import C186BB.NativeContact
public import C186AV.Observed

@[expose] public section


/-! In the same settled line, subdivide the actual retained complete
prefixes into the original guarded interiors, never counting a
clipped guard or relocating any marked site. -/
namespace C186BC
open Set MeasureTheory C186AR C186AS C186AT C186AX C186BA C186BB C186AV C186AO
open scoped Classical ENNReal C186AR C186AS
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 900000

def retainedPrefixFloor (C : Config R) (W : ℕ) : ℕ :=
  ⌊readyFloor C W/2⌋₊

def packedCapacity (C : Config R) (W B : ℕ) : ℕ :=
  retainedPrefixFloor C W*(C.width/B)

/-- The fitted guarded interiors use exactly the original observation
word, including when the host is a shorter prefix of that word. -/
theorem packed_retained_guards {I : Type*} (C : Config R) (win : I→ℤ) (W : I→ℕ)
    (z : BinaryLine) (ret : z∈settledPrefixes C win W) (i : I)
    {N B r m : ℕ} (Wfit : W i≤N) (B0 : 0<B) (enough : r*m≤packedCapacity C (W i) B) :
    ∃ Q : GuardedBoxes (Fin r×Fin m) N B,
      ∀ j k,localWord Q (view (win i) N z) j k=false := by
  obtain ⟨A,nA,fit,sep,pure⟩ := ret i
  have f : retainedPrefixFloor C (W i)≤A.card := Nat.floor_le_of_le nA
  have Nfit : ∀ y∈A,win i≤y ∧ y+(C.width:ℤ)≤win i+(N:ℤ) := by
    intro y yp
    obtain ⟨l,r⟩ := fit y yp
    have S : (W i:ℤ)≤N := by exact_mod_cast Wfit
    exact ⟨l,r.trans (by omega)⟩
  exact guarded_boxes_from_tiles (win i) A B0 Nfit sep
    (enough.trans (Nat.mul_le_mul_right _ f)) z pure

private theorem natural_floor_half {x : ℝ} (x2 : 2≤x) : x/2≤(⌊x⌋₊:ℝ) := by
  have y := Nat.lt_floor_add_one x
  linarith

theorem natural_quotient_half {A B : ℕ} (B0 : 0<B) (fit : B≤A) :
    (A:ℝ)/(2*(B:ℝ))≤((A/B:ℕ):ℝ) := by
  have p : (0:ℝ)<B := by exact_mod_cast B0
  have n : 0<A/B := Nat.div_pos fit B0
  have f : A<B*(A/B+1) := Nat.lt_mul_div_succ A B0
  have d : A/B+1≤2*(A/B) := by omega
  have D : A≤2*B*(A/B) := by
    calc
      A≤B*(A/B+1) := f.le
      _≤B*(2*(A/B)) := Nat.mul_le_mul_left B d
      _=_ := by ring
  apply (div_le_iff₀ (by positivity)).mpr
  have E : (A:ℝ)≤2*(B:ℝ)*((A/B:ℕ):ℝ) := by exact_mod_cast D
  simpa [mul_comm,mul_left_comm,mul_assoc] using E

/-- Integer losses from both prefix count and subdivision are explicit. -/
theorem packed_capacity_lower (C : Config R) {W B : ℕ} (B0 : 0<B) (Bfit : B≤C.width)
    (runs : 0<W/(3*C.width)) (many : 2≤prefixFraction*(W:ℝ)/(96*(C.width:ℝ)^2)) :
    prefixFraction*(W:ℝ)/(384*(C.width:ℝ)*(B:ℝ))≤(packedCapacity C W B:ℝ) := by
  have S0 : (0:ℝ)<C.width := by exact_mod_cast C.positiveWidth
  have BP : (0:ℝ)<B := by exact_mod_cast B0
  have u := (physical_window_rates C W runs).1
  have uv : prefixFraction*(W:ℝ)/(96*(C.width:ℝ)^2)≤readyFloor C W/2 := by
    have u2 := div_le_div_of_nonneg_right u (by norm_num : (0:ℝ)≤2)
    convert u2 using 1
    ring
  have fn : prefixFraction*(W:ℝ)/(192*(C.width:ℝ)^2)≤(retainedPrefixFloor C W:ℝ) := by
    have a := (div_le_div_of_nonneg_right uv (by norm_num : (0:ℝ)≤2)).trans
      (natural_floor_half (many.trans uv))
    change _≤(⌊readyFloor C W/2⌋₊:ℝ)
    convert a using 1
    ring
  have bn := natural_quotient_half B0 Bfit
  unfold packedCapacity
  rw [Nat.cast_mul]
  have P : 0≤prefixFraction*(W:ℝ)/(192*(C.width:ℝ)^2) := by
    have := prefix_fraction_pos;positivity
  refine le_trans (le_of_eq ?_) (mul_le_mul fn bn (by positivity) (Nat.cast_nonneg _))
  field_simp
  ring

/-- Divide the actual disjoint boxes into r balanced batches; no
extra hidden channel independence is invoked at the packing step. -/
theorem packed_batch_intensity (C : Config R) {W B r : ℕ} (B0 : 0<B) (r0 : 0<r)
    (Bfit : B≤C.width) (runs : 0<W/(3*C.width))
    (many : 2≤prefixFraction*(W:ℝ)/(96*(C.width:ℝ)^2))
    (rfit : r≤packedCapacity C W B) :
    let m := packedCapacity C W B/r
    r*m≤packedCapacity C W B ∧
      prefixFraction*(W:ℝ)/(768*(C.width:ℝ)*(r:ℝ))≤(B:ℝ)*(m:ℝ) := by
  dsimp only
  refine ⟨?_,?_⟩
  · rw [Nat.mul_comm]
    exact Nat.div_mul_le_self _ _
  · have S0 : (0:ℝ)<C.width := by exact_mod_cast C.positiveWidth
    have BP : (0:ℝ)<B := by exact_mod_cast B0
    have RP : (0:ℝ)<r := by exact_mod_cast r0
    have a := packed_capacity_lower C B0 Bfit runs many
    have h := (div_le_div_of_nonneg_right a (show 0≤2*(r:ℝ) by positivity)).trans
      (natural_quotient_half r0 rfit)
    have z := mul_le_mul_of_nonneg_left h BP.le
    refine le_trans (le_of_eq ?_) z
    field_simp
    ring

end
end C186BC
