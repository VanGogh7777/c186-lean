module
public import C186AM.CutWidths

@[expose] public section


/-! Three thresholds of the same original uniform at every site. The
integer-bin realization is exact when the three positive scales divide
the strip horizon; it does not declare the level indicators independent. -/
noncomputable section
open Classical Set MeasureTheory C186AL C186AM
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false
namespace C186AN

theorem cut_le {H S D : ℕ} (S0 : 0<S) (SD : S≤D) :
    H/D≤H/S := Nat.div_le_div_left SD S0

theorem one_le_cut {H D : ℕ} (D0 : 0<D) (DH : D≤H) :
    1≤H/D := (Nat.le_div_iff_mul_le D0).mpr (by simpa using DH)

theorem original_depth_two_midpoint {S D H : ℕ} (S0 : 0<S) (D0 : 0<D)
    (sq : D*D=S*H) :
    (D:ℝ)=(S:ℝ)*((H:ℝ)/(S:ℝ))^((1:ℝ)/2) := by
  have hS : 0<(S:ℝ) := by exact_mod_cast S0
  have hD : 0<(D:ℝ) := by exact_mod_cast D0
  have hH : 0≤(H:ℝ) := by positivity
  have eq : (D:ℝ)*(D:ℝ)=(S:ℝ)*(H:ℝ) := by exact_mod_cast sq
  have b : ((D:ℝ)/(S:ℝ))^2=(H:ℝ)/(S:ℝ) := by
    field_simp
    nlinarith only [eq]
  rw [←Real.sqrt_eq_rpow,←b,Real.sqrt_sq (div_nonneg hD.le hS.le)]
  field_simp

theorem exact_nested_triple {H S D : ℕ} (hH : 0<H) (hS : 0<S) (hD : 0<D)
    (SD : S≤D) (sH : S∣H) (dH : D∣H) (g : Bool→Bool→Bool→ℝ) :
    ex (uniform (Fin H)) (fun z=>g (marker 1 z) (marker (H/D) z) (marker (H/S) z))=
      (1-1/(S:ℝ))*g false false false+
      (1/(S:ℝ)-1/(D:ℝ))*g false false true+
      (1/(D:ℝ)-1/(H:ℝ))*g false true true+
      (1/(H:ℝ))*g true true true := by
  let : Nonempty (Fin H) := ⟨⟨0,hH⟩⟩
  have A := one_le_cut hD (Nat.le_of_dvd hH dH)
  have B := cut_le (H:=H) hS SD
  have E (z : Fin H) : g (marker 1 z) (marker (H/D) z) (marker (H/S) z)=
      g false false false+
       (g false false true-g false false false)*(if z.val<H/S then 1 else 0)+
       (g false true true-g false false true)*(if z.val<H/D then 1 else 0)+
       (g true true true-g false true true)*(if z.val<1 then 1 else 0) := by
    by_cases a:z.val<1
    · have b:=a.trans_le A
      have c:=b.trans_le B
      simp [marker,a,b,c]
    · by_cases b:z.val<H/D
      · have c:=b.trans_le B
        simp [marker,a,b,c]
      · by_cases c:z.val<H/S <;> simp [marker,a,b,c]
  simp only [E,ex_add,ex_mul,ex_const uniform_law,cutoff_mass _ hH,
    cutoff_mass _ (Nat.div_le_self H S),cutoff_mass _ (Nat.div_le_self H D),
    Nat.cast_one,bottom_cutoff hS sH hH,bottom_cutoff hD dH hH]
  ring

theorem original_three_threshold_projection {H S D : ℕ} (hH : 0<H) (hS : 0<S) (hD : 0<D)
    (SD : S≤D) (sH : S∣H) (dH : D∣H) (g : Bool→Bool→Bool→ℝ) :
    let μ := (volume : Measure ℝ).restrict (Icc 0 1)
    ex (uniform (Fin H)) (fun z=>g (marker 1 z) (marker (H/D) z) (marker (H/S) z))=
      μ.real (Ioi (1/(S:ℝ)))*g false false false+
      μ.real (Ioc (1/(D:ℝ)) (1/(S:ℝ)))*g false false true+
      μ.real (Ioc (1/(H:ℝ)) (1/(D:ℝ)))*g false true true+
      μ.real (Iic (1/(H:ℝ)))*g true true true := by
  intro μ
  have s : 0<(S:ℝ) := by exact_mod_cast hS
  have d : 0<(D:ℝ) := by exact_mod_cast hD
  have h : 0<(H:ℝ) := by exact_mod_cast hH
  have x : (1/(H:ℝ))≤1/(D:ℝ) := one_div_le_one_div_of_le d (by exact_mod_cast Nat.le_of_dvd hH dH)
  have y : (1/(D:ℝ))≤1/(S:ℝ) := one_div_le_one_div_of_le s (by exact_mod_cast SD)
  have w : (1/(S:ℝ))≤1 := by
    refine (div_le_iff₀ s).mpr ?_
    simpa only [one_mul] using (show (1:ℝ)≤S by exact_mod_cast hS)
  have a:=uniform_interval_categories (by positivity : 0≤1/(H:ℝ)) x (y.trans w)
  have b:=uniform_interval_categories (by positivity : 0≤1/(D:ℝ)) y w
  change μ.real (Iic (1/(H:ℝ)))=1/(H:ℝ) ∧ _ ∧ _ at a
  change μ.real (Iic (1/(D:ℝ)))=1/(D:ℝ) ∧ _ ∧ _ at b
  rw [a.1,a.2.1,b.2.1,b.2.2,exact_nested_triple hH hS hD SD sH dH]

theorem independent_site_projection {I : Type*} [Fintype I] {H S D : ℕ}
    (hH : 0<H) (hS : 0<S) (hD : 0<D) (SD : S≤D) (sH : S∣H) (dH : D∣H)
    (g : I→Bool→Bool→Bool→ℝ) :
    let μ := (volume : Measure ℝ).restrict (Icc 0 1)
    ex (actualBins I H) (fun z=>∏ i,g i (marker 1 (z i)) (marker (H/D) (z i)) (marker (H/S) (z i)))=
      ∏ i,(μ.real (Ioi (1/(S:ℝ)))*g i false false false+
      μ.real (Ioc (1/(D:ℝ)) (1/(S:ℝ)))*g i false false true+
      μ.real (Ioc (1/(H:ℝ)) (1/(D:ℝ)))*g i false true true+
      μ.real (Iic (1/(H:ℝ)))*g i true true true) := by
  intro μ
  unfold actualBins
  rw [independent_factor (fun _ : I=>uniform (Fin H)) (fun i (u : Fin H)=>g i (marker 1 u) (marker (H/D) u) (marker (H/S) u))]
  exact Finset.prod_congr rfl (fun i _=>original_three_threshold_projection hH hS hD SD sH dH (g i))

end C186AN
