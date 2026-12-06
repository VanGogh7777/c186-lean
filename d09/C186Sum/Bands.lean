module
public import C186Factorial.Bound
public import C186Intensity.Native
import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-! The short and long cuts both use the literal row/column inverse entries,
not the full-row functional (which includes short gains on a long band). -/
namespace C186Sum
open Classical Finset C186F C186AO C186AL C186B C186Pivot C186Intensity U8V
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

private theorem prefixGain_sites {N : ℕ} (x : Fin N→Bool) (row : Bool) (e : Fin N)
    (u v : ℝ) {j : ℕ} (jn : j≤pathLen row e) :
    prefixGain (C186AJ.gain u v) (observedPath x row e) j =
      ∑ i∈range j,(gainWord u v x)[pathIdx row e.val i]?.getD 0 := by
  let L := observedPath x row e
  have Ll : L.length=pathLen row e := by simp [L,observedPath]
  have jl : j≤(L.map (C186AJ.gain u v)).length := by simpa [Ll] using jn
  have read := C186B.sum_take_drop (L.map (C186AJ.gain u v)) 0 j (by simpa using jl)
  change ((L.take j).map (C186AJ.gain u v)).sum = _
  have htake : (L.take j).map (C186AJ.gain u v)=(L.map (C186AJ.gain u v)).take j := by simp
  rw [htake]
  simp only [List.drop_zero,Nat.zero_add] at read
  rw [read]
  apply sum_congr rfl
  intro i hi
  have ii : i<pathLen row e := (mem_range.mp hi).trans_le jn
  have e0 := (pathEmbedding row e ⟨i,ii⟩).isLt
  change pathIdx row e.val i<N at e0
  have mm : i<(L.map (C186AJ.gain u v)).length := by simpa [Ll] using ii
  have gN : pathIdx row e.val i<(gainWord u v x).length := by simpa [gainWord] using e0
  rw [List.getElem?_eq_getElem mm,List.getElem?_eq_getElem gN]
  simp only [Option.getD_some,List.getElem_map,L,observedPath,List.getElem_ofFn,gainWord]
  congr 1

private theorem exact_band_entry {n k : ℕ} (x : Fin n→Bool) (u v t : ℝ)
    (row : Bool) (e : Fin n) {i : ℕ} (hi : i∈bandSites 0 n k row e.val) :
    let j := span row e.val i
    (2:ℕ)^k≤j ∧ j<2*2^k ∧ j≤pathLen row e ∧
    sideMass (diagonal u v x) (Real.exp (-t)) row e.val i =
      Real.exp (prefixGain (C186AJ.gain u v) (observedPath x row e) j-t) := by
  let j := span row e.val i
  obtain ⟨si,su⟩ := span_of_mem hi
  obtain ⟨ib,ord,_⟩ := mem_filter.mp hi
  have iN : i<n := by simpa using (mem_Ico.mp ib).2
  have eN := e.isLt
  have jn : j≤pathLen row e := by
    cases row <;> simp only [j,span,pathLen,lowerEnd,upperEnd,Bool.false_eq_true,ite_false,ite_true] at * <;> omega
  refine ⟨si,su,jn,?_⟩
  have pre := prefixGain_sites x row e u v jn
  let S := gainWord u v x
  have sz : S.length=n := by simp [S,gainWord]
  rw [sub_eq_neg_add,Real.exp_add]
  unfold sideMass diagonal
  apply congrArg (fun a=>Real.exp (-t)*a)
  cases row
  · simp only [j,span,lowerEnd,upperEnd,pathIdx,Bool.false_eq_true,ite_false] at *
    have eq := powered_entry S i e.val (by simpa [sz] using iN) ord 1
    simp only [Real.rpow_one,one_mul] at eq
    rw [eq,sum_take_drop _ _ _ (by simp only [sz]; omega),pre]
  · simp only [j,span,lowerEnd,upperEnd,pathIdx,ite_true] at *
    have eq := powered_entry S e.val i (by simp [sz]) ord 1
    simp only [Real.rpow_one,one_mul] at eq
    rw [eq,sum_take_drop _ _ _ (by simp only [sz]; omega),pre]
    congr 1
    rw [←Finset.sum_range_reflect (fun q=>S[e.val-q]?.getD 0) (e.val-i+1)]
    apply sum_congr rfl; intro j hj
    have jp := mem_range.mp hj
    congr 2; omega

private theorem pathLen_le {n : ℕ} (row : Bool) (e : Fin n) : pathLen row e≤n := by
  have := e.isLt
  cases row <;> simp only [pathLen,Bool.false_eq_true,ite_false,ite_true] <;> omega

private theorem cardinal_band {n k : ℕ} (row : Bool) (e : Fin n) :
    (bandSites 0 n k row e.val).card≤n := by
  unfold bandSites
  have h := card_filter_le (s:=Ico 0 (0+n))
    (fun i=>lowerEnd row e.val i≤upperEnd row e.val i ∧ Nat.log 2 (span row e.val i)=k)
  simpa using h

private theorem prefix_le {u v : ℝ} (u0 : 0≤u) (uv : u≤v) (xs : List Bool) (j : ℕ) :
    prefixGain (C186AJ.gain u v) xs j≤u*(j:ℝ) := by
  induction j generalizing xs with
  | zero => simp [prefixGain]
  | succ j step =>
    cases xs with
    | nil =>
      simp only [prefixGain,List.take_nil,List.map_nil,List.sum_nil]
      positivity
    | cons b xs =>
      have A : C186AJ.gain u v b≤u := by cases b <;> simp [C186AJ.gain]; linarith
      rw [gain_succ,Nat.cast_succ]
      linarith only [A,step xs]

theorem native_band_short {n : ℕ} (x : Fin n→Bool) {u v : ℝ} (u0 : 0≤u) (uv : u≤v)
    (t : ℝ) (k : ℕ) (row : Bool) (e : Fin n) :
    bandMass (diagonal u v x) (Real.exp (-t)) 0 n k row e.val≤
      n*Real.exp (2*u*((2:ℕ)^k:ℝ)-t) := by
  unfold bandMass
  calc
    _ ≤ ∑ _i∈bandSites 0 n k row e.val,Real.exp (2*u*((2:ℕ)^k:ℝ)-t) := by
      apply sum_le_sum
      intro i si
      obtain ⟨_,jLt,_,eq⟩ := exact_band_entry x u v t row e si
      rw [eq]
      apply Real.exp_le_exp.mpr
      have jB : (span row e.val i:ℝ)≤2*((2:ℕ)^k:ℝ) := by exact_mod_cast jLt.le
      have m := mul_le_mul_of_nonneg_left jB u0
      have b := prefix_le u0 uv (observedPath x row e) (span row e.val i)
      linarith only [m,b]
    _ = (bandSites 0 n k row e.val).card*Real.exp (2*u*((2:ℕ)^k:ℝ)-t) := by
      simp [nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast cardinal_band (k:=k) row e)
      (Real.exp_pos _).le

private theorem local_long_witness {n : ℕ} (x : Fin n→Bool) (u v t H w : ℝ)
    (k : ℕ) (row : Bool) (e : Fin n) (threshold : (n:ℝ)*Real.exp (H-t)≤w)
    (fire : w<bandMass (diagonal u v x) (Real.exp (-t)) 0 n k row e.val) :
    ∃ j∈Finset.Icc ((2:ℕ)^k) n, j≤pathLen row e ∧
      H<prefixGain (C186AJ.gain u v) (observedPath x row e) j := by
  by_contra! no
  have h : bandMass (diagonal u v x) (Real.exp (-t)) 0 n k row e.val≤
      (n:ℝ)*Real.exp (H-t) := by
    unfold bandMass
    calc
      _ ≤ ∑ _i∈bandSites 0 n k row e.val,Real.exp (H-t) := by
        apply sum_le_sum
        intro i si
        obtain ⟨lo,_,pl,eq⟩ := exact_band_entry x u v t row e si
        rw [eq]
        exact Real.exp_le_exp.mpr (sub_le_sub_right
          (no _ (mem_Icc.mpr ⟨lo,pl.trans (pathLen_le row e)⟩) pl) _)
      _ = (bandSites 0 n k row e.val).card*Real.exp (H-t) := by simp [nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast cardinal_band (k:=k) row e)
        (Real.exp_pos _).le
  exact (fire.trans_le h).not_ge threshold

private theorem uniform_prefix_mgf {γ u v Γ σ : ℝ} (γ0 : 0≤γ) (γΓ : γ≤Γ)
    (u0 : 0<u) (uv : u<v) (σp : 0<σ) (z : Bool) :
    C186F.mgf (C186AJ.weight γ z) (C186AJ.gain u v) σ≤C186AJ.worst Γ u v σ := by
  apply (C186AJ.mgf_worst γ0 u0 uv σp z).trans
  rw [C186AJ.worst_formula,C186AJ.worst_formula]
  have h := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (show -v≤u by linarith) σp.le)
  nlinarith only [mul_nonneg (sub_nonneg.mpr γΓ) (sub_nonneg.mpr h)]

theorem native_large_three_bin {N : ℕ} (y : Fin N→Bool) {γ u v Γ σ : ℝ}
    (γ0 : 0≤γ) (γΓ : γ≤Γ) (Γ1 : Γ≤1) (u0 : 0<u) (uv : u<v) (σp : 0<σ)
    (q0 : 0≤C186AJ.worst Γ u v σ) (q1 : C186AJ.worst Γ u v σ≤1)
    (t H : ℝ) (w : ℕ→ℝ) (b k : ℕ) (fit : b*2^k+3*2^k≤N)
    (threshold : ((3*2^k:ℕ):ℝ)*Real.exp (H-t)≤w k) :
    nativeLabelProb γ u v t y w b k≤
      2*((3*2^k:ℕ):ℝ)^2*Real.exp (-σ*H)*(C186AJ.worst Γ u v σ)^((2:ℕ)^k) := by
  have γ1 := γΓ.trans Γ1
  rw [C186Factorial.completedLabelProb_eq γ0 γ1 u v t y w (b,k) fit]
  let n := 3*(2:ℕ)^k
  let L := (2:ℕ)^k
  let z := view fit y
  let q := C186AJ.worst Γ u v σ
  let R := Icc L n
  let G (row : Bool) (e : Fin n) (j : ℕ) (x : Fin n→Bool) : ℝ :=
    if j≤pathLen row e then
      Real.exp (σ*prefixGain (C186AJ.gain u v) (observedPath x row e) j-σ*H)
    else 0
  have G0 (row : Bool) (e : Fin n) (j : ℕ) (x : Fin n→Bool) : 0≤G row e j x := by
    unfold G
    split <;> positivity
  have term (row : Bool) (e : Fin n) (j : ℕ) (jR : j∈R) :
      ex (C186AK.kernel γ z) (G row e j)≤Real.exp (-σ*H)*q^L := by
    by_cases jh : j≤pathLen row e
    · have eq : G row e j=fun x=>Real.exp (-σ*H)*
          Real.exp (σ*prefixGain (C186AJ.gain u v) (observedPath x row e) j) := by
          funext x; dsimp only [G]; rw [ite_eq_left jh,←Real.exp_add]; congr 1; ring
      rw [eq,ex_mul, path_expect γ0 γ1 z row e
          (fun xs=>Real.exp (σ*prefixGain (C186AJ.gain u v) xs j))]
      rw [moment_exact _ (fun _=>C186AJ.site_law γ0 γ1 _) _ _ _ _ jh]
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      have bound : (∏ i∈range j,mg (fun a=>C186AJ.weight γ (latentPath z row e a))
          (C186AJ.gain u v) σ (0+i))≤q^j := by
        rw [←card_range j,←prod_const,card_range]
        apply prod_le_prod₀
        · intro i ih
          unfold mg
          exact sum_nonneg (fun b _=>mul_nonneg ((C186AJ.site_law γ0 γ1 _).1 b) (Real.exp_pos _).le)
        · intro i ih
          simpa only [mg,C186F.mgf,mul_comm σ] using
            uniform_prefix_mgf γ0 γΓ u0 uv σp (latentPath z row e (0+i))
      apply bound.trans
      have jj := (mem_Icc.mp jR).1
      rw [show j=L+(j-L) by omega,pow_add]
      exact mul_le_of_le_one_right (pow_nonneg q0 _) (pow_le_one₀ q0 q1)
    · have eq : G row e j=fun _=>0 := by funext x; simp [G,jh]
      rw [eq,ex_const (physical_channel_law γ0 γ1 z)]
      exact mul_nonneg (Real.exp_pos _).le (pow_nonneg q0 _)
  let F (x : Fin n→Bool) := indicator (∃ (row : Bool) (e : Fin n),
    w k<bandMass (diagonal u v x) (Real.exp (-t)) 0 n k row e.val)
  change ex (C186AK.kernel γ z) F≤_
  have point (x : Fin n→Bool) : F x≤∑ p : Bool×Fin n,∑ j∈R,G p.1 p.2 j x := by
    unfold F indicator
    split_ifs with ev
    · obtain ⟨row,e,h⟩ := ev
      obtain ⟨j,jR,jpath,jg⟩ := local_long_witness x u v t H (w k) k row e threshold h
      have one : 1≤G row e j x := by
        dsimp only [G]
        rw [ite_eq_left jpath,←Real.exp_zero]
        exact Real.exp_le_exp.mpr (by nlinarith only [mul_nonneg σp.le (sub_nonneg.mpr jg.le)])
      exact one.trans ((single_le_sum (fun i _=>G0 row e i x) jR).trans
        (single_le_sum (fun p _=>sum_nonneg (fun i _=>G0 p.1 p.2 i x)) (mem_univ (row,e))))
    · exact sum_nonneg (fun p _=>sum_nonneg (fun i _=>G0 p.1 p.2 i x))
  have card : (R.card:ℝ)≤n := by
    have l0 : 0<L := by unfold L; positivity
    unfold R
    rw [Nat.card_Icc]
    exact_mod_cast (show n+1-L≤n by omega)
  calc
    _ ≤ ex (C186AK.kernel γ z) (fun x=>∑ p : Bool×Fin n,∑ j∈R,G p.1 p.2 j x) :=
      ex_mono (physical_channel_law γ0 γ1 z) point
    _ = ∑ p : Bool×Fin n,∑ j∈R,ex (C186AK.kernel γ z) (G p.1 p.2 j)  := by
      rw [ex_sum]
      apply sum_congr rfl
      intro p _
      unfold C186AL.ex
      simp_rw [mul_sum]
      exact Finset.sum_comm
    _ ≤ ∑ _p : Bool×Fin n,∑ _j∈R,Real.exp (-σ*H)*q^L :=
      sum_le_sum (fun p _=>sum_le_sum (fun j hj=>term p.1 p.2 j hj))
    _ = (2*(n:ℝ))*(R.card:ℝ)*(Real.exp (-σ*H)*q^L) := by
      simp [nsmul_eq_mul]; ring
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left card (show (0:ℝ)≤2*(n:ℝ) by positivity)
      have e := mul_le_mul_of_nonneg_right h
        (mul_nonneg (Real.exp_pos (-σ*H)).le (pow_nonneg q0 L))
      have eq : 2*(n:ℝ)*n*(Real.exp (-σ*H)*q^L)=2*(n:ℝ)^2*Real.exp (-σ*H)*q^L := by ring
      exact e.trans_eq eq

end
end C186Sum

