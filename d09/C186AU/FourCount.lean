module
public import C186AU.BinomialTape
public import Mathlib.RingTheory.Polynomial.Pochhammer

@[expose] public section


/-! A concrete positive four-moment correction at the all-one count.
Transport central binomial mass to five neighboring count windows. Their overlap
is harmless; each term uses at most one fifth of the original count mass. -/
namespace C186AU
open Finset
open scoped Classical
noncomputable section
set_option linter.unusedSimpArgs false

def quarticWeights (x : ℝ) (i : Fin 5) : ℝ :=
  ![(x-1)*(x-2)*(x-3)*(x-4)/24,
    x*(x-2)*(x-3)*(x-4)/(-6),
    x*(x-1)*(x-3)*(x-4)/4,
    x*(x-1)*(x-2)*(x-4)/(-6),
    x*(x-1)*(x-2)*(x-3)/24] i

theorem quarticWeights_factorial (a b x : ℝ) {r : ℕ} (hr : r≤4) :
    (∑ i : Fin 5,quarticWeights x i*(descPochhammer ℝ r).eval (a+b*(i.val:ℝ))) =
      (descPochhammer ℝ r).eval (a+b*x) := by
  interval_cases r <;>
    norm_num [quarticWeights,Fin.sum_univ_succ,descPochhammer_succ_eval] <;> ring

theorem quarticWeights_bound {x U : ℝ} (xl : 4≤x) (xu : x≤U) (i : Fin 5) :
    |quarticWeights x i| ≤ U^4 := by
  have U0 : 0≤U := by linarith
  have z : ∀ j : ℝ,0≤j → j≤4 → |x-j|≤U := by
    intro j j0 j4
    rw [abs_of_nonneg (by linarith)]
    linarith
  have z0 : |x|≤U := by simpa using z 0 (by norm_num) (by norm_num)
  have B {a b c d v : ℝ} (A : |a|≤U) (B : |b|≤U) (C : |c|≤U) (D : |d|≤U)
      (hv : 1≤|v|) : |a*b*c*d/v|≤U^4 := by
    rw [abs_div]
    apply (div_le_self (abs_nonneg _) hv).trans
    rw [abs_mul,abs_mul,abs_mul,pow_succ,pow_succ,pow_succ,pow_one]
    gcongr
  have a1 := z 1 (by norm_num) (by norm_num)
  have a2 := z 2 (by norm_num) (by norm_num)
  have a3 := z 3 (by norm_num) (by norm_num)
  have a4 := z 4 (by norm_num) (by norm_num)
  fin_cases i
  · exact B a1 a2 a3 a4 (by norm_num)
  · exact B z0 a2 a3 a4 (by norm_num)
  · exact B z0 a1 a3 a4 (by norm_num)
  · exact B z0 a1 a2 a4 (by norm_num)
  · exact B z0 a1 a2 a3 (by norm_num)

theorem quartic_choose_identity {n L k r : ℕ} (hL : 0<L) (hr : r≤4) :
    (∑ i : Fin 5,quarticWeights (((n:ℝ)-k)/L) i*((k+L*i.val).choose r:ℝ)) =
      (n.choose r:ℝ) := by
  have lp : (0:ℝ)<L := by exact_mod_cast hL
  simp_rw [Nat.cast_choose_eq_descPochhammer_div ℝ,Nat.cast_add,Nat.cast_mul,←mul_div_assoc,←sum_div,
    quarticWeights_factorial _ _ _ hr]
  congr 2
  field_simp
  ring

def endpointPayment (n L : ℕ) : ℝ :=
  Real.exp (-128)*((L:ℝ)/(n:ℝ))^4/5

def momentDebit (n L : ℕ) (p : ℝ) (i : Fin 5) (j : ℕ) : ℝ :=
  if j ∈ (centralCounts n L p).image (fun k=>k+L*i.val) then
    countAtom n p (j-L*i.val)*quarticWeights (((n:ℝ)-(j-L*i.val:ℕ))/L) i
  else 0

def raisedCounts (n L : ℕ) (p : ℝ) (j : ℕ) : ℝ :=
  countAtom n p j+
    (if j=n then endpointPayment n L*∑ k∈centralCounts n L p,countAtom n p k else 0)-
    ∑ i : Fin 5,endpointPayment n L*momentDebit n L p i j

theorem payment_nonnegative (n L : ℕ) : 0≤endpointPayment n L := by
  unfold endpointPayment
  positivity

theorem momentDebit_budget {n L : ℕ} {p : ℝ} (hL : 16≤L)
    (hp : 0≤p) (h1 : p≤1/2) (hu : (L:ℝ)^2≤(n:ℝ)*p)
    (i : Fin 5) (j : ℕ) :
    endpointPayment n L*momentDebit n L p i j ≤ countAtom n p j/5 := by
  have base0 : 0≤countAtom n p j := countAtom_nonneg hp (by linarith)
  unfold momentDebit
  split
  · rename_i hit
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hit
    rw [Nat.add_sub_cancel]
    have hd : L*i.val≤4*L := by
      have e : i.val≤4 := by omega
      nlinarith
    have hkn := translated_central_density hL hp h1 hu hk hd
    have highest := (translated_central_density hL hp h1 hu hk (d:=4*L) le_rfl).1
    have lp : (0:ℝ)<L := by exact_mod_cast (show 0<L by omega)
    have np : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
    have high : (k:ℝ)+4*(L:ℝ)≤n := by exact_mod_cast highest
    have klo : (0:ℝ)≤k := by positivity
    have lower : 4≤((n:ℝ)-k)/L := (le_div_iff₀ lp).2 (by linarith)
    have upper : ((n:ℝ)-k)/L≤(n:ℝ)/L := div_le_div_of_nonneg_right (by linarith) lp.le
    have wt := (le_abs_self _).trans (quarticWeights_bound lower upper i)
    calc
      _ ≤ endpointPayment n L*(countAtom n p k*((n:ℝ)/L)^4) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left wt (countAtom_nonneg hp (by linarith)))
          (payment_nonnegative ..)
      _ = Real.exp (-128)*countAtom n p k/5 := by
        unfold endpointPayment
        field_simp
      _ ≤ _ := div_le_div_of_nonneg_right hkn.2 (by norm_num)
  · simpa using div_nonneg base0 (show (0:ℝ)≤5 by norm_num)

theorem raisedCounts_nonneg {n L : ℕ} {p : ℝ} (hL : 16≤L)
    (hp : 0≤p) (h1 : p≤1/2) (hu : (L:ℝ)^2≤(n:ℝ)*p) (j : ℕ) :
    0≤raisedCounts n L p j := by
  have S := sum_le_sum (s:=univ) (fun (i : Fin 5) _=>momentDebit_budget hL hp h1 hu i j)
  simp at S
  have E : 0≤(if j=n then endpointPayment n L*∑ k∈centralCounts n L p,countAtom n p k else 0) := by
    split
    · exact mul_nonneg (payment_nonnegative ..)
        (sum_nonneg fun _ _=>countAtom_nonneg hp (by linarith))
    · norm_num
  unfold raisedCounts
  linarith

theorem debit_exact_test {n L : ℕ} {p : ℝ} (hL : 16≤L)
    (hp : 0≤p) (h1 : p≤1/2) (hu : (L:ℝ)^2≤(n:ℝ)*p)
    (i : Fin 5) (f : ℕ→ℝ) :
    (∑ j∈Iic n,momentDebit n L p i j*f j) =
      ∑ k∈centralCounts n L p,countAtom n p k*quarticWeights (((n:ℝ)-k)/L) i*f (k+L*i.val) := by
  let Z := (centralCounts n L p).image (fun k=>k+L*i.val)
  have Zsub : Z⊆Iic n := by
    intro j hj
    obtain ⟨k,hk,rfl⟩:=mem_image.mp hj
    apply mem_Iic.mpr (translated_central_density hL hp h1 hu hk _).1
    have e : i.val≤4 := by omega
    nlinarith
  calc
    _ = ∑ j∈Z,momentDebit n L p i j*f j := by
      symm
      apply sum_subset Zsub
      intro j _ hn
      simp [momentDebit,show j∉(centralCounts n L p).image (fun k=>k+L*i.val) from hn]
    _ = _ := by
      unfold Z
      rw [sum_image (by intro a _ b _ h;dsimp at h;omega)]
      apply sum_congr rfl
      intro k hk
      have hI := mem_image_of_mem (fun k=>k+L*i.val) hk
      simp [momentDebit,hI]

theorem raisedCounts_exact_test {n L r : ℕ} {p : ℝ} (hL : 16≤L)
    (hp : 0≤p) (h1 : p≤1/2) (hu : (L:ℝ)^2≤(n:ℝ)*p) (hr : r≤4) (hrn : r≤n) :
    ∑ j∈Iic n,raisedCounts n L p j*(j.choose r:ℝ)=(n.choose r:ℝ)*p^r := by
  let c := endpointPayment n L
  let W := ∑ k∈centralCounts n L p,countAtom n p k
  have D : ∑ j∈Iic n,(∑ i : Fin 5,c*momentDebit n L p i j)*(j.choose r:ℝ) =
      c*W*(n.choose r:ℝ) := by
    simp_rw [sum_mul, mul_assoc, ←mul_sum]
    rw [sum_comm]
    simp_rw [debit_exact_test hL hp h1 hu _ (fun j=>(j.choose r:ℝ))]
    rw [sum_comm]
    simp_rw [mul_assoc,←mul_sum,quartic_choose_identity (show 0<L by omega) hr]
    rw [←sum_mul]
  have E : (∑ j∈Iic n,(if j=n then c*W else 0)*(j.choose r:ℝ)) =
      c*W*(n.choose r:ℝ) := by
    simp_rw [ite_mul,zero_mul]
    rw [sum_eq_single n]
    · simp
    · intro j _ hj;simp [hj]
    · simp
  unfold raisedCounts
  simp_rw [sub_mul,add_mul,sum_sub_distrib,sum_add_distrib]
  change (∑ j ∈ Iic n,countAtom n p j*(j.choose r:ℝ))+
      (∑ j∈Iic n,(if j=n then c*W else 0)*(j.choose r:ℝ))-
      (∑ j∈Iic n,(∑ i : Fin 5,c*momentDebit n L p i j)*(j.choose r:ℝ))=_
  rw [D,E,add_sub_cancel_right,binomial_factorial_carrier n r p hrn]

theorem raisedCounts_total {n L : ℕ} {p : ℝ} (hL : 16≤L)
    (hp : 0≤p) (h1 : p≤1/2) (hu : (L:ℝ)^2≤(n:ℝ)*p) :
    ∑ j∈Iic n,raisedCounts n L p j=1 := by
  simpa using raisedCounts_exact_test hL hp h1 hu (r:=0) (by omega) (Nat.zero_le n)

theorem raisedCounts_endpoint {n L : ℕ} {p : ℝ} (hL : 16≤L) (hp : 0≤p)
    (h1 : p≤1/2) (hu : (L:ℝ)^2≤(n:ℝ)*p) (hu' : (n:ℝ)*p≤((L:ℝ)+1)^2) :
    Real.exp (-128)/128*p^2/(n:ℝ)^2 ≤ raisedCounts n L p n := by
  have lp : (16:ℝ)≤L := by exact_mod_cast hL
  have ht : (n:ℝ)*p≤(n:ℝ)/2 := by
    nlinarith [mul_le_mul_of_nonneg_left h1 (show 0≤(n:ℝ) by positivity)]
  have n2 : 2≤n := by exact_mod_cast (show (2:ℝ)≤n by nlinarith)
  have np : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have zero (i : Fin 5) : momentDebit n L p i n=0 := by
    unfold momentDebit
    split
    · rename_i h
      obtain ⟨k,hk,eq⟩ := mem_image.mp h
      unfold centralCounts at hk
      have b := (abs_le.mp (mem_filter.mp hk).2).2
      have i4 : (i.val:ℝ)≤4 := by exact_mod_cast (show i.val≤4 by omega)
      have E : (k:ℝ)+(L:ℝ)*(i.val:ℝ)=n := by exact_mod_cast eq
      exfalso
      nlinarith [mul_le_mul_of_nonneg_left i4 (show 0≤(L:ℝ) by positivity),
        mul_nonneg (show 0≤(L:ℝ) by positivity) (show 0≤(L:ℝ)-16 by linarith)]
    · rfl
  have mw := centralCounts_mass n2 (show 2≤L by omega) hp (by linarith) hu'
  have up : (n:ℝ)*p ≤ 4*(L:ℝ)^2 := by
    have e : (L:ℝ)+1≤2*(L:ℝ) := by linarith
    nlinarith [pow_le_pow_left₀ (show 0≤(L:ℝ)+1 by positivity) e 2]
  have p4 : ((n:ℝ)*p)^2 ≤ 16*(L:ℝ)^4 := by
    nlinarith [pow_le_pow_left₀ (show 0≤(n:ℝ)*p by positivity) up 2]
  unfold raisedCounts
  simp only [ite_true,zero,mul_zero,sum_const_zero,sub_zero]
  calc
    _ ≤ endpointPayment n L*(3/4) := by
      unfold endpointPayment
      field_simp
      have e := mul_le_mul_of_nonneg_left p4 (Real.exp_pos (-128)).le
      nlinarith [mul_nonneg (Real.exp_pos (-128)).le (show 0≤(L:ℝ)^4 by positivity)]
    _ ≤ endpointPayment n L*(∑ k∈centralCounts n L p,countAtom n p k) :=
      mul_le_mul_of_nonneg_left mw (payment_nonnegative ..)
    _ ≤ _ := le_add_of_nonneg_left (countAtom_nonneg hp (by linarith))

theorem choose_actual_central_width {n : ℕ} {p : ℝ} (h : (16:ℝ)^2≤(n:ℝ)*p) :
    ∃ L : ℕ,16≤L ∧ (L:ℝ)^2≤(n:ℝ)*p ∧ (n:ℝ)*p≤((L:ℝ)+1)^2 := by
  let x := Real.sqrt ((n:ℝ)*p)
  let L := ⌊x⌋₊
  have u0 : 0≤(n:ℝ)*p := by linarith
  have root : x^2=(n:ℝ)*p := Real.sq_sqrt u0
  have x0 : 0≤x := Real.sqrt_nonneg _
  have x16 : 16≤x := by
    by_contra! H
    have d := pow_lt_pow_left₀ H x0 (show (2:ℕ)≠0 by decide)
    linarith
  have lo : (L:ℝ)≤x := Nat.floor_le x0
  have hi : x<(L:ℝ)+1 := Nat.lt_floor_add_one x
  refine ⟨L,(Nat.le_floor_iff x0).2 (by exact_mod_cast x16),?_,?_⟩
  · rw [←root];exact pow_le_pow_left₀ (by positivity) lo 2
  · rw [←root];exact pow_le_pow_left₀ x0 hi.le 2

end
end C186AU
