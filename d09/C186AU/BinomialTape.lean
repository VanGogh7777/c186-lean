module
public import C186AT.Grain
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Data.Nat.Choose.Cast

@[expose] public section


/-! A finite binomial tape, including a uniform comparison for translated central
counts. The flag bias can shrink with the tape length. -/
namespace C186AU
open Finset ProbabilityTheory MeasureTheory
open scoped Classical ENNReal unitInterval ProbabilityTheory
noncomputable section
set_option linter.unusedSimpArgs false

def countAtom (n : ℕ) (p : ℝ) (k : ℕ) : ℝ :=
  (n.choose k:ℝ)*p^k*(1-p)^(n-k)

theorem countAtom_nonneg {n k : ℕ} {p : ℝ} (hp : 0≤p) (h1 : p≤1) :
    0 ≤ countAtom n p k := by unfold countAtom; positivity

theorem binomial_factorial_carrier (n r : ℕ) (p : ℝ) (hr : r≤n) :
    ∑ k ∈ Iic n,countAtom n p k*(k.choose r:ℝ)=(n.choose r:ℝ)*p^r := by
  have cut : (∑ k ∈ Iic n,countAtom n p k*(k.choose r:ℝ)) =
      ∑ k ∈ Icc r n,countAtom n p k*(k.choose r:ℝ) := by
    symm
    apply Finset.sum_subset
    · intro k hk;exact Finset.mem_Iic.mpr (Finset.mem_Icc.mp hk).2
    · intro k hk hn
      have hh : k<r := by simp only [Finset.mem_Iic,Finset.mem_Icc,not_and,not_le] at hk hn;omega
      simp [Nat.choose_eq_zero_of_lt hh]
  have image : (Iic (n-r)).image (r+·)=Icc r n := by
    ext k
    simp only [Finset.mem_image,Finset.mem_Iic,Finset.mem_Icc]
    constructor
    · rintro ⟨l,hl,rfl⟩;omega
    · intro h;exact ⟨k-r,by omega,by omega⟩
  rw [cut,←image,sum_image (by intro a _ b _ h; dsimp at h;omega)]
  have eq (k : ℕ) (hk : k∈Iic (n-r)) :
      countAtom n p (r+k)*((r+k).choose r:ℝ) =
        ((n.choose r:ℝ)*p^r)*((n-r).choose k*p^k*(1-p)^((n-r)-k)) := by
    have a : (n.choose (r+k):ℝ)*((r+k).choose r:ℝ) =
        (n.choose r:ℝ)*((n-r).choose k:ℝ) := by
      exact_mod_cast (show n.choose (r+k)*(r+k).choose r=n.choose r*(n-r).choose k from by
        rw [Nat.choose_mul (show r≤r+k by omega),Nat.add_sub_cancel_left])
    unfold countAtom
    rw [pow_add,show n-(r+k)=n-r-k by omega]
    linear_combination p^r*p^k*(1-p)^(n-r-k)*a
  rw [sum_congr rfl eq,←mul_sum,←Nat.range_succ_eq_Iic]
  have z := add_pow p (1-p) (n-r)
  rw [show p+(1-p)=1 by ring,one_pow] at z
  suffices H : (∑ m∈range (n-r+1),((n-r).choose m:ℝ)*p^m*(1-p)^(n-r-m))=1 by rw [H,mul_one]
  calc
    _ = (∑ m∈range (n-r+1),p^m*(1-p)^(n-r-m)*((n-r).choose m:ℝ)) :=
      sum_congr rfl (fun m _=>by ring)
    _ = 1 := z.symm

theorem countAtom_total (n : ℕ) (p : ℝ) : ∑ k ∈ Iic n,countAtom n p k=1 := by
  simpa using binomial_factorial_carrier n 0 p (Nat.zero_le n)

theorem countAtom_center_square {n : ℕ} (hn : 2≤n) (p : ℝ) :
    ∑ k ∈ Iic n,countAtom n p k*((k:ℝ)-n*p)^2=(n:ℝ)*p*(1-p) := by
  have one : ∑ k ∈ Iic n,countAtom n p k*(k:ℝ)=(n:ℝ)*p := by
    simpa using binomial_factorial_carrier n 1 p (by omega)
  have two := binomial_factorial_carrier n 2 p hn
  have rel (k : ℕ) : (k:ℝ)^2=(k:ℝ)+2*(k.choose 2:ℝ) := by
    rw [Nat.cast_choose_two]
    ring
  calc
    _ = (∑ k ∈ Iic n,countAtom n p k*(k:ℝ))+
        2*(∑ k ∈ Iic n,countAtom n p k*(k.choose 2:ℝ))-
        (2*(n:ℝ)*p)*(∑ k ∈ Iic n,countAtom n p k*(k:ℝ))+
        ((n:ℝ)*p)^2*(∑ k ∈ Iic n,countAtom n p k) := by
      simp only [mul_sum,←sum_add_distrib,←sum_sub_distrib]
      apply sum_congr rfl
      intro k _
      calc
        _ = countAtom n p k*((k:ℝ)^2-2*((n:ℝ)*p)*(k:ℝ)+((n:ℝ)*p)^2) := by ring
        _ = _ := by rw [rel];ring
    _ = _ := by rw [one,two,countAtom_total,Nat.cast_choose_two];ring

def centralCounts (n L : ℕ) (p : ℝ) : Finset ℕ :=
  (Iic n).filter fun k=>|(k:ℝ)-(n:ℝ)*p|≤3*(L:ℝ)

theorem centralCounts_mass {n L : ℕ} {p : ℝ} (hn : 2≤n) (hL : 2≤L)
    (hp : 0≤p) (h1 : p≤1) (hU : (n:ℝ)*p ≤ ((L:ℝ)+1)^2) :
    (3:ℝ)/4 ≤ ∑ k ∈ centralCounts n L p,countAtom n p k := by
  let B := (Iic n).filter fun (k : ℕ)=>¬ |(k:ℝ)-(n:ℝ)*p|≤3*(L:ℝ)
  have pt (k : ℕ) (hk : k∈B) :
      countAtom n p k*(9*(L:ℝ)^2) ≤ countAtom n p k*((k:ℝ)-(n:ℝ)*p)^2 := by
    have g := lt_of_not_ge ((Finset.mem_filter.mp hk).2)
    apply mul_le_mul_of_nonneg_left _ (countAtom_nonneg hp h1)
    have g' := pow_le_pow_left₀ (show 0≤3*(L:ℝ) by positivity) g.le 2
    rw [sq_abs] at g'
    nlinarith
  have hB := sum_le_sum (s:=B) pt
  rw [←sum_mul] at hB
  have sub : B⊆Iic n := Finset.filter_subset _ _
  have up : ∑ k∈B,countAtom n p k*((k:ℝ)-(n:ℝ)*p)^2 ≤ (n:ℝ)*p*(1-p) := by
    rw [←countAtom_center_square hn p]
    exact sum_le_sum_of_subset_of_nonneg sub fun _ _ _=>mul_nonneg (countAtom_nonneg hp h1) (sq_nonneg _)
  have lim : (n:ℝ)*p*(1-p) ≤ ((L:ℝ)+1)^2 := by
    exact (mul_le_of_le_one_right (by positivity) (by linarith)).trans hU
  have mass : (∑ k∈B,countAtom n p k)+(∑ k∈centralCounts n L p,countAtom n p k)=1 := by
    rw [add_comm,centralCounts,show B=(Iic n).filter (fun (k : ℕ)=>¬ |(k:ℝ)-(n:ℝ)*p|≤3*(L:ℝ)) from rfl,
      sum_filter_add_sum_filter_not,countAtom_total]
  have L2 : (2:ℝ)≤L := by exact_mod_cast hL
  have Lp : 0<(L:ℝ) := by linarith
  have var : ((L:ℝ)+1)^2 ≤ (1/4:ℝ)*(9*(L:ℝ)^2) := by
    have E : (L:ℝ)+1≤3*(L:ℝ)/2 := by linarith
    nlinarith [pow_le_pow_left₀ (show 0≤(L:ℝ)+1 by positivity) E 2]
  have cle : ∑ k∈B,countAtom n p k ≤ 1/4 :=
    le_of_mul_le_mul_right (hB.trans (up.trans (lim.trans var))) (by positivity)
  linarith

theorem countAtom_step {n k : ℕ} {p : ℝ} (hk : k<n) :
    countAtom n p k*((n:ℝ)-k)*p =
      countAtom n p (k+1)*((k:ℝ)+1)*(1-p) := by
  have C : (n.choose k:ℝ)*((n:ℝ)-k)=(n.choose (k+1):ℝ)*((k:ℝ)+1) := by
    rw [←Nat.cast_sub hk.le]
    exact_mod_cast (Nat.choose_succ_right_eq n k).symm
  have E : n-k=(n-(k+1))+1 := by omega
  unfold countAtom
  rw [E,pow_succ (1-p),pow_succ p k]
  linear_combination p^k*(1-p)^(n-(k+1))*(1-p)*p*C

theorem countAtom_local_comparison {n L k : ℕ} {p : ℝ} (hL : 16≤L)
    (hp : 0≤p) (h1 : p≤1/2) (hu : (L:ℝ)^2≤(n:ℝ)*p)
    (hk : (k:ℝ) ≤ (n:ℝ)*p+7*(L:ℝ)) :
    Real.exp (-32/(L:ℝ))*countAtom n p k ≤ countAtom n p (k+1) := by
  have lb : (16:ℝ)≤L := by exact_mod_cast hL
  have Lp : 0<(L:ℝ) := by linarith
  have uHalf : (n:ℝ)*p≤n/2 := by nlinarith
  have G : (7:ℝ)*(L:ℝ) ≤ (n:ℝ)/4 := by
    nlinarith [mul_nonneg Lp.le (sub_nonneg.mpr lb)]
  have nk : (n:ℝ)/4 ≤ (n:ℝ)-(k:ℝ) := by linarith
  have npos : (0:ℝ)<n := by nlinarith
  have kn : k<n := by exact_mod_cast (show (k:ℝ)<n by linarith)
  let b : ℝ := ((n:ℝ)-k)*p
  let c : ℝ := ((k:ℝ)+1)*(1-p)
  have b0 : (L:ℝ)^2/4 ≤ b := by
    apply (show _≤(n:ℝ)*p/4 by linarith).trans
    unfold b
    nlinarith [mul_le_mul_of_nonneg_right nk hp]
  have B : 0<b := lt_of_lt_of_le (by positivity) b0
  have d : c-b≤8*(L:ℝ) := by
    dsimp [c,b]
    nlinarith
  have E : c ≤ (1+32/(L:ℝ))*b := by
    have h : c*(L:ℝ) ≤ ((L:ℝ)+32)*b := by
      nlinarith [mul_le_mul_of_nonneg_right d Lp.le]
    calc
      c ≤ (((L:ℝ)+32)*b)/(L:ℝ) := (le_div_iff₀ Lp).2 h
      _ = _ := by field_simp
  have ee : 1+32/(L:ℝ) ≤ Real.exp (32/(L:ℝ)) := by
    simpa [add_comm] using Real.add_one_le_exp (32/(L:ℝ))
  suffices H : countAtom n p k ≤ Real.exp (32/(L:ℝ))*countAtom n p (k+1) by
    calc
      _ ≤ Real.exp (-32/(L:ℝ))*(Real.exp (32/(L:ℝ))*countAtom n p (k+1)) :=
        mul_le_mul_of_nonneg_left H (Real.exp_pos _).le
      _ = _ := by rw [←mul_assoc,←Real.exp_add,show -32/(L:ℝ)+32/(L:ℝ)=0 by ring,Real.exp_zero,one_mul]
  apply le_of_mul_le_mul_right _ B
  change countAtom n p k*b ≤ (Real.exp (32/(L:ℝ))*countAtom n p (k+1))*b
  have H := countAtom_step (p:=p) kn
  have HH : countAtom n p k*b=countAtom n p (k+1)*c := by simpa only [b,c,mul_assoc] using H
  rw [HH]
  have hcomp : c≤Real.exp (32/(L:ℝ))*b :=
    (show c≤(1+32/(L:ℝ))*b by linarith).trans (mul_le_mul_of_nonneg_right ee B.le)
  rw [mul_comm (Real.exp _),mul_assoc]
  exact mul_le_mul_of_nonneg_left hcomp (countAtom_nonneg hp (by linarith))

theorem translated_central_density {n L k d : ℕ} {p : ℝ} (hL : 16≤L)
    (hp : 0≤p) (h1 : p≤1/2) (hu : (L:ℝ)^2≤(n:ℝ)*p)
    (hk : k∈centralCounts n L p) (hd : d≤4*L) :
    k+d≤n ∧ Real.exp (-128)*countAtom n p k ≤ countAtom n p (k+d) := by
  rw [centralCounts,Finset.mem_filter] at hk
  have U := (abs_le.mp hk.2).2
  have maxK : (k:ℝ)+(d:ℝ) ≤ (n:ℝ)*p+7*(L:ℝ) := by
    have dL : (d:ℝ)≤4*(L:ℝ) := by exact_mod_cast hd
    linarith
  have lb : (16:ℝ)≤L := by exact_mod_cast hL
  have LP : 0<(L:ℝ) := by linarith
  have hN : (k:ℝ)+(d:ℝ)≤n := by
    nlinarith [mul_nonneg LP.le (sub_nonneg.mpr lb),
      mul_le_mul_of_nonneg_left h1 (show 0≤(n:ℝ) by positivity)]
  refine ⟨by exact_mod_cast hN,?_⟩
  have iter : ∀ e : ℕ,e≤d →
      Real.exp (-(32/(L:ℝ))*(e:ℝ))*countAtom n p k ≤ countAtom n p (k+e) := by
    intro e
    induction e with
    | zero => simp
    | succ e ih =>
      intro he
      have E : (e:ℝ)≤d := by exact_mod_cast (show e≤d by omega)
      have step := countAtom_local_comparison hL hp h1 hu (k:=k+e) (by push_cast;linarith)
      calc
        _ = Real.exp (-32/(L:ℝ))*(Real.exp (-(32/(L:ℝ))*(e:ℝ))*countAtom n p k) := by
          rw [←mul_assoc,←Real.exp_add];congr 2;push_cast;ring
        _ ≤ _ := (mul_le_mul_of_nonneg_left (ih (by omega)) (Real.exp_pos _).le).trans step
  apply (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_)
    (countAtom_nonneg hp (by linarith))).trans (iter d le_rfl)
  have dL : (d:ℝ)≤4*(L:ℝ) := by exact_mod_cast hd
  rw [neg_mul,div_mul_eq_mul_div]
  have h : 32*(d:ℝ)/(L:ℝ) ≤ 128 := (div_le_iff₀ LP).mpr (by linarith)
  linarith

end
end C186AU
