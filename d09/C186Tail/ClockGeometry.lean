module
public import C186Tail.GroupCensus
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

/-! Arithmetic at the exact native dyadic linewidth and complete
padded observation. The same sublinear physical cut can serve both
thresholds; no assumption about the number of labels is hidden. -/
noncomputable section
namespace C186Tail
open Classical Finset Filter Asymptotics C186Pivot
open scoped Topology ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3400000

def rateClock (β : ℝ) (N : ℕ) : ℝ := Real.log (N:ℝ)/β

def cutLength (η : ℝ) (N : ℕ) : ℕ := ⌈(N:ℝ)^(1-η)⌉₊

def testMesh (k : ℕ) (t : ℝ) : ℕ := ⌊(labelWidth k:ℝ)/(16*Real.log t)⌋₊

def cutGroup (D k : ℕ) : ℕ := D/labelWidth k+3

theorem rate_clock_infty {β : ℝ} (β0 : 0<β) :
    Tendsto (rateClock β) atTop atTop :=
  (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const β0

theorem log_pow_beats_const {e : ℝ} (ep : 0<e) (p : ℕ) {C : ℝ} (Cp : 0<C) :
    ∀ᶠ x : ℝ in atTop,C*(Real.log x)^p≤x^e := by
  have H := (isLittleO_log_rpow_rpow_atTop (p:ℝ) ep).def (show 0<1/C by positivity)
  filter_upwards [H,Real.tendsto_log_atTop.eventually_ge_atTop 0,eventually_ge_atTop (0:ℝ)]
    with x hp l0 x0
  rw [Real.rpow_natCast,Real.norm_of_nonneg (pow_nonneg l0 _),
    Real.norm_of_nonneg (Real.rpow_nonneg x0 _)] at hp
  calc
    _ ≤ C*(1/C*x^e) := mul_le_mul_of_nonneg_left hp Cp.le
    _ = _ := by field_simp

theorem clock_pow_subpower {β e : ℝ} (β0 : 0<β) (ep : 0<e) (p : ℕ) {C : ℝ} (Cp : 0<C) :
    ∀ᶠ N : ℕ in atTop,C*(rateClock β N)^p≤(N:ℝ)^e := by
  have H := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (log_pow_beats_const ep p (show 0<C/β^p by positivity))
  filter_upwards [H] with N h
  unfold rateClock
  rw [div_pow]
  exact (show C*(Real.log (N:ℝ)^p/β^p)=C/β^p*Real.log (N:ℝ)^p by ring).trans_le h

theorem label_count_product {N : ℕ} (N0 : 0<N) (k : ℕ) :
    N≤labelCount N k*labelWidth k ∧ labelCount N k*labelWidth k≤N+labelWidth k := by
  let L := labelWidth k
  have L0 : 0<L := pow_pos (by decide : 0<(2:ℕ)) _
  have r := Nat.mod_lt (N-1) L0
  have recd := Nat.div_add_mod (N-1) L
  rw [Nat.mul_comm L ((N-1)/L)] at recd
  have d := Nat.div_mul_le_self (N-1) L
  have h : labelCount N k=(N-1)/L+1 := by
    unfold labelCount
    rw [ite_eq_right N0.ne']
  rw [h,Nat.add_mul,Nat.one_mul]
  change N≤((N-1)/L)*L+L ∧ ((N-1)/L)*L+L≤N+L
  omega

theorem cut_group_product {D : ℕ} (k : ℕ) (s : labelWidth k≤D) :
    D≤(cutGroup D k-2)*labelWidth k ∧ cutGroup D k*labelWidth k≤4*D := by
  let L := labelWidth k
  have L0 : 0<L := pow_pos (by decide : 0<(2:ℕ)) _
  have r := Nat.mod_lt D L0
  have recd := Nat.div_add_mod D L
  rw [Nat.mul_comm L (D/L)] at recd
  have d := Nat.div_mul_le_self D L
  change D≤(D/L+3-2)*L ∧ (D/L+3)*L≤4*D
  rw [show D/L+3-2=D/L+1 from Nat.add_sub_assoc (by decide : 2≤3) (D/L),
    Nat.add_mul,Nat.one_mul,Nat.add_mul]
  omega

theorem cut_group_count {N D : ℕ} (D0 : 0<D) (Nd : 8*D≤N) (k : ℕ)
    (s : labelWidth k≤D) :
    let n := labelCount N k; let g := cutGroup D k; let m := n/g
    ((N:ℝ)/(8*(D:ℝ))≤m) ∧ ((m:ℝ)≤2*(N:ℝ)/(D:ℝ)) ∧
      (D:ℝ)/(labelWidth k:ℝ)≤g ∧ ((n%g:ℕ):ℝ)≤(4*(D:ℝ)/(N:ℝ))*(n:ℝ) := by
  let L := labelWidth k
  let n := labelCount N k
  let g := cutGroup D k
  let m := n/g
  have g0 : 0<g := by
    change 0<D/labelWidth k+3
    apply Nat.zero_lt_succ
  have L0 : 0<L := pow_pos (by decide : 0<(2:ℕ)) _
  have N0 : 0<N := by omega
  have bD := cut_group_product k s
  have nL := label_count_product N0 k
  have dL : D≤g*L := bD.1.trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
  have dR : g*L≤4*D := bD.2
  have recd := Nat.div_add_mod n g
  rw [Nat.mul_comm g (n/g)] at recd
  change m*g+n%g=n at recd
  have mR := Nat.mod_lt n g0
  have m1 : n≤(m+1)*g := by rw [Nat.add_mul,Nat.one_mul]; omega
  have m2 : m*g≤n := Nat.div_mul_le_self _ _
  have q1 : N≤(m+1)*(4*D) := by
    calc
      _ ≤ n*L := nL.1
      _ ≤ ((m+1)*g)*L := Nat.mul_le_mul_right L m1
      _ = (m+1)*(g*L) := Nat.mul_assoc .. 
      _ ≤ _ := Nat.mul_le_mul_left _ dR
  have q2 : m*D≤N+L := by
    calc
      _ ≤ m*(g*L) := Nat.mul_le_mul_left m dL
      _ = (m*g)*L := (Nat.mul_assoc ..).symm
      _ ≤ n*L := Nat.mul_le_mul_right L m2
      _ ≤ _ := nL.2
  have sLD : L≤D := s
  have q2' : m*D≤2*N := q2.trans (by omega)
  have Dr : (0:ℝ)<D := by exact_mod_cast D0
  have Nr : (0:ℝ)<N := by exact_mod_cast N0
  have Lr : (0:ℝ)<L := by exact_mod_cast L0
  have Lf : (N:ℝ)≤(n:ℝ)*(L:ℝ) := by exact_mod_cast nL.1
  have gf : (g:ℝ)*(L:ℝ)≤4*(D:ℝ) := by exact_mod_cast dR
  have fx : ((n%g:ℕ):ℝ)≤(g:ℝ) := by exact_mod_cast mR.le
  have n0 : (0:ℝ)≤n := by positivity
  have full : (n:ℝ) * L * (g:ℝ)≤(4*(D:ℝ))*(n:ℝ) := by
    nlinarith only [mul_le_mul_of_nonneg_right gf n0]
  have rem : ((n%g:ℕ):ℝ)*(N:ℝ)≤(4*(D:ℝ))*(n:ℝ) := by
    have z := mul_le_mul fx Lf Nr.le (by positivity : (0:ℝ)≤g)
    nlinarith only [z,full]
  change (N:ℝ)/(8*(D:ℝ))≤(m:ℝ) ∧ (m:ℝ)≤2*(N:ℝ)/(D:ℝ) ∧
    (D:ℝ)/(L:ℝ)≤g ∧ ((n%g:ℕ):ℝ)≤(4*(D:ℝ)/(N:ℝ))*(n:ℝ)
  refine ⟨?_,?_,?_,?_⟩
  · apply (div_le_iff₀ (by positivity : 0<8*(D:ℝ))).2
    have u : (N:ℝ)≤((m:ℝ)+1)*(4*(D:ℝ)) := by exact_mod_cast q1
    have NdR : 8*(D:ℝ)≤N := by exact_mod_cast Nd
    nlinarith only [u,NdR]
  · exact (le_div_iff₀ Dr).2 (by exact_mod_cast q2')
  · exact (div_le_iff₀ Lr).2 (by exact_mod_cast dL)
  · rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ Nr).2 rem

theorem width_over_test_mesh {k : ℕ} {t : ℝ} (log1 : 1≤Real.log t)
    (width : 32*Real.log t≤(labelWidth k:ℝ)) :
    let q := testMesh k t
    let a := (labelWidth k:ℝ)/Real.log t-2*(q:ℝ)
    0<q ∧ (labelWidth k:ℝ)/(2*Real.log t)≤a ∧
      (meshColors k q).card≤(40000:ℝ)*(Real.log t)^2 ∧
      meshError k q t≤480000*(Real.log t)^4/(labelWidth k:ℝ) := by
  let ell := Real.log t
  let L := labelWidth k
  let x := (L:ℝ)/(16*ell)
  let q := testMesh k t
  let a := (L:ℝ)/ell-2*(q:ℝ)
  have ep : 0<ell := zero_lt_one.trans_le log1
  have lp : (0:ℝ)<L := by exact_mod_cast pow_pos (by decide : 0<(2:ℕ)) k
  have x2 : 2≤x := (le_div_iff₀ (by positivity)).2 (by nlinarith only [width])
  have qr : (q:ℝ)≤x := Nat.floor_le (by positivity)
  have qq : x<(q:ℝ)+1 := Nat.lt_floor_add_one x
  have ql : x/2≤(q:ℝ) := by linarith only [x2,qq]
  have qp : 0<q := by
    by_contra! z
    rw [Nat.eq_zero_of_le_zero z,Nat.cast_zero] at ql
    linarith only [x2,ql]
  have qpR : (0:ℝ)<q := by exact_mod_cast qp
  have gap : (L:ℝ)/(2*ell)≤a := by
    have e : (L:ℝ)/ell=16*x := by unfold x; field_simp
    unfold a
    rw [show (L:ℝ)/(2*ell)=((L:ℝ)/ell)/2 by field_simp,e]
    linarith only [qr,x2]
  have qq' : ((3*L/q:ℕ):ℝ)≤3*(L:ℝ)/(q:ℝ) :=
    (le_div_iff₀ qpR).2 (by exact_mod_cast Nat.div_mul_le_self (3*L) q)
  have G : 3*(L:ℝ)/(q:ℝ)≤96*ell := by
    apply (div_le_iff₀ qpR).2
    have m := mul_le_mul_of_nonneg_right ql ep.le
    have e : x*ell=(L:ℝ)/16 := by unfold x; field_simp
    nlinarith only [m,e]
  have W : ((meshColors k q).card:ℝ)≤4*(97*ell)^2 := by
    have h : (meshColors k q).card≤(3*L/q+1)^2*4 := by
      rw [meshColors,Finset.card_product,Finset.card_range]
      exact Nat.mul_le_mul_right _ (mesh_types_bound L q)
    calc
      _ ≤ (((3*L/q:ℕ):ℝ)+1)^2*4 := by exact_mod_cast h
      _ ≤ (97*ell)^2*4 := by gcongr; linarith only [qq',G,log1]
      _ = _ := by ring
  have W' : ((meshColors k q).card:ℝ)≤40000*ell^2 := by
    nlinarith only [W,sq_nonneg ell]
  have ell2 : 0<(2*ell:ℝ) := by positivity
  have gp : 0<a := (div_pos lp ell2).trans_le gap
  have ab : (L:ℝ)/(2*ell)>0 := div_pos lp ell2
  have T : ((meshTypes L q).card:ℝ)≤40000*ell^2 := by
    have J : (meshTypes L q).card≤(meshColors k q).card := by
      rw [meshColors,Finset.card_product,Finset.card_range]
      have h := (Nat.le_mul_of_pos_right (meshTypes L q).card (by decide : 0<4))
      exact h
    exact (show ((meshTypes L q).card:ℝ)≤_ by exact_mod_cast J).trans W'
  have E : meshError k q t≤480000*ell^4/(L:ℝ) := by
    change (meshTypes L q).card*(3*(L:ℝ))/a^2≤_
    calc
      _ ≤ 40000*ell^2*(3*(L:ℝ))/((L:ℝ)/(2*ell))^2 := by
        apply div_le_div₀ (by positivity) (by gcongr) (by positivity)
        exact pow_le_pow_left₀ ab.le gap _
      _ = _ := by field_simp; ring
  exact ⟨qp,gap,W',E⟩

end C186Tail
