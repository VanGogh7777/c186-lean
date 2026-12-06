module
public import C186Sum.Bound
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

/-! Only the logarithmic rank/factorial normalization needed for the
original three environmental bands. No Stirling cache or asymptotic
factorial formula is needed: an elementary lower log factorial suffices. -/
namespace C186Converse
open Filter
open scoped Topology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3800000

private theorem log_factorial_lower (n : ℕ) :
    (n:ℝ)*Real.log (n:ℝ)-(n:ℝ)≤Real.log (n.factorial:ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    by_cases hn : n=0
    · subst n
      simp
    have pos : (0:ℝ)<n := by exact_mod_cast Nat.pos_of_ne_zero hn
    have p : 0<(n:ℝ)+1 := by positivity
    have h := Real.log_le_sub_one_of_pos (div_pos p pos)
    rw [Real.log_div p.ne' pos.ne'] at h
    have e : (n:ℝ)*(Real.log ((n:ℝ)+1)-Real.log (n:ℝ))≤1 := by
      have v := mul_le_mul_of_nonneg_left h pos.le
      have eq : (n:ℝ)*(((n:ℝ)+1)/(n:ℝ)-1)=1 := by field_simp; ring
      rwa [eq] at v
    have q : (0:ℝ)<(n.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos n
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,Real.log_mul p.ne' q.ne']
    nlinarith only [e,ih]

private theorem log_rank {r : ℕ→ℕ} {ell : ℕ→ℝ} {d : ℝ}
    (e : Tendsto ell atTop atTop) (dp : 0<d)
    (h : Tendsto (fun k=>(r k:ℝ)*Real.log (ell k)/ell k) atTop (𝓝 d)) :
    Tendsto (fun k=>Real.log (r k:ℝ)/Real.log (ell k)) atTop (𝓝 1) := by
  let q := fun k=>(r k:ℝ)*Real.log (ell k)/ell k
  let L := fun k=>Real.log (ell k)
  have Linf : Tendsto L atTop atTop := Real.tendsto_log_atTop.comp e
  have a : Tendsto (fun k=>Real.log (q k)/L k) atTop (𝓝 0) := (h.log dp.ne').div_atTop Linf
  have b : Tendsto (fun k=>Real.log (L k)/L k) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp Linf
  have E := (a.sub b).add tendsto_const_nhds (b:=(1:ℝ))
  rw [sub_zero,zero_add] at E
  refine E.congr' ?_
  filter_upwards [Linf.eventually_gt_atTop 0,e.eventually_gt_atTop 0,h.eventually (lt_mem_nhds dp)] with k l ep qp
  have rp : (0:ℝ)<r k := by
    have z : 0<(r k:ℝ)*L k := (div_pos_iff_of_pos_right ep).mp qp
    exact pos_of_mul_pos_left z l.le
  change Real.log (q k)/L k-Real.log (L k)/L k+1=_
  unfold q
  rw [Real.log_div (mul_pos rp l).ne' ep.ne',Real.log_mul rp.ne' l.ne']
  change (Real.log (r k:ℝ)+Real.log (L k)-L k)/L k-Real.log (L k)/L k+1=_
  change _ = Real.log (r k:ℝ)/L k
  field_simp
  ring

theorem clock_log_ratio {ell t : ℕ→ℝ} {β : ℝ}
    (βp : 0<β) (L : Tendsto ell atTop atTop)
    (clock : ∀ᶠ k in atTop,t k=ell k/β) :
    Tendsto (fun k=>Real.log (t k)/Real.log (ell k)) atTop (𝓝 1) := by
  have top := Real.tendsto_log_atTop.comp L
  have z := (tendsto_const_nhds (x:=Real.log β)).div_atTop top
  have E := (tendsto_const_nhds (x:=(1:ℝ))).sub z
  rw [sub_zero] at E
  refine E.congr' ?_
  filter_upwards [clock,L.eventually_gt_atTop 0,top.eventually_gt_atTop 0] with k time ellp h
  rw [time,Real.log_div ellp.ne' βp.ne']
  change 1-Real.log β/Real.log (ell k)=_
  field_simp [show Real.log (ell k) ≠ 0 from h.ne']

/-- Actual factorial-moment clamp logarithmic rate for a fixed polynomial
envelope. The exponent may be nonpositive; the application separately
keeps the exact probability cap one in the highest environmental band. -/
theorem normalized_factorial_cut {N r : ℕ→ℕ} {t : ℕ→ℝ} {β d A K η : ℝ}
    (βp : 0<β) (dp : 0<d) (Kp : 0<K) (ηp : 0<η)
    (Ninf : Tendsto N atTop atTop)
    (clock : ∀ᶠ k in atTop,t k=Real.log (N k:ℝ)/β)
    (rank : Tendsto (fun k=>(r k:ℝ)*Real.log (Real.log (N k:ℝ))/Real.log (N k:ℝ)) atTop (𝓝 d)) :
    ∀ᶠ k in atTop,(K*(t k)^A)^(r k)/(r k).factorial≤
      (N k:ℝ)^(-d*(1-A)+η) := by
  let ell := fun k=>Real.log (N k:ℝ)
  let L := fun k=>Real.log (ell k)
  have top : Tendsto ell atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp Ninf)
  have topL : Tendsto L atTop atTop := Real.tendsto_log_atTop.comp top
  have topT : Tendsto t atTop atTop := (top.atTop_div_const βp).congr' (clock.mono fun _ h=>h.symm)
  have lp := clock_log_ratio βp top clock
  have ranklog := log_rank top dp rank
  have kL := (tendsto_const_nhds (x:=Real.log K)).div_atTop topL
  have oneL := (tendsto_const_nhds (x:=(1:ℝ))).div_atTop topL
  have p0 := (((kL.add (lp.const_mul A)).sub ranklog).add oneL)
  simp only [zero_add,mul_one,add_zero] at p0
  have lim := rank.mul p0
  have event := lim.eventually (gt_mem_nhds (show d*(A-1)< -d*(1-A)+η by nlinarith only [ηp]))
  filter_upwards [event,top.eventually_gt_atTop 0,topL.eventually_gt_atTop 0,topT.eventually_gt_atTop 0,
    rank.eventually (lt_mem_nhds dp),Ninf.eventually_ge_atTop 1] with k rate ep lp tp rk Nk
  have rp : (0:ℝ)<r k := pos_of_mul_pos_left ((div_pos_iff_of_pos_right ep).mp rk) lp.le
  have rne : r k≠0 := by exact_mod_cast rp.ne'
  have np : (0:ℝ)<N k := by exact_mod_cast (show 0<N k by omega)
  have rf : (0:ℝ)<(r k).factorial := by exact_mod_cast Nat.factorial_pos (r k)
  have vp : 0<K*(t k)^A := mul_pos Kp (Real.rpow_pos_of_pos tp _)
  apply (Real.log_le_log_iff (by positivity) (Real.rpow_pos_of_pos np _)).1
  rw [Real.log_div (pow_pos vp _).ne' rf.ne',Real.log_pow,
    Real.log_mul Kp.ne' (Real.rpow_pos_of_pos tp A).ne',Real.log_rpow tp,Real.log_rpow np]
  have fact := log_factorial_lower (r k)
  have rr : (r k:ℝ)*(Real.log K+A*Real.log (t k)-Real.log (r k:ℝ)+1)/ell k <
      -d*(1-A)+η := by
    have ident :
        (r k:ℝ)*(Real.log K+A*Real.log (t k)-Real.log (r k:ℝ)+1)/ell k=
        ((r k:ℝ)*L k/ell k)*
          (Real.log K/L k+A*(Real.log (t k)/L k)-Real.log (r k:ℝ)/L k+1/L k) := by
      field_simp
    rwa [ident]
  have rr' := (div_lt_iff₀ ep).1 rr
  change (r k:ℝ)*(Real.log K+A*Real.log (t k))-Real.log ((r k).factorial:ℝ)≤
      (-d*(1-A)+η)*ell k
  nlinarith only [rr',fact]

end
end C186Converse

