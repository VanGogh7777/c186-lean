module
public import C186AJ.Noise
public import C186G.Envelope

@[expose] public section

noncomputable section
namespace C186AJ
open Finset C186B C186F C186G U8V

def slice (a b p : ℝ) (s m : ℕ) (xs : List Bool) :=
  Real.exp ((((xs.drop s).take m).map (gain a b)).sum*p)

theorem window_moment {γ a b p : ℝ} (h0 : 0≤γ) (h1 : γ≤1) (ha : 0<a) (hb : a<b)
    (hp : 0<p) (y : ℕ→Bool) (N s m : ℕ) (hm : s+m≤N) :
    draw γ y N (slice a b p s m) ≤ (worst γ a b p)^m := by
  have hW : 0≤worst γ a b p := by
    unfold worst mgf; exact sum_nonneg fun i _=>mul_nonneg ((site_law h0 h1 false).1 i) (Real.exp_pos _).le
  induction N generalizing y s m with
  | zero =>
    obtain rfl : m=0 := by omega
    simp [draw,slice]
  | succ n ih =>
    cases s with
    | succ s =>
      change (∑x : Bool,weight γ (y 0) x * draw γ (tail y) n (slice a b p s m))≤_
      rw [←sum_mul,(site_law h0 h1 _).2,one_mul]
      exact ih _ _ _ (by omega)
    | zero =>
      cases m with
      | zero =>
        unfold slice; simp only [List.take_zero,List.map_nil,List.sum_nil,zero_mul,Real.exp_zero,draw_const h0 h1,pow_zero,le_refl]
      | succ m =>
        have peel (x : Bool) (xs : List Bool) : slice a b p 0 (m+1) (x::xs)=
            Real.exp (gain a b x*p)*slice a b p 0 m xs := by
          simp [slice,add_mul,Real.exp_add]
        simp only [draw,peel,draw_smul,←mul_assoc,←sum_mul]
        change mgf (weight γ (y 0)) (gain a b) p * draw γ (tail y) n (slice a b p 0 m) ≤ _
        rw [pow_succ']
        apply (mul_le_mul_of_nonneg_left (ih (tail y) 0 m (by omega)) (show 0≤mgf (weight γ (y 0)) (gain a b) p by unfold mgf; exact sum_nonneg fun i _ => mul_nonneg ((site_law h0 h1 _).1 i) (Real.exp_pos _).le)).trans
        exact mul_le_mul_of_nonneg_right (mgf_worst h0 ha hb hp _) (pow_nonneg hW _)

def siteList (a b : ℝ) (xs : List Bool) := xs.map (gain a b)

theorem frozen_entry {γ a b p : ℝ} (h0 : 0≤γ) (h1 : γ≤1) (ha : 0<a) (hb : a<b)
    (hp : 0<p) (y : ℕ→Bool) {N : ℕ} (i j : Fin N) (hji : j.val≤ i.val) :
    draw γ y N (fun xs=>|ent (hop (siteList a b xs)) i j|^p) ≤ worst γ a b p^(i.val-j.val+1) := by
  apply le_trans _ (window_moment h0 h1 ha hb hp y N j.val (i.val-j.val+1) (by omega))
  apply draw_mono h0 h1; intro xs hx
  rw [powered_entry _ _ _ (by simp [siteList,hx]) hji]
  simp only [siteList,List.map_drop,List.map_take,slice,mul_comm,le_refl]

theorem discount {γ a b p : ℝ} (h0 : 0≤γ) (h1 : γ≤1) (ha : 0<a)
    (drift : a<(1-γ)*(a+b)/2) (hp : 0<p) (hk : p<kappa γ a b) :
    ∃ d : ℝ, 0<d ∧ worst γ a b p = Real.exp (-d) := by
  have hl := (root_spec h0 h1 ha drift).2.2 p hp hk
  have pos : 0<worst γ a b p := by
    rw [worst_formula]
    have h := mul_pos (show 0<1+γ by linarith) (Real.exp_pos (a*p))
    have g := mul_nonneg (sub_nonneg.mpr h1) (Real.exp_pos (-b*p)).le
    linarith
  exact ⟨-Real.log _,neg_pos.mpr (Real.log_neg pos hl),by rw [neg_neg,Real.exp_log pos]⟩

theorem frozen_compensated {γ a b p d : ℝ} (h0 : 0≤γ) (h1 : γ≤1) (ha : 0<a) (hb : a<b)
    (hp : 0<p) (hd : worst γ a b p=Real.exp (-d)) (y : ℕ→Bool) {N : ℕ} (i j : Fin N) :
    let u := d/(2*p)
    draw γ y N (fun xs=>Real.exp ((u*p)*L i j)*|ent (hop (siteList a b xs)) i j|^p)
      ≤ env (d/2) i j := by
  let u := d/(2*p)
  change draw γ y N (fun xs=>Real.exp ((u*p)*L i j)*_) ≤ _
  rw [draw_smul]
  by_cases hh : j.val≤ i.val
  · have H := frozen_entry h0 h1 ha hb hp y i j hh
    rw [hd,←Real.exp_nat_mul] at H
    apply (mul_le_mul_of_nonneg_left H (Real.exp_pos _).le).trans_eq
    rw [←Real.exp_add,env,ite_eq_left hh]
    apply congrArg Real.exp
    have e : u*p=d/2 := by dsimp [u]; field_simp
    rw [e]; unfold L; ring
  · simp only [ent,ite_eq_right hh,abs_zero,Real.zero_rpow hp.ne',draw_const h0 h1,mul_zero,env,le_refl]
end C186AJ
