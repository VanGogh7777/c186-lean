module
public import C186AJ.Frozen
public import C186T.Limit

@[expose] public section

noncomputable section
namespace C186AJ
open Finset C186B C186F C186T
def skip (m : ℕ) (y : ℕ→Bool) : ℕ→Bool := fun i=>y (m+i)
theorem draw_congr {γ : ℝ} (h0 : 0≤γ) (h1 : γ≤1) (y : ℕ→Bool) (n : ℕ) (F G : List Bool→ℝ)
    (h : ∀xs,xs.length=n → F xs=G xs) : draw γ y n F=draw γ y n G :=
  le_antisymm (draw_mono h0 h1 y n _ _ (fun xs hx=>(h xs hx).le))
    (draw_mono h0 h1 y n _ _ (fun xs hx=>(h xs hx).ge))
theorem draw_append (γ : ℝ) (y : ℕ→Bool) (m n : ℕ) (F : List Bool→ℝ) :
    draw γ y (m+n) F=draw γ y m (fun pre=>draw γ (skip m y) n (fun suf=>F (pre++suf))) := by
  induction m generalizing y F with
  | zero =>
    have e : skip 0 y=y := by funext i; simp [skip]
    simp [draw,e]
  | succ m ih =>
    have e : skip m (tail y)=skip (m+1) y := by funext j; unfold skip tail; congr 1; omega
    simp only [Nat.succ_add,draw,ih,e,List.cons_append]
theorem obs_prefix (a b : ℝ) (E : ℝ) (m : ℕ) (pre suf : List Bool) (hm : pre.length=m) :
    obs a b m E (pre++suf)=obs a b m E pre := by
  unfold obs siteList; rw [List.map_append]; apply K_local; simp [hm]
theorem frozen_cut {γ : ℝ} (h0 : 0≤γ) (h1 : γ≤1) (a b : ℝ) (y : ℕ→Bool)
    (m n : ℕ) {E : ℝ} (hE : 0≤E) :
    frozen γ a b y (m+n) E≤frozen γ a b y m E+frozen γ a b (skip m y) n E+1 := by
  have H := draw_mono h0 h1 y (m+n) (obs a b (m+n) E)
    (fun xs=>obs a b m E xs+obs a b n E (xs.drop m)+1) (by
      intro xs _; simpa only [obs,siteList,List.map_drop] using count_cut m n hE (xs.map (gain a b)))
  simp only [draw_add,draw_const h0 h1] at H
  have l : draw γ y (m+n) (obs a b m E)=frozen γ a b y m E := by
    rw [draw_append]; apply draw_congr h0 h1
    intro xs hs
    have e : (fun suf=>obs a b m E (xs++suf))=fun _ : List Bool=>obs a b m E xs :=
      funext fun suf=>obs_prefix a b E m xs suf hs
    rw [e,draw_const h0 h1]
  have r : draw γ y (m+n) (fun xs=>obs a b n E (xs.drop m))=frozen γ a b (skip m y) n E := by
    rw [draw_append,←draw_const h0 h1 y m (frozen γ a b (skip m y) n E)]
    apply draw_congr h0 h1; intro xs hs; simp only [←hs,List.drop_left]; rw [hs]; rfl
  rw [l,r] at H; exact H
end C186AJ
