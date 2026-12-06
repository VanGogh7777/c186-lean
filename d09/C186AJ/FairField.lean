module
public import C186AJ.Erasure
public import C186Q.Product
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

@[expose] public section

noncomputable section
namespace C186AJ
open MeasureTheory C186Q Finset C186F C186B Filter
open scoped ENNReal Topology

def coin : Bool→ℝ := weight 0 false
theorem coin_is (x : Bool) : coin x=1/2 := by cases x <;> norm_num [coin,weight,lowProb]
theorem coin_law : law coin := site_law (by norm_num) (by norm_num) false
def fairIID : Measure Field := Measure.infinitePi (fun _:ℤ=>(pmass coin_law).toMeasure)
instance : IsProbabilityMeasure fairIID := by unfold fairIID; infer_instance

def FairK (μ : Measure Field) (k : ℕ) := ∀ (s : Finset ℤ) (w : Field), s.card≤k →
  μ (Set.pi (s : Set ℤ) (fun i=>{w i}))=(1/2 : ℝ≥0∞)^s.card

theorem iid_fairK (k : ℕ) : FairK fairIID k := by
  intro s w _
  rw [fairIID,Measure.infinitePi_pi _ (fun _ _=>measurableSet_singleton _)]
  have eq (x : Bool) : (pmass coin_law).toMeasure {x}=(1/2:ℝ≥0∞) := by
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    change ENNReal.ofReal (coin x)=_
    rw [coin_is,ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num
  simp [eq]

theorem iid_stationary : Stationary fairIID := by
  intro m
  let e : ℤ ≃ ℤ := {toFun:=fun i=>i-m,invFun:=fun i=>m+i,left_inv:=by intro i; dsimp; omega,
                     right_inv:=by intro i; dsimp; omega}
  let t:=MeasurableEquiv.piCongrLeft (fun _ : ℤ=>Bool) e
  have eq : (t:Field→Field)=move m := by
    funext y i
    have H:=MeasurableEquiv.piCongrLeft_apply_apply e (β:=fun _ : ℤ=>Bool) y (m+i)
    simpa [t,e,move] using H
  rw [←eq]
  exact ⟨t.measurable,Measure.infinitePi_map_piCongrLeft (fun _ : ℤ=>(pmass coin_law).toMeasure) e⟩

def restrictWord (n : ℕ) (y : Field) : Fin n→Bool := fun i=>y (i.val : ℤ)
def sequence (xs : List Bool) : ℕ→Bool := fun i=>xs[i]?.getD false
theorem prefix_mass (n : ℕ) (w : Fin n→Bool) :
    (fairIID.map (restrictWord n)).real {w}=(1/2:ℝ)^n := by
  let e : Fin n ↪ ℤ := ⟨fun i=>(i.val:ℤ),fun i j h=>Fin.ext (by change (i.val:ℤ)=(j.val:ℤ) at h; exact_mod_cast h)⟩
  let S:=univ.map e
  let v : Field:=fun j=>sequence (List.ofFn w) j.toNat
  have hp : Measurable (restrictWord n) := Measurable.of_eval fun i=>measurable_pi_apply _
  have val (i : Fin n) : v (e i)=w i := by
    change sequence (List.ofFn w) (Int.ofNat i.val).toNat=_
    simp [sequence,i.isLt]
  have eq : (restrictWord n) ⁻¹' {w}=Set.pi (S:Set ℤ) (fun j=>{v j}) := by
    ext y; constructor
    · intro hy j hj
      obtain ⟨i,_,rfl⟩:=mem_map.mp hj
      have hi:=congrFun (show restrictWord n y=w from hy) i
      change y (e i)=v (e i); rw [val]; exact hi
    · intro h; apply funext; intro i
      have hi:=h (e i) (mem_map.mpr ⟨i,mem_univ _,rfl⟩)
      change y (e i)=v (e i) at hi; rw [val] at hi; exact hi
  rw [Measure.real,Measure.map_apply hp (measurableSet_singleton _),eq,
    iid_fairK S.card S v le_rfl]
  simp [S]

theorem latent_average (n : ℕ) (F : List Bool→ℝ) :
    (∫ y,F (List.ofFn (restrictWord n y)) ∂fairIID)=iid coin n F := by
  have hp : Measurable (restrictWord n) := Measurable.of_eval fun i=>measurable_pi_apply _
  let g:=fun w : Fin n→Bool=>F (List.ofFn w)
  have hi : Integrable g (fairIID.map (restrictWord n)):=Integrable.of_finite
  rw [←integral_map hp.aemeasurable hi.aestronglyMeasurable,integral_fintype hi,iid_vector]
  simp [g,prefix_mass,coin_is]

theorem channel_averaged (γ : ℝ) (n : ℕ) (F : List Bool→ℝ) :
    iid coin n (fun xs=>draw γ (sequence xs) n F)=iid coin n F := by
  induction n generalizing F with
  | zero => rfl
  | succ n ih =>
    have e (x : Bool) (xs : List Bool) : tail (sequence (x::xs))=sequence xs := by rfl
    have eq (x : Bool) (xs : List Bool) : draw γ (sequence (x::xs)) (n+1) F=
        ∑b : Bool,weight γ x b*draw γ (sequence xs) n (fun tail=>F (b::tail)) := by
      simp only [draw,e]; rfl
    simp only [iid,eq,iid_sum,iid_smul,ih]
    simp [coin_is,weight,lowProb]; ring

theorem fair_annealed (γ a b : ℝ) (n : ℕ) (E : ℝ) :
    annealed fairIID γ a b n E=pureCount 0 a b n E := by
  let F:=obs a b n E
  let L:=fun xs=>draw γ (sequence xs) n F
  have eq (y : Field) : frozen γ a b (origin y) n E=L (List.ofFn (restrictWord n y)) := by
    apply draw_local; intro i hi
    simp [sequence,origin,restrictWord,hi]
  unfold annealed; simp only [eq]; rw [latent_average n L]; exact channel_averaged γ n F

theorem iid_no_transition {γ : ℝ} (_h0 : 0≤γ) (_h1 : γ≤1) {a b : ℝ} (ha : 0<a) (hb : a<b) :
    (∀ k,FairK fairIID k) ∧ (∀E : ℝ,idos fairIID γ a b E=idos fairIID 0 a b E) ∧
    Tendsto (fun T : ℝ=> -Real.log (idos fairIID γ a b (Real.exp (-T)))/T) atTop (𝓝 (kappa 0 a b)) := by
  have eq (E : ℝ) : idos fairIID γ a b E=idos fairIID 0 a b E := by
    simp only [idos,fair_annealed]
  have lim:=full_erasure_exponent fairIID iid_stationary ha hb
  exact ⟨iid_fairK,eq,lim.congr (fun T=>by rw [eq])⟩
end C186AJ
