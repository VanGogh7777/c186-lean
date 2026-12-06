module
public import C186AJ.Thermodynamic
public import C186L.Thermal

@[expose] public section

noncomputable section
namespace C186AJ
open C186F C186B C186L Finset MeasureTheory Filter

/-- A comparator only: the all-low latent field need not be fair. At zero
retention the observed iid law is identical for every latent configuration. -/
def pureCount (γ a b : ℝ) (n : ℕ) (E : ℝ) := iid (weight γ false) n (obs a b n E)
theorem pure_draw (γ : ℝ) (n : ℕ) (F : List Bool→ℝ) :
    draw γ (fun _=>false) n F=iid (weight γ false) n F := by
  induction n generalizing F with
  | zero => rfl
  | succ n ih => change (∑x,weight γ false x*draw γ (fun _=>false) n (fun xs=>F (x::xs)))=_; simp only [ih,iid]
theorem erase_draw (y : ℕ→Bool) (n : ℕ) (F : List Bool→ℝ) :
    draw 0 y n F=iid (weight 0 false) n F := by
  induction n generalizing y F with
  | zero => rfl
  | succ n ih =>
    have eq (x : Bool) : weight 0 (y 0) x=weight 0 false x := by cases h : y 0 <;> cases x <;> norm_num [weight,lowProb]
    simp only [draw,ih,iid,eq]
theorem erased_annealed (μ : Measure Field) [IsProbabilityMeasure μ] (a b : ℝ) (n : ℕ) (E : ℝ) :
    annealed μ 0 a b n E=pureCount 0 a b n E := by
  simp only [annealed,frozen,erase_draw,pureCount,integral_const,probReal_univ,one_smul]
theorem pure_drifts {γ a b : ℝ} (h0 : 0≤γ) (h1 : γ≤1) (ha : 0<a)
    (drift : a<(1-γ)*(a+b)/2) :
    let P:=weight γ false
    let u:=gain a b
    let z:=kappa γ a b
    law (tilt P u z) ∧ 0<mean (tilt P u z) u ∧ mean P u<0 := by
  let P:=weight γ false
  let u:=gain a b
  let z:=kappa γ a b
  have spec:=root_spec h0 h1 ha drift
  have lawP:=site_law h0 h1 false
  have pp : 0<P false := by dsimp [P,weight,lowProb]; linarith
  have cv:=mgf_convex lawP.1 pp (show 0<u false from ha)
  have slope:=cv.slope_lt_of_hasDerivAt (Set.mem_univ 0) (Set.mem_univ z) spec.1 (mgf_hasDeriv P u z)
  have f0 : mgf P u 0=1 := by simpa [mgf] using lawP.2
  have fz : mgf P u z=1 := spec.2.1
  rw [slope_def_field,f0,fz] at slope
  simp only [sub_self,zero_div] at slope
  refine ⟨⟨fun x=>mul_nonneg (lawP.1 x) (Real.exp_pos _).le,fz⟩,?_,?_⟩
  · convert slope using 1; unfold mean tilt mgf; apply sum_congr rfl; intro x _; ring
  · change (∑x,weight γ false x*gain a b x)<0; rw [hidden_mean]; linarith
theorem pure_packing {γ a b E s : ℝ} (h0 : 0≤γ) (h1 : γ≤1)
    {K n m N : ℕ} (hn : 0<n) (fit : 13+13*(K*(n+m+1))≤N)
    (ht : 0≤E) (hs : 2*Real.exp (-s)^2≤E^2) :
    let P:=weight γ false
    let u:=gain a b
    K*(pLeft P u n s*pRight P u m s)≤pureCount γ a b N E := by
  let P:=weight γ false; let u:=gain a b; let S:=fun x=>[u x]
  have hh:=site_law h0 h1 false
  have lawpair (k : Fin K) := pair_law P u hh (k.val*(n+m+1)) n m N s (by
    have v:=Nat.mul_le_mul_right (n+m+1) (show k.val+1≤K from k.isLt)
    rw [Nat.add_mul,one_mul] at v; omega)
  have eq : iid P N (fun cs=>∑k : Fin K,if success u cs (k.val*(n+m+1)) n m s then (1:ℝ) else 0)
      =(K:ℝ)*(pLeft P u n s*pRight P u m s) := by
    rw [iid_sum]; simp only [lawpair,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  change (K:ℝ)*(pLeft P u n s*pRight P u m s)≤ iid P N _
  rw [←eq]; apply iid_mono _ hh.1; intro cs hcs
  have same : cs.flatMap S=cs.map u := by clear hcs; induction cs with
    | nil => rfl
    | cons x xs ih => simp [S,ih,List.flatMap_cons]
  have cnt:=count_groups (N:=N) (K:=K) (m:=m) [] S u (by simp [S]) (by simp [S]) cs hn
    (by omega) (by simp; omega) (by simp [same,hcs]) ht hs
  simp only [List.nil_append,same] at cnt
  change (∑k : Fin K,if success u cs (k.val*(n+m+1)) n m s then (1:ℝ) else 0) ≤
      (U8V.svCount (boxD (hop (cs.map u)) N) E:ℝ)
  exact_mod_cast cnt
end C186AJ
