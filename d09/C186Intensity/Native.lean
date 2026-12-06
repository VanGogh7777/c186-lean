module
public import C186Intensity.Functional
public import C186Intensity.Challenge

@[expose] public section

/-! The actual conditional middle-label intensity from DRE04B ERASURE,
used by the fixed-material DRE09 sharp spectral converse. -/
noncomputable section
namespace C186Intensity
open Classical Finset C186F C186AL C186AO C186Pivot
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

private theorem interval_le {N : ℕ} (y : Fin N→Bool) {a b : ℕ} (aN : a≤N) (bN : b≤N) :
    |(∑ i∈Ico a b,siteSpin y i)|≤discrepancy y := by
  unfold discrepancy
  apply le_max'
  exact mem_image.mpr ⟨(⟨a,by omega⟩,⟨b,by omega⟩),mem_univ _,rfl⟩

private theorem oriented_interval {N : ℕ} (y : Fin N→Bool) (row : Bool) (e : Fin N)
    {j : ℕ} (jn : j≤pathLen row e) :
    |(∑ i∈range j,spin (latentPath y row e i))|≤discrepancy y := by
  have read (i : ℕ) (hi : i∈range j) :
      spin (latentPath y row e i) = siteSpin y (pathIdx row e.val i) := by
    have h : i<pathLen row e := (mem_range.mp hi).trans_le jn
    have z := (pathEmbedding row e ⟨i,h⟩).isLt
    change pathIdx row e.val i<N at z
    simp [latentPath,h,siteSpin,z,pathEmbedding]
  rw [sum_congr rfl read]
  have en := e.isLt
  cases row with
  | false =>
    simp only [pathIdx,pathLen,Bool.false_eq_true,ite_false] at jn ⊢
    have fit : e.val+j≤N := by omega
    have h := interval_le y (a:=e.val) (b:=e.val+j) en.le fit
    rwa [sum_Ico_eq_sum_range,Nat.add_sub_cancel_left] at h
  | true =>
    simp only [pathIdx,pathLen,ite_true] at jn ⊢
    let a := e.val+1-j
    have aN : a≤N := by unfold a; omega
    have bN : e.val+1≤N := by omega
    have h := interval_le y aN bN
    rw [sum_Ico_eq_sum_range,show e.val+1-a=j by unfold a;omega] at h
    rw [←sum_range_reflect (fun i=>siteSpin y (a+i)) j] at h
    refine le_trans (le_of_eq (congrArg abs (sum_congr rfl (fun i hi=>?_)))) h
    have ij := mem_range.mp hi
    congr 1
    unfold a
    omega

private theorem mg_nonnegative (p : Tape) (lp : ∀ i,law (p i)) (g : Bool→ℝ) (r : ℝ) (i : ℕ) :
    0≤mg p g r i := by
  unfold mg
  exact sum_nonneg (fun b _=>mul_nonneg ((lp i).1 b) (Real.exp_pos _).le)

private theorem worst_monotone {η γ u v r : ℝ} (ha : 0<u) (hab : u<v)
    (r0 : 0≤r) (lg : γ≤η) :
    C186AJ.worst γ u v r≤C186AJ.worst η u v r := by
  rw [C186AJ.worst_formula,C186AJ.worst_formula]
  have h := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (show -v≤u by linarith) r0)
  nlinarith only [mul_nonneg (sub_nonneg.mpr lg) (sub_nonneg.mpr h)]

private theorem contrast_nn {u v β : ℝ} (ha : 0<u) (hab : u<v) (β0 : 0≤β) :
    0≤contrast u v β := by
  unfold contrast
  have h := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (show -v≤u by linarith) β0)
  linarith

private theorem fair_site {u v β γ : ℝ} (root : C186AJ.worst 0 u v β=1)
    (y : Bool) (i : ℕ) :
    mg (fun _=>C186AJ.weight γ y) (C186AJ.gain u v) β i =
      1+contrast u v β*γ*spin y := by
  rw [C186AJ.worst_formula] at root
  have a : (Real.exp (u*β)+Real.exp (-v*β))/2=1 := by simpa using root
  calc
    _ = (Real.exp (u*β)+Real.exp (-v*β))/2+contrast u v β*γ*spin y := by
      cases y <;> simp [mg,C186AJ.weight,C186AJ.lowProb,C186AJ.gain,contrast,spin,mul_comm β] <;> ring
    _ = _ := by rw [a]

private theorem fair_prefix {N : ℕ} (y : Fin N→Bool) (row : Bool) (e : Fin N)
    {γ u v β : ℝ} (γ0 : 0≤γ) (γ1 : γ≤1) (ha : 0<u) (hab : u<v) (β0 : 0≤β)
    (root : C186AJ.worst 0 u v β=1) {j : ℕ} (jn : j≤pathLen row e) :
    (∏ i∈range j,mg (fun k=>C186AJ.weight γ (latentPath y row e k)) (C186AJ.gain u v) β i)
       ≤ Real.exp (contrast u v β*γ*discrepancy y) := by
  let c := contrast u v β*γ
  have c0 : 0≤c := mul_nonneg (contrast_nn ha hab β0) γ0
  let p := fun k=>C186AJ.weight γ (latentPath y row e k)
  calc
    _ ≤ ∏ i∈range j,Real.exp (c*spin (latentPath y row e i)) := by
      apply Finset.prod_le_prod₀
      · intro i _
        exact mg_nonnegative p (fun k=>C186AJ.site_law γ0 γ1 (latentPath y row e k)) _ _ i
      · intro i _
        have e' : mg p (C186AJ.gain u v) β i = 1+c*spin (latentPath y row e i) :=
          fair_site (γ:=γ) root (latentPath y row e i) i
        rw [e']
        simpa only [add_comm] using Real.add_one_le_exp (c*spin (latentPath y row e i))
    _ = Real.exp (c*∑ i∈range j,spin (latentPath y row e i)) := by rw [←Real.exp_sum,Finset.mul_sum]
    _ ≤ _ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      ((le_abs_self _).trans (oriented_interval y row e jn)) c0)

private theorem local_union {N : ℕ} (γ u v t : ℝ) (y : Fin N→Bool) (w : ℝ) (k : ℕ)
    (γ0 : 0≤γ) (γ1 : γ≤1) (B : ℝ)
    (each : ∀ (row : Bool) (e : Fin N),
      ex (C186AK.kernel γ y) (fun x=>indicator
        (w<bandMass (diagonal u v x) (Real.exp (-t)) 0 N k row e.val))≤B) :
    ex (C186AK.kernel γ y) (fun x=>indicator (∃ (row : Bool) (e : Fin N),
      w<bandMass (diagonal u v x) (Real.exp (-t)) 0 N k row e.val))≤(2*(N:ℝ))*B := by
  let I (x : Fin N→Bool) (q : Bool×Fin N) :=
    indicator (w<bandMass (diagonal u v x) (Real.exp (-t)) 0 N k q.1 q.2.val)
  have i0 (x : Fin N→Bool) (q : Bool×Fin N) : 0≤ I x q := by unfold I indicator; split <;> norm_num
  calc
    _ ≤ ex (C186AK.kernel γ y) (fun x=>∑ q : Bool×Fin N,I x q) := by
      apply ex_mono (physical_channel_law γ0 γ1 y)
      intro x
      unfold indicator
      split_ifs with hh
      · obtain ⟨row,e,h⟩ := hh
        have v : I x (row,e)=1 := by simp [I,indicator,h]
        exact v ▸ single_le_sum (fun q _=>i0 x q) (mem_univ (row,e))
      · exact sum_nonneg (fun q _=>i0 x q)
    _ = ∑ q : Bool×Fin N,ex (C186AK.kernel γ y) (fun x=>I x q) := ex_sum _ _
    _ ≤ ∑ _q : Bool×Fin N,B := sum_le_sum (fun q _=>each q.1 q.2)
    _ = _ := by simp [nsmul_eq_mul, Nat.cast_mul]

/-- On a compact positive-drift range, a literal middle three-bin row or
column label under the actual conditional refresh has both exact-root
bounds. Here w₀ is a uniform lower bound for the existing dyadic weights
at middle scales, not a new condition on a spectral or probability output. -/
theorem native_two_root_label_intensity {u v Γ w₀ : ℝ}
    (u0 : 0<u) (uv : u<v) (Γ0 : 0≤Γ) (Γ1 : Γ≤1)
    (drift : u<(1-Γ)*(u+v)/2) (w0 : 0<w₀) (w1 : w₀≤1) :
    ∃ C>0,∀ {N : ℕ} (y : Fin N→Bool) {γ : ℝ},0≤γ → γ≤Γ →
      ∀ (t : ℝ) (w : ℕ→ℝ) (b k : ℕ) (fit : b*2^k+3*2^k≤N),w₀≤w k →
      nativeLabelProb γ u v t y w b k ≤ C*((2:ℕ)^k:ℝ)*
        min (Real.exp (-C186AJ.kappa γ u v*t))
          (Real.exp (-C186AJ.kappa 0 u v*t+contrast u v (C186AJ.kappa 0 u v)*γ*discrepancy (view fit y))) := by
  let β := C186AJ.kappa 0 u v
  have drift0 : u<(1-(0:ℝ))*(u+v)/2 := by nlinarith only [drift,mul_nonneg Γ0 (show 0≤u+v by linarith)]
  have F := C186AJ.root_spec (γ:=0) le_rfl zero_le_one u0 drift0
  have βp : 0<β := F.1
  let σ := C186AJ.kappa Γ u v/2
  have S := C186AJ.root_spec Γ0 Γ1 u0 drift
  have σp : 0<σ := by unfold σ; linarith only [S.1]
  have σlt : σ<C186AJ.kappa Γ u v := by unfold σ; linarith only [S.1]
  let q := C186AJ.worst Γ u v σ
  have q1 : q<1 := S.2.2 σ σp σlt
  have q0 : 0≤q := by
    unfold q C186AJ.worst mgf
    exact sum_nonneg (fun b _=>mul_nonneg ((C186AJ.site_law Γ0 Γ1 false).1 b) (Real.exp_pos _).le)
  obtain ⟨D,Dp,H⟩ := functional_root βp.le σp.le q0 q1
  let U := D*Real.exp (β*(-Real.log w₀))
  have Up : 0<U := mul_pos Dp (Real.exp_pos _)
  refine ⟨6*U,by positivity,?_⟩
  intro N y γ γ0 γΓ t w b k fit wk
  have γ1 := γΓ.trans Γ1
  have driftγ : u<(1-γ)*(u+v)/2 := by
    nlinarith only [drift,mul_nonneg (sub_nonneg.mpr γΓ) (show 0≤u+v by linarith)]
  let κ := C186AJ.kappa γ u v
  have K := C186AJ.root_spec γ0 γ1 u0 driftγ
  have κp : 0<κ := K.1
  have κβ : κ≤β := by
    by_contra! lt
    have h := K.2.2 β βp lt
    have M := worst_monotone u0 uv βp.le γ0
    change C186AJ.worst 0 u v β ≤ C186AJ.worst γ u v β at M
    rw [show C186AJ.worst 0 u v β=1 from F.2.1] at M
    linarith
  let n := 3*2^k
  let z := view fit y
  let L (r A : ℝ) := U*A*Real.exp (-r*t)
  let G := fun x : Fin n→Bool => indicator (∃ (row : Bool) (e : Fin n),
    w k<bandMass (diagonal u v x) (Real.exp (-t)) 0 n k row e.val)
  have reduction : nativeLabelProb γ u v t y w b k=ex (C186AK.kernel γ z) G := by
    unfold nativeLabelProb
    calc
      _ = ex (C186AK.kernel γ y) (fun x=>G (view fit x)) := by
        apply congrArg (ex (C186AK.kernel γ y))
        funext x
        unfold G indicator
        exact if_congr (label_view x u v _ w b k fit) rfl rfl
      _ = _ := view_expect fit γ0 γ1 y G
  have endpoint (row : Bool) (e : Fin n) (r A : ℝ) (r0 : 0≤r) (rb : r≤β) (A0 : 0≤A)
      (pre : ∀ j≤pathLen row e,
        (∏ i∈range j,mg (fun a=>C186AJ.weight γ (latentPath z row e a)) (C186AJ.gain u v) r i)≤A) :
      ex (C186AK.kernel γ z) (fun x=>indicator
        (w k<bandMass (diagonal u v x) (Real.exp (-t)) 0 n k row e.val))≤L r A := by
    let p := fun a=>C186AJ.weight γ (latentPath z row e a)
    have lp (i : ℕ) : law (p i) := C186AJ.site_law γ0 γ1 _
    have disc (i : ℕ) : mg p (C186AJ.gain u v) σ i≤q := by
      have h := C186AJ.mgf_worst γ0 u0 uv σp (latentPath z row e i)
      have hh := h.trans (worst_monotone u0 uv σp.le γΓ)
      simpa only [mg,mgf,mul_comm σ] using hh
    have hh := H p lp (C186AJ.gain u v) disc r0 rb 0 (pathLen row e) 0 (t+Real.log w₀) A
      (by simpa only [Nat.zero_add] using pre)
    let V (xs : List Bool) :=
      indicator (Real.exp (t+Real.log w₀)<(List.map Real.exp (trace (C186AJ.gain u v) 0 xs)).sum)
    change draw p 0 (pathLen row e) V ≤ _ at hh
    rw [←path_expect γ0 γ1 z row e V] at hh
    have point (x : Fin n→Bool) : (indicator
        (w k<bandMass (diagonal u v x) (Real.exp (-t)) 0 n k row e.val))≤V (observedPath x row e) := by
      unfold V indicator
      split_ifs with l h h
      · exact le_rfl
      · have e0 := wk.trans_lt (l.trans_le (full_row x row e u v t k))
        have e1 := mul_lt_mul_of_pos_right e0 (Real.exp_pos t)
        rw [mul_assoc, mul_comm ((List.map Real.exp (trace (C186AJ.gain u v) 0 (observedPath x row e))).sum),
          ←mul_assoc,←Real.exp_add,neg_add_cancel,Real.exp_zero,one_mul] at e1
        rw [Real.exp_add,Real.exp_log w0,mul_comm] at h
        exact False.elim (h e1)
      · norm_num
      · exact le_rfl
    refine ((ex_mono (physical_channel_law γ0 γ1 z) point).trans hh).trans ?_
    have log0 : 0≤-Real.log w₀ := neg_nonneg.mpr (Real.log_nonpos w0.le w1)
    have M := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right rb log0)
    rw [show r*(0-(t+Real.log w₀))=r*(-Real.log w₀)+ -r*t by ring,Real.exp_add]
    unfold L U
    calc
      _ = D*Real.exp (r*(-Real.log w₀))*A*Real.exp (-r*t) := by ring
      _ ≤ _ := by gcongr
  have kap (row : Bool) (e : Fin n) :
      ex (C186AK.kernel γ z) (fun x=>indicator
         (w k<bandMass (diagonal u v x) (Real.exp (-t)) 0 n k row e.val))≤L κ 1 := by
    apply endpoint row e κ 1 κp.le κβ zero_le_one
    intro j _
    let p := fun i=>C186AJ.weight γ (latentPath z row e i)
    calc
      _ ≤ ∏ _i∈range j,(1:ℝ) := by
        apply prod_le_prod₀
        · intro i _
          exact mg_nonnegative p (fun _=>C186AJ.site_law γ0 γ1 _) _ _ _
        · intro i _
          have h := C186AJ.mgf_worst γ0 u0 uv κp (latentPath z row e i)
          rw [show C186AJ.worst γ u v κ=1 from K.2.1] at h
          simpa only [mg,mgf,mul_comm κ] using h
      _ = _ := by simp
  let B := Real.exp (contrast u v β*γ*discrepancy z)
  have far (row : Bool) (e : Fin n) :
      ex (C186AK.kernel γ z) (fun x=>indicator
         (w k<bandMass (diagonal u v x) (Real.exp (-t)) 0 n k row e.val))≤L β B := by
    exact endpoint row e β B βp.le le_rfl (Real.exp_pos _).le
      (fun j hj=>fair_prefix z row e γ0 γ1 u0 uv βp.le F.2.1 hj)
  have a := local_union γ u v t z (w k) k γ0 γ1 _ kap
  have f := local_union γ u v t z (w k) k γ0 γ1 _ far
  rw [reduction,mul_min_of_nonneg _ _ (by positivity)]
  apply le_min
  · convert a using 1
    simp [L,κ,Nat.cast_mul]
    ring
  · convert f using 1
    rw [show -β*t+contrast u v β*γ*discrepancy z =
      (contrast u v β*γ*discrepancy z) + -β*t by ring,Real.exp_add]
    simp only [L,B,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    ring

end C186Intensity
