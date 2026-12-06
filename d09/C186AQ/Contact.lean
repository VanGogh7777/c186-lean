module
public import C186AQ.Leaves
public import C186AL.GridContrast

@[expose] public section


/-! Literal half-open prefixes in an ordinary finite line restriction.
A sparse touch needs either the single predecessor at the box start or
one of the interior starts. A dense grain uses the rightmost live start. -/
noncomputable section
namespace C186AQ
open Classical Finset C186AL C186F
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency false
variable {N : ℕ}

abbrev Starts (N : ℕ) := Fin N→Bool

def prior (z : Starts N) (x : ℕ) : Finset (Fin N) :=
  univ.filter (fun k=>(k:ℕ)≤x ∧ z k=true)

def owner (z : Starts N) (x : ℕ) : Option (Fin N) :=
  if h : (prior z x).Nonempty then some ((prior z x).max' h) else none

theorem owner_spec {z : Starts N} {x : ℕ} {k : Fin N} (h : owner z x=some k) :
    (k:ℕ)≤x ∧ z k=true ∧ ∀ i : Fin N, (i:ℕ)≤x → z i=true → i≤k := by
  unfold owner at h
  split at h
  · next e =>
    have h' : (prior z x).max' e=k := Option.some.inj h
    have q : k∈prior z x := h' ▸ max'_mem _ _
    obtain ⟨a,b⟩ := (mem_filter.mp q).2
    refine ⟨a,b,fun i hi hs=>?_⟩
    rw [←h']
    exact le_max' _ _ (mem_filter.mpr ⟨mem_univ _,hi,hs⟩)
  · contradiction

theorem owner_of_max {z : Starts N} {x : ℕ} {k : Fin N} (hk : (k:ℕ)≤x)
    (hz : z k=true) (top : ∀ i : Fin N,(i:ℕ)≤x→z i=true→i≤k) :
    owner z x=some k := by
  have nk : k∈prior z x := mem_filter.mpr ⟨mem_univ _,hk,hz⟩
  have ne : (prior z x).Nonempty := ⟨k,nk⟩
  rw [owner,dite_eq_left ne]
  congr 1
  apply le_antisymm _ (le_max' _ _ nk)
  have t := (mem_filter.mp (max'_mem (prior z x) ne)).2
  exact top _ t.1 t.2

def paintPrefix (L : ℕ) (z code : Starts N) (bits : Fin N→ℕ→Bool) (x : ℕ) : Option Bool :=
  match owner z x with
  | none => none
  | some k => if x<(k:ℕ)+L ∧ code k=true then some (bits k (x-(k:ℕ))) else none

theorem painted_owner {L x : ℕ} {z code : Starts N} {bits : Fin N→ℕ→Bool}
    (h : paintPrefix L z code bits x≠none) :
    ∃ k, owner z x=some k ∧ x<(k:ℕ)+L ∧ code k=true := by
  unfold paintPrefix at h
  cases a : owner z x with
  | none => exact (h (by simp [a])).elim
  | some k =>
    refine ⟨k,rfl,?_⟩
    by_contra! q
    exact h (by simp [a,show ¬(x<(k:ℕ)+L ∧ code k=true) by simpa only [not_and] using q])

/-- A finite restriction needs only the physical left sleeve of width
L: changing starts, codes or payloads outside that sleeve does not
change the mark at x. This is a local compatibility result, not
existence of a projectively consistent forest of flag words. -/
theorem prefix_restriction_local {L x : ℕ} {z z' code code' : Starts N}
    {bits bits' : Fin N→ℕ→Bool}
    (marks : ∀ i : Fin N,(i:ℕ)≤x → x<(i:ℕ)+L → z i=z' i)
    (emission : ∀ i : Fin N,(i:ℕ)≤x → x<(i:ℕ)+L → code i=code' i)
    (same : ∀ i : Fin N,(i:ℕ)≤x → x<(i:ℕ)+L →
      bits i (x-(i:ℕ))=bits' i (x-(i:ℕ))) :
    paintPrefix L z code bits x=paintPrefix L z' code' bits' x := by
  have one {u u' c c' : Starts N} {v v' : Fin N→ℕ→Bool}
      (changeMark : ∀ i : Fin N,(i:ℕ)≤x → x<(i:ℕ)+L → u i=u' i)
      (changeCode : ∀ i : Fin N,(i:ℕ)≤x → x<(i:ℕ)+L → c i=c' i)
      (changeBit : ∀ i : Fin N,(i:ℕ)≤x → x<(i:ℕ)+L →
        v i (x-(i:ℕ))=v' i (x-(i:ℕ)))
      (existsWrite : paintPrefix L u c v x≠none) :
      paintPrefix L u c v x=paintPrefix L u' c' v' x := by
    obtain ⟨k,own,close,code⟩ := painted_owner existsWrite
    obtain ⟨le,live,largest⟩ := owner_spec own
    have live' : u' k=true := (changeMark k le close).symm.trans live
    have code' : c' k=true := (changeCode k le close).symm.trans code
    have own' := owner_of_max le live' (fun j jx jlive=>by
      by_contra! b
      have jl : (k:ℕ)<(j:ℕ) := b
      have near : x<(j:ℕ)+L := by omega
      exact (not_le_of_gt b) (largest j jx ((changeMark j jx near).trans jlive)))
    simp [paintPrefix,own,own',close,code,code',changeBit k le close]
  by_cases h : paintPrefix L z code bits x≠none
  · exact one marks emission same h
  · by_cases h' : paintPrefix L z' code' bits' x≠none
    · exact (one (fun i h v=>(marks i h v).symm) (fun i h v=>(emission i h v).symm)
        (fun i h v=>(same i h v).symm) h').symm
    · rw [not_ne_iff.mp h,not_ne_iff.mp h']

def hit (a M : ℕ) (paint : ℕ→Option Bool) : Bool :=
  decide (∃ i : Fin M,paint (a+i.val)≠none)

def firstCode (z code : Starts N) (a : ℕ) : ℝ :=
  match owner z a with
  | none => 0
  | some k => bitWeight (code k)

def siteCode (z code : Starts N) (k : Fin N) : ℝ :=
  bitWeight (z k)*bitWeight (code k)

theorem sparse_hit_cover (L a M : ℕ) (z code : Starts N) (bits : Fin N→ℕ→Bool) :
    bitWeight (hit a M (paintPrefix L z code bits)) ≤
      firstCode z code a + ∑ k∈(univ : Finset (Fin N)).filter (fun k : Fin N=>a<(k:ℕ) ∧ (k:ℕ)<a+M),siteCode z code k := by
  have f0 : 0≤firstCode z code a := by
    unfold firstCode
    split
    · exact le_rfl
    · unfold bitWeight;split <;> norm_num
  have s0 (k : Fin N) : 0≤siteCode z code k := by unfold siteCode bitWeight; split <;> split <;> norm_num
  by_cases h : ∃ i : Fin M,paintPrefix L z code bits (a+i.val)≠none
  · obtain ⟨i,hi⟩ := id h
    obtain ⟨k,hk,_,hc⟩ := painted_owner hi
    have spec := owner_spec hk
    by_cases kA : (k:ℕ)≤a
    · have own : owner z a=some k := owner_of_max kA spec.2.1
        (fun j hj hmark=>spec.2.2 j (by omega) hmark)
      have v := sum_nonneg (s:=(univ : Finset (Fin N)).filter (fun k : Fin N=>a<(k:ℕ) ∧ (k:ℕ)<a+M))
        (fun k _=>s0 k)
      simp [hit,h,bitWeight,firstCode,own,hc]
      exact v
    · have mem : k∈(univ : Finset (Fin N)).filter (fun k : Fin N=>a<(k:ℕ) ∧ (k:ℕ)<a+M) :=
        mem_filter.mpr ⟨mem_univ _,by omega,by have := i.isLt; omega⟩
      have lo := single_le_sum (f:=siteCode z code) (fun j _=>s0 j) mem
      have eq : siteCode z code k=1 := by simp [siteCode,bitWeight,hc,spec.2.1]
      simp [hit,h,bitWeight]
      linarith only [lo,f0,eq]
  · simp [hit,h,bitWeight]
    exact add_nonneg f0 (sum_nonneg (fun j _=>s0 j))

private theorem bounded_interval {q m : ℕ} {P : Fin N→Prop} [DecidablePred P]
    (h : ∀ i,P i→q≤(i:ℕ) ∧ (i:ℕ)<q+m) :
    ((univ : Finset (Fin N)).filter P).card≤m := by
  rw [←Finset.card_range m]
  refine card_le_card_of_injOn (fun i : Fin N=>i.val-q) ?_ ?_
  · intro i hi
    have k := h i (mem_filter.mp hi).2
    apply mem_range.mpr
    change i.val-q<m
    omega
  · intro i hi j hj eq
    have ki := (h i (mem_filter.mp hi).2).1
    have kj := (h j (mem_filter.mp hj).2).1
    change i.val-q=j.val-q at eq
    exact Fin.ext (by omega)

def startsMass (N : ℕ) (ρ : ℝ) : Starts N→ℝ :=
  independent (fun _=>bernoulli ρ)

theorem starts_law {ρ : ℝ} (ρ0 : 0≤ρ) (ρ1 : ρ≤1) : law (startsMass N ρ) :=
  independent_law _ (fun _=>bernoulli_law ρ0 ρ1)

theorem starts_coordinate {ρ : ℝ} (ρ0 : 0≤ρ) (ρ1 : ρ≤1) (k : Fin N) :
    ex (startsMass N ρ) (fun z=>bitWeight (z k))=ρ := by
  unfold startsMass
  rw [independent_marginal _ (fun _=>bernoulli_law ρ0 ρ1) k bitWeight,bernoulli_read]
  simp [bitWeight]

section Joint
variable {U V : Type} [Fintype U] [Fintype V]

def conditional (p : U→ℝ) (q : U→V→ℝ) (x : U×V) := p x.1*q x.1 x.2

theorem conditional_ex (p : U→ℝ) (q : U→V→ℝ) (G : U×V→ℝ) :
    ex (conditional p q) G=ex p (fun u=>ex (q u) (fun v=>G (u,v))) := by
  unfold ex conditional
  rw [Fintype.sum_prod_type]
  simp only [mul_sum,mul_assoc]

theorem conditional_law {p : U→ℝ} {q : U→V→ℝ} (hp : law p) (hq : ∀ u,law (q u)) :
    law (conditional p q) := by
  refine ⟨fun u=>mul_nonneg (hp.1 u.1) ((hq u.1).1 u.2),?_⟩
  have h : ex (conditional p q) (fun _=>1)=1 := by
    rw [conditional_ex]
    simp only [ex_const (hq _),ex_const hp]
  simpa only [ex,mul_one] using h

end Joint

/-- Sparse start words are i.i.d. The conditional code law uses one
actual evaluated word per supplied root, not one independent word per
leaf. No independence between sparse contact indicators is assumed. -/
def sparseMass {δ p b η : ℝ} (ρ : ℝ) (p0 : 0≤p) (p1 : p<1) (b0 : 0<b) (b1 : b<1) (η0 : 0≤η)
    (geometry : Starts N→Forest (Fin N) p) : ((Starts N)×(Starts N))→ℝ :=
  conditional (startsMass N ρ) (fun z=>codeMass (δ:=δ) p0 p1 b0 b1 η0 (geometry z))

theorem sparse_mass_law {δ p b η ρ : ℝ} (ρ0 : 0≤ρ) (ρ1 : ρ≤1)
    (p0 : 0≤p) (p1 : p<1) (b0 : 0<b) (b1 : b<1) (η0 : 0≤η)
    (low : p≤δ) (high : δ≤1) (geometry : Starts N→Forest (Fin N) p) :
    law (sparseMass (δ:=δ) ρ p0 p1 b0 b1 η0 geometry) :=
  conditional_law (starts_law ρ0 ρ1) (fun z=>codeMass_law p0 p1 b0 b1 η0 (geometry z) low high)

theorem actual_sparse_contact {δ p b η ρ : ℝ} (ρ0 : 0≤ρ) (ρ1 : ρ≤1)
    (p0 : 0≤p) (p1 : p<1) (b0 : 0<b) (b1 : b<1) (η0 : 0≤η) (low : p≤δ) (high : δ≤1)
    (geometry : Starts N→Forest (Fin N) p)
    (bits : Starts N×Starts N→Fin N→ℕ→Bool) (L a M : ℕ) :
    ex (sparseMass (δ:=δ) ρ p0 p1 b0 b1 η0 geometry)
      (fun z=>bitWeight (hit a M (paintPrefix L z.1 z.2 (bits z)))) ≤ δ*(1+(M:ℝ)*ρ) := by
  let q := fun z=>codeMass (δ:=δ) p0 p1 b0 b1 η0 (geometry z)
  have hq (z : Starts N) := codeMass_law p0 p1 b0 b1 η0 (geometry z) low high
  let μ := startsMass N ρ
  have hμ : law μ := starts_law ρ0 ρ1
  let A := (univ : Finset (Fin N)).filter (fun k : Fin N=>a<(k:ℕ) ∧ (k:ℕ)<a+M)
  have δ0 : 0≤δ := p0.trans low
  have m (z : Starts N) (i : Fin N) :
      ex (q z) (fun v=>bitWeight (v i))=δ :=
    codeMass_coordinate p0 p1 b0 b1 η0 (geometry z) low high i
  have first (z : Starts N) : ex (q z) (fun v=>firstCode z v a)≤δ := by
    simp only [firstCode]
    cases e : owner z a
    · exact (ex_const (hq z) 0).trans_le δ0
    · exact (m z _).le
  have mid (k : Fin N) : ex (conditional μ q) (fun z=>siteCode z.1 z.2 k)=ρ*δ := by
    rw [conditional_ex]
    simp only [siteCode,ex_mul,m]
    conv_lhs => arg 2; ext z; rw [mul_comm]
    rw [ex_mul,show ex μ (fun z=>bitWeight (z k))=ρ from starts_coordinate ρ0 ρ1 k,mul_comm]
  change ex (conditional μ q) _≤_
  apply (ex_mono (conditional_law hμ hq)
    (fun z=>sparse_hit_cover L a M z.1 z.2 (bits z))).trans
  rw [ex_add]
  have fst : ex (conditional μ q) (fun z=>firstCode z.1 z.2 a)≤δ := by
    rw [conditional_ex,←ex_const hμ δ]
    exact ex_mono hμ first
  have sx : ex (conditional μ q) (fun z=>∑ k∈A,siteCode z.1 z.2 k)=(A.card:ℝ)*(ρ*δ) := by
    unfold ex
    simp only [mul_sum]
    rw [sum_comm]
    change (∑ k∈A,ex (conditional μ q) (fun z=>siteCode z.1 z.2 k))=_
    simp [mid,nsmul_eq_mul]
  change ex (conditional μ q) (fun z=>firstCode z.1 z.2 a)+
    ex (conditional μ q) (fun z=>∑ k∈A,siteCode z.1 z.2 k)≤_
  rw [sx]
  have card : (A.card:ℝ)≤(M:ℝ) := by
    exact_mod_cast bounded_interval (q:=a) (m:=M)
      (P:=fun k : Fin N=>a<(k:ℕ) ∧ (k:ℕ)<a+M) (fun _ h=>⟨h.1.le,h.2⟩)
  nlinarith only [fst,mul_le_mul_of_nonneg_right card (mul_nonneg ρ0 δ0)]

/-- Dense grains of width T, with the original rightmost-start rule.
For any nontransparent hit, one actual start belongs to the physical
intersection strip; the bound does not assume grain disjointness. -/
theorem actual_dense_contact {θ : ℝ} (θ0 : 0≤θ) (θ1 : θ≤1)
    (bits : Starts N→Fin N→ℕ→Bool) (T a M : ℕ) :
    ex (startsMass N θ) (fun z=>bitWeight (hit a M (paintPrefix T z (fun _=>true) (bits z))))≤
      ((T+M:ℕ):ℝ)*θ := by
  let A := (univ : Finset (Fin N)).filter (fun k : Fin N=>a+1-T≤(k:ℕ) ∧ (k:ℕ)<a+M)
  have b (z : Starts N) :
      bitWeight (hit a M (paintPrefix T z (fun _=>true) (bits z)))≤∑ k∈A,bitWeight (z k) := by
    by_cases h : ∃ i : Fin M,paintPrefix T z (fun _=>true) (bits z) (a+i.val)≠none
    · obtain ⟨i,hi⟩ := id h
      obtain ⟨k,hk,pay,_⟩ := painted_owner hi
      have spec := owner_spec hk
      have mi := i.isLt
      have mem : k∈A := mem_filter.mpr ⟨mem_univ _,by omega,by omega⟩
      have lo := single_le_sum (f:=fun k=>bitWeight (z k))
        (fun j _=>by unfold bitWeight;split <;> norm_num) mem
      simpa [hit,h,bitWeight,spec.2.1] using lo
    · simp [hit,h,bitWeight]
  apply (ex_mono (starts_law θ0 θ1) b).trans
  unfold ex
  simp only [mul_sum]
  rw [sum_comm]
  change (∑ k∈A,ex (startsMass N θ) (fun z=>bitWeight (z k)))≤_
  simp only [starts_coordinate θ0 θ1,sum_const,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ θ0
  exact_mod_cast bounded_interval (q:=a+1-T) (m:=T+M)
    (P:=fun k : Fin N=>a+1-T≤(k:ℕ) ∧ (k:ℕ)<a+M) (fun _ h=>⟨h.1,by omega⟩)

end C186AQ
