module
public import C186Intensity.Walk
public import C186Pivot.Original
public import C186AO.RefreshRestriction
import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-! Literal endpoint-oriented slices of the measured word, with the
original three-bin band sum bounded by its entire prefix functional. -/
namespace C186Intensity
open Classical Finset C186F C186AO C186AL C186B C186Pivot U8V
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

def pathLen {N : ℕ} (row : Bool) (e : Fin N) : ℕ :=
  if row then e.val+1 else N-e.val
def pathIdx (row : Bool) (e j : ℕ) : ℕ := if row then e-j else e+j

def pathEmbedding {N : ℕ} (row : Bool) (e : Fin N) : Fin (pathLen row e) ↪ Fin N :=
  ⟨fun j=>⟨pathIdx row e.val j.val,by
    have h := j.isLt
    have he := e.isLt
    cases row <;> simp only [pathIdx,pathLen,Bool.false_eq_true,ite_false,ite_true] at * <;> omega⟩,
    fun j k same=>by
      have h := congrArg Fin.val same
      change pathIdx row e.val j.val=pathIdx row e.val k.val at h
      have je := j.isLt
      have ke := k.isLt
      apply Fin.ext
      cases row <;> simp only [pathIdx,pathLen,Bool.false_eq_true,ite_false,ite_true] at * <;> omega⟩

def latentPath {N : ℕ} (y : Fin N→Bool) (row : Bool) (e : Fin N) (i : ℕ) : Bool :=
  if h : i<pathLen row e then y (pathEmbedding row e ⟨i,h⟩) else false

def observedPath {N : ℕ} (x : Fin N→Bool) (row : Bool) (e : Fin N) : List Bool :=
  List.ofFn (fun j=>x (pathEmbedding row e j))

theorem path_expect {N : ℕ} {γ : ℝ} (γ0 : 0≤γ) (γ1 : γ≤1)
    (y : Fin N→Bool) (row : Bool) (e : Fin N) (F : List Bool→ℝ) :
    ex (C186AK.kernel γ y) (fun x=>F (observedPath x row e)) =
      draw (fun i=>C186AJ.weight γ (latentPath y row e i)) 0 (pathLen row e) F := by
  have ofFn_draw (p : Tape) (i n : ℕ) (f : List Bool→ℝ) :
      ex (independent (fun j : Fin n=>p (i+j.val))) (fun x=>f (List.ofFn x)) = draw p i n f := by
    induction n generalizing i f with
    | zero =>
      have w : Subsingleton (Fin 0→Bool) := ⟨fun x y=>funext fun j=>Fin.elim0 j⟩
      simp [draw,ex,independent]
    | succ n ih =>
      unfold ex
      rw [←(Fin.consEquiv (fun _ : Fin (n+1)=>Bool)).sum_comp,Fintype.sum_prod_type]
      simp only [Fin.consEquiv_apply,independent,Fin.prod_univ_succ,Fin.cons_zero,
        Fin.cons_succ,List.ofFn_succ,Fin.val_zero,Nat.add_zero,Fin.val_succ,draw]
      have add (j : Fin n) : i+(j.val+1)=(i+1)+j.val := by omega
      simp_rw [add,mul_assoc,←mul_sum]
      apply sum_congr rfl;intro b _
      congr 1
      simpa only [ex,independent] using ih (i+1) (fun xs=>f (b::xs))
  let E := pathEmbedding row e
  have push : C186AL.push (fun x j=>x (E j)) (C186AK.kernel γ y)=
      independent (fun j=>C186AJ.weight γ (y (E j))) := by
    funext x
    change (∑ v,(C186AK.kernel γ y v)*atom (fun j=>v (E j)) x)=_
    have eq (v : Fin N→Bool) : atom (fun j=>v (E j)) x=atom x (fun j=>v (E j)) := by
      unfold atom
      by_cases hp : x=(fun j=>v (E j))
      · rw [ite_eq_left hp,ite_eq_left hp.symm]
      · rw [ite_eq_right hp,ite_eq_right (Ne.symm hp)]
    simp_rw [eq]
    exact embedded_atoms E _ (fun i=>C186AJ.site_law γ0 γ1 (y i)) x
  let p := fun i=>C186AJ.weight γ (latentPath y row e i)
  have eq : (fun j : Fin (pathLen row e)=>C186AJ.weight γ (y (E j)))=
      (fun j : Fin (pathLen row e)=>p (0+j.val)) := by
    funext j
    simp [p,latentPath,E,j.isLt]
  have h := C186AL.push_ex (fun x j=>x (E j)) (C186AK.kernel γ y)
    (fun w=>F (List.ofFn w))
  rw [push,eq,ofFn_draw p 0] at h
  exact h.symm

private theorem path_prefix_sum {N : ℕ} (x : Fin N→Bool) (row : Bool) (e : Fin N)
    (u v : ℝ) {j : ℕ} (jn : j≤pathLen row e) :
    prefixGain (C186AJ.gain u v) (observedPath x row e) j =
      ∑ i∈range j,(gainWord u v x)[pathIdx row e.val i]?.getD 0 := by
  let L := observedPath x row e
  have Ll : L.length=pathLen row e := by simp [L,observedPath]
  have jl : j≤(L.map (C186AJ.gain u v)).length := by simpa [Ll] using jn
  have read := C186B.sum_take_drop (L.map (C186AJ.gain u v)) 0 j (by simpa using jl)
  change ((L.take j).map (C186AJ.gain u v)).sum = _
  have htake : (L.take j).map (C186AJ.gain u v)=(L.map (C186AJ.gain u v)).take j := by simp
  rw [htake]
  simp only [List.drop_zero,Nat.zero_add] at read
  rw [read]
  apply sum_congr rfl
  intro i hi
  have ii : i<pathLen row e := (mem_range.mp hi).trans_le jn
  have e0 := (pathEmbedding row e ⟨i,ii⟩).isLt
  change pathIdx row e.val i<N at e0
  have mm : i<(L.map (C186AJ.gain u v)).length := by simpa [Ll] using ii
  have gN : pathIdx row e.val i<(gainWord u v x).length := by simpa [gainWord] using e0
  rw [List.getElem?_eq_getElem mm,List.getElem?_eq_getElem gN]
  simp only [Option.getD_some,List.getElem_map,L,observedPath,List.getElem_ofFn,gainWord]
  congr 1

theorem full_row {N : ℕ} (x : Fin N→Bool) (row : Bool) (e : Fin N)
    (u v t : ℝ) (k : ℕ) :
    bandMass (diagonal u v x) (Real.exp (-t)) 0 N k row e.val ≤
      Real.exp (-t)*(List.map Real.exp (trace (C186AJ.gain u v) 0 (observedPath x row e))).sum := by
  let n := pathLen row e
  let J := (range n).image (pathIdx row e.val)
  let P := observedPath x row e
  have pLen : P.length=n := by simp [P,n,observedPath]
  have sub : bandSites 0 N k row e.val⊆J := by
    intro i hi
    obtain ⟨ib,ord,_⟩ := mem_filter.mp hi
    have im : i<N := by simpa using (mem_Ico.mp ib).2
    have eN := e.isLt
    cases row
    · simp only [lowerEnd,upperEnd,Bool.false_eq_true,ite_false] at ord
      refine mem_image.mpr ⟨i-e.val,mem_range.mpr ?_,?_⟩
      · unfold n pathLen;simp only [Bool.false_eq_true,ite_false];omega
      · unfold pathIdx;simp only [Bool.false_eq_true,ite_false];omega
    · simp only [lowerEnd,upperEnd,ite_true] at ord
      refine mem_image.mpr ⟨e.val-i,mem_range.mpr ?_,?_⟩
      · unfold n pathLen;simp only [ite_true];omega
      · unfold pathIdx;simp only [ite_true];omega
  have inj : Set.InjOn (pathIdx row e.val) (range n : Set ℕ) := by
    intro i hi j hj eq
    have x0 := mem_range.mp hi
    have x1 := mem_range.mp hj
    unfold n pathLen at x0 x1
    cases row <;> simp only [pathIdx,Bool.false_eq_true,ite_false,ite_true] at * <;> omega
  have term (j : ℕ) (hj : j∈range n) :
      sideMass (diagonal u v x) (Real.exp (-t)) row e.val (pathIdx row e.val j)=
        Real.exp (-t)*Real.exp (prefixGain (C186AJ.gain u v) P (j+1)) := by
    have jj := mem_range.mp hj
    have eb := e.isLt
    have bl : j+1≤pathLen row e := by unfold n at jj;omega
    have e0 := path_prefix_sum x row e u v bl
    let S := gainWord u v x
    have sz : S.length=N := by simp [S,gainWord]
    unfold sideMass diagonal
    apply congrArg (fun a=>Real.exp (-t)*a)
    cases row
    · have ib : e.val+j<N := by unfold n pathLen at jj; simp only [Bool.false_eq_true,ite_false] at jj;omega
      have eq := powered_entry S (e.val+j) e.val (by rw [sz]; exact ib) (by omega) 1
      simp only [Real.rpow_one,one_mul] at eq
      simp only [upperEnd,lowerEnd,pathIdx,Bool.false_eq_true,ite_false] at *
      rw [eq,show e.val+j-e.val+1=j+1 by omega, sum_take_drop _ _ _ (by simp only [sz]; omega),e0]
    · have jb : j≤e.val := by unfold n pathLen at jj; simp only [ite_true] at jj;omega
      have eq := powered_entry S e.val (e.val-j) (by rw [sz]; exact eb) (by omega) 1
      simp only [Real.rpow_one,one_mul] at eq
      simp only [upperEnd,lowerEnd,pathIdx,ite_true] at *
      rw [eq,show e.val-(e.val-j)+1=j+1 by omega,sum_take_drop _ _ _ (by simp only [sz]; omega),e0]
      congr 1
      rw [←Finset.sum_range_reflect (fun q=>S[e.val-q]?.getD 0) (j+1)]
      apply sum_congr rfl;intro i hi
      have ip := mem_range.mp hi
      congr 2; omega
  calc
    _ ≤ ∑ i∈J,sideMass (diagonal u v x) (Real.exp (-t)) row e.val i := by
      unfold bandMass
      exact sum_le_sum_of_subset_of_nonneg sub (fun i _ _=>sideMass_nonneg (Real.exp_pos _).le _ _ _ i)
    _ = Real.exp (-t)*∑ j∈range n,Real.exp (prefixGain (C186AJ.gain u v) P (j+1)) := by
      change (∑ i∈(range n).image (pathIdx row e.val),sideMass (diagonal u v x) (Real.exp (-t)) row e.val i) = _
      rw [sum_image inj,mul_sum]
      exact sum_congr rfl term
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      let T := List.map Real.exp (trace (C186AJ.gain u v) 0 P)
      have Tl : T.length=n+1 := by simp [T,trace_length,pLen]
      have eq := sum_take_drop T 0 (n+1) (by rw [Tl,Nat.zero_add])
      rw [List.drop_zero,List.take_of_length_le (by omega : T.length≤n+1)] at eq
      change _≤T.sum
      rw [eq,sum_range_succ']
      have ex : (∑ j∈range n,T[0+(j+1)]?.getD 0)=
          ∑ j∈range n,Real.exp (prefixGain (C186AJ.gain u v) P (j+1)) := by
        apply sum_congr rfl; intro j hj
        have lt : 0+(j+1)<T.length := by rw [Tl];have :=mem_range.mp hj;omega
        rw [List.getElem?_eq_getElem lt]
        simp only [T,List.getElem_map,Option.getD_some,trace_at,zero_add]
      rw [ex]
      apply le_add_of_nonneg_right
      have et : 0+0<T.length := by omega
      rw [List.getElem?_eq_getElem et]
      simp only [T,List.getElem_map,Option.getD_some]
      positivity

/-- The original length-three-bin slice of a (possibly physically padded)
finite word. The label test uses no bit outside this view. -/
def viewEmbedding {N n a : ℕ} (fit : a+n≤N) : Fin n ↪ Fin N :=
  ⟨fun j=>⟨a+j.val,by have := j.isLt; omega⟩,
    fun i j h=>Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))⟩

def view {N n a : ℕ} (fit : a+n≤N) (y : Fin N→Bool) : Fin n→Bool :=
  fun i=>y (viewEmbedding fit i)

theorem view_expect {N n a : ℕ} {γ : ℝ} (fit : a+n≤N)
    (γ0 : 0≤γ) (γ1 : γ≤1) (y : Fin N→Bool) (F : (Fin n→Bool)→ℝ) :
    ex (C186AK.kernel γ y) (fun x=>F (view fit x)) =
      ex (C186AK.kernel γ (view fit y)) F := by
  let E := viewEmbedding fit
  have P : C186AL.push (view fit) (C186AK.kernel γ y)=C186AK.kernel γ (view fit y) := by
    funext x
    change (∑ z,(C186AK.kernel γ y z)*atom (fun j=>z (E j)) x)=_
    have sym (z : Fin N→Bool) :
        atom (fun j=>z (E j)) x=atom x (fun j=>z (E j)) := by
      unfold atom
      by_cases q : x=(fun j=>z (E j))
      · rw [ite_eq_left q,ite_eq_left q.symm]
      · rw [ite_eq_right q,ite_eq_right (Ne.symm q)]
    simp_rw [sym]
    exact embedded_atoms E _ (fun i=>C186AJ.site_law γ0 γ1 (y i)) x
  exact (C186AL.push_ex (view fit) (C186AK.kernel γ y) F).symm.trans
    (congrArg (fun z=>ex z F) P)

private theorem shift_local_band (h : ℕ→ℝ) (E : ℝ) (a n k : ℕ) (row : Bool) (e : Fin n) :
    bandMass h E a n k row (a+e.val)=
    bandMass (fun j=>h (a+j)) E 0 n k row e.val := by
  unfold bandMass bandSites
  simp_rw [Finset.sum_filter]
  rw [←sum_shift_fin a n,←sum_shift_fin 0 n]
  apply Fintype.sum_congr
  intro i
  cases row <;> simp only [span,lowerEnd,upperEnd,sideMass,Bool.false_eq_true,ite_false,
    ite_true,Nat.zero_add,Nat.add_le_add_iff_left,Nat.add_sub_add_left,ent_shift]

/-- Exact relocation of the actual original three-bin event, not a new
event assumed to dominate it. -/
theorem label_view {N : ℕ} (x : Fin N→Bool) (u v E : ℝ) (w : ℕ→ℝ) (b k : ℕ)
    (fit : b*2^k+3*2^k≤N) :
    labelFires (diagonal u v x) E w (b,k) ↔
      ∃ (row : Bool) (e : Fin (3*2^k)),w k <
        bandMass (diagonal u v (view fit x)) E 0 (3*2^k) k row e.val := by
  let a := b*2^k
  let n := 3*2^k
  have eq (row : Bool) (e : Fin n) :
      bandMass (diagonal u v x) E a n k row (a+e.val)=
        bandMass (diagonal u v (view fit x)) E 0 n k row e.val := by
    rw [shift_local_band]
    have he : e.val∈Finset.Ico 0 (0+n) := mem_Ico.mpr ⟨Nat.zero_le _,by simp [e.isLt]⟩
    apply bandMass_eq_on he
    intro j hj
    have jn : j<n := by simpa using (mem_Ico.mp hj).2
    have jN : a+j<N := by change a+n≤N at fit; omega
    rw [diagonal_on_word u v _ jN,diagonal_on_word u v _ jn]
    rfl
  constructor
  · rintro ⟨row,e,he,band⟩
    have lo : a≤e := (mem_Ico.mp he).1
    have up : e<a+n := (mem_Ico.mp he).2
    let f : Fin n := ⟨e-a,by omega⟩
    have eh : a+f.val=e := by dsimp [f]; omega
    exact ⟨row,f,(show w k < bandMass (diagonal u v x) E a n k row e from band).trans_eq
      ((congrArg (bandMass (diagonal u v x) E a n k row) eh.symm).trans (eq row f))⟩
  · rintro ⟨row,e,h⟩
    change ∃ (row : Bool) (q : ℕ),q∈Finset.Ico a (a+n) ∧
      w k < bandMass (diagonal u v x) E a n k row q
    exact ⟨row,a+e.val,mem_Ico.mpr ⟨by omega,by have := e.isLt; omega⟩,h.trans_eq (eq row e).symm⟩

end
end C186Intensity
