module
public import C186Pivot.ForcingHull
public import C186Pivot.BlockEnergy
import Mathlib.Data.Nat.Find

@[expose] public section

/-! Least failed prefixes yield distinct disjoint forcing words; the
same scan establishes strict energy on the zero-input pivot subspace. -/
noncomputable section
namespace C186Pivot
open Classical Finset C186B C186L U8V
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

def keepOutput (L : List Witness) (y : ℕ→ℝ) (i : ℕ) : ℝ :=
  if i∈L.map Witness.pivot then 0 else y i

structure Scan (h : ℕ→ℝ) (t : ℝ) (w : ℕ→ℝ) (N a n : ℕ) where
  witness : List Witness
  valid : ∀ c∈witness,WitnessValid h t w N c
  bounds : ∀ c∈witness,a ≤ c.lo ∧ c.last < a+n ∧ a ≤ c.pivot ∧ c.pivot < a+n
  chron : witness.Pairwise (fun c d=>c.last < d.lo ∧ c.pivot < d.pivot)
  energy : ∀ x : ℕ→ℝ,(0 < a → x (a-1)=0) → (∀ c∈witness,x c.pivot=0) →
    4*t^2*energyRange a n x ≤ energyRange a n (keepOutput witness (out h x))

/-- Construct the actual left-to-right greedy scan. Bad-prefix minima
are taken before testing any suffix. Deleting a pivot means putting
zero at its input coordinate and ignoring exactly its output row. -/
theorem greedy_scan_exists (h : ℕ→ℝ) (hh : ∀ i,h i≠0) {t : ℝ} (t0 : 0 < t)
    (w : ℕ→ℝ) (N : ℕ) (budget : admissibleWeights N w) (n : ℕ) :
    ∀ a,n ≤ N → Nonempty (Scan h t w N a n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro a hn
    by_cases ok : safe h t w N a n
    · refine ⟨⟨[],by simp,by simp,.nil,?_⟩⟩
      intro x bnd _
      have E := safe_block_energy hh t0 hn budget ok x bnd
      have id : keepOutput [] (out h x)=out h x := by funext i; simp [keepOutput]
      rwa [id]
    · let p := fun m=>¬safe h t w N a m
      have root : ∃ m,p m := ⟨n,ok⟩
      let k := Nat.find root
      have fx : p k := Nat.find_spec root
      have knr : k ≤ n := Nat.find_min' root ok
      have kp : 0 < k := by
        by_contra! no
        have e : k=0 := by omega
        exact fx (e.symm ▸ safe_empty h t w N a)
      let s := k-1
      let q := n-k
      have sk : s+1=k := by omega
      have aa : a+s+1=a+k := by omega
      have nn : s+1+q=n := by omega
      have sf : safe h t w N a s :=
        not_not.mp (Nat.find_min root (show s < k by omega))
      obtain ⟨c,cv,ca,cf,cp⟩ := failed_prefix_witness t0.le budget fx
      have pv : c.pivot=a+s := by omega
      obtain ⟨R⟩ := ih q (by omega) (a+k) (by omega)
      refine ⟨⟨c::R.witness,?_,?_,?_,?_⟩⟩
      · intro d hd
        rcases List.mem_cons.mp hd with rfl|hm
        · exact cv
        · exact R.valid d hm
      · intro d hd
        rcases List.mem_cons.mp hd with rfl|hm
        · exact ⟨ca,cf.trans_le (by omega),by omega,by omega⟩
        · obtain ⟨a₁,a₂,p₁,p₂⟩ := R.bounds d hm
          exact ⟨by omega,by omega,by omega,by omega⟩
      · apply List.pairwise_cons.mpr
        refine ⟨?_,R.chron⟩
        intro d hd
        have D := R.bounds d hd
        exact ⟨cf.trans_le D.1,by omega⟩
      · intro x bound zx
        have zero : x (a+s)=0 := by rw [←pv]; exact zx c (by simp)
        have zr : ∀ d∈R.witness,x d.pivot=0 := fun d hd=>zx d (List.mem_cons_of_mem c hd)
        have E₁ := safe_block_energy hh t0 (show s ≤ N by omega) budget sf x bound
        have E₂ := R.energy x (fun _=>by rw [show a+k-1=a+s by omega,zero]) zr
        let y := keepOutput (c::R.witness) (out h x)
        have keepLeft : energyRange a s y=energyRange a s (out h x) := by
          apply energyRange_eq
          intro i il ir
          unfold y keepOutput
          apply ite_eq_right
          simp only [List.map_cons,List.mem_cons,not_or]
          constructor
          · omega
          · intro im
            obtain ⟨d,hd,ed⟩ := List.mem_map.mp im
            have D := R.bounds d hd
            omega
        have keepRight : energyRange (a+k) q y=energyRange (a+k) q
            (keepOutput R.witness (out h x)) := by
          apply energyRange_eq
          intro i il _
          unfold y keepOutput
          simp only [List.map_cons,List.mem_cons,show i≠c.pivot by omega,false_or]
        have keepZero : y (a+s)=0 := by simp [y,keepOutput,pv]
        have xSplit := energyRange_split a s q x
        have ySplit := energyRange_split a s q y
        rw [nn,aa,zero,zero_pow (by decide),add_zero] at xSplit
        rw [nn,aa,keepLeft,keepRight,keepZero,zero_pow (by decide),add_zero] at ySplit
        change 4*t^2*energyRange a n x ≤ energyRange a n y
        rw [xSplit,ySplit,mul_add]
        exact add_le_add E₁ E₂

end C186Pivot
