module
public import C186AL.PacketTree
public import Mathlib.FieldTheory.Finite.GaloisField

@[expose] public section


/-! Realize the dyadic §05 affine choices in the actual field of order
2^k. No "exists compatible pairwise law" interface is substituted. -/
noncomputable section
namespace C186AL
open Classical Finset
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

def dyadicNode (k s m len : ℕ) (k0 : 0<k) (sk : s≤k) (enough : m+1≤2^k) :
    NodeData (1/(2:ℝ)^s) m := by
  letI : Fact (Nat.Prime 2) := ⟨by decide⟩
  let K := GaloisField 2 k
  letI : Fintype K := Fintype.ofFinite K
  have hc : Fintype.card K=2^k := by
    rw [Fintype.card_eq_nat_card]
    exact GaloisField.card 2 k k0.ne'
  let e : K ≃ Fin (2^k) := Fintype.equivFinOfCardEq hc
  have sz : 2^(k-s)≤(2:ℕ)^k := Nat.pow_le_pow_right (by decide) (Nat.sub_le ..)
  let sel := (Finset.univ : Finset (Fin (2^(k-s)))).map ((Fin.castLEEmb sz).trans e.symm.toEmbedding)
  refine ⟨K,inferInstance,inferInstance,sel,(Fin.castLEEmb enough).trans e.symm.toEmbedding,len,?_⟩
  change flagRate sel=_
  unfold flagRate
  simp only [sel,card_map,card_univ,Fintype.card_fin,hc,Nat.cast_pow,Nat.cast_ofNat]
  have eq : (2:ℝ)^(k-s)*(2:ℝ)^s=(2:ℝ)^k := by rw [←pow_add,Nat.sub_add_cancel sk]
  apply (div_eq_div_iff (by positivity) (by positivity)).mpr
  simpa using eq

theorem dyadic_node_size (k s m len : ℕ) (k0 : 0<k) (sk : s≤k) (enough : m+1≤2^k) :
    @Fintype.card (dyadicNode k s m len k0 sk enough).K (dyadicNode k s m len k0 sk enough).finite=2^k := by
  letI : Fact (Nat.Prime 2) := ⟨by decide⟩
  change @Fintype.card (GaloisField 2 k) (Fintype.ofFinite _) = 2^k
  rw [Fintype.card_eq_nat_card]
  exact GaloisField.card 2 k k0.ne'

theorem dyadic_node_length (k s m len : ℕ) (k0 : 0<k) (sk : s≤k) (enough : m+1≤2^k) :
    (dyadicNode k s m len k0 sk enough).length=len := rfl

end C186AL
