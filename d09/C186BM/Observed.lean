module
public import C186BM.BoundaryPaint
public import C186BM.SelectedChange

@[expose] public section


/-! Pointwise containment for the actual painted symbols on either
common side. A true split update must reach the observed site,
and the right correction is the single raw boundary code per world. -/
namespace C186BM
open MeasureTheory C186AR C186AS C186BH C186BJ C186BK C186BL
open scoped Classical C186AR C186AS C186BF C186BG C186BH
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

abbrev AllRoots (C : Config D) (u : Geometry) : Prop :=
  ∀ x,∃ l r,rootAt C u x=some (l,r)

theorem native_all_roots_ae (C : Config D) : ∀ᵐ u ∂uniformLine,AllRoots C u := by
  filter_upwards [native_all_cells_finite (fun _ : Unit=>C.rates (Fin.last D))
    (fun _=>C.topPositive)] with u H x
  obtain ⟨l,r,h⟩:=H () x
  exact ⟨l,r,cellAt_some.mpr h⟩

def splitUpdateReaches (C : Config D) (w : CommonWorld C) (h y : ℤ) : Prop :=
  ∃ (s l r : ℤ) (b : rootAt C w.1 s=some (l,r)) (j : ℕ),
    j<D ∧ nativeChangedAt C b w.2.1 j ∧
    rootAt (prefixConfig C (cutLevel C b j)) w.1 h=some (cutBounds C b j) ∧
    (cutBounds C b j).1≤y ∧ y<(cutBounds C b j).2

private theorem own_bracket (C : Config D) {u : Geometry} {x l r : ℤ}
    (b : rootAt C u x=some (l,r)) (j : ℕ) :
    brackets (marker (C.rates (cutLevel C b j)) u) x (cutBounds C b j).1 (cutBounds C b j).2 :=
  cellAt_some.mp (native_cut_is_actual_cell C b j).2

private theorem owner_reaches_all_ancestors (C : Config D) {u : Geometry} {s l r y : ℤ}
    (b : rootAt C u s=some (l,r)) (q : latest C.width (bottomMark C u) y=some s) (j : ℕ) :
    (cutBounds C b j).1≤y ∧ y<(cutBounds C b j).2 := by
  let c := cutBounds C b D
  have C0 : rootAt (prefixConfig C (0 : Fin (D+1))) u s=some (c.1,c.2) :=
    terminal_bottom_cell C b
  have ⟨_,B,_⟩:=native_latest_start_covers_observed_cell C u q C0
  have bottom : brackets (bottomMark C u) y s c.2 := cellAt_some.mp B
  have E := own_bracket C b j
  refine ⟨E.1.trans bottom.1,?_⟩
  by_contra! Y
  have mark : bottomMark C u (cutBounds C b j).2=true :=
    marker_shared_nested (C.descending 0 (cutLevel C b j) (Fin.zero_le _)) _ _ E.2.2.2.1
  have no := bottom.2.2.2.2 _ E.2.1 (Y.trans_lt bottom.2.1)
  rw [mark] at no
  contradiction

private theorem reaches_of_known_update (C : Config D) (w : CommonWorld C) {h y s l r : ℤ}
    (q : latest C.width (bottomMark C w.1) y=some s) (b : rootAt C w.1 s=some (l,r))
    (A : ∃ j<D,nativeChangedAt C b w.2.1 j ∧
      rootAt (prefixConfig C (cutLevel C b j)) w.1 h=some (cutBounds C b j)) :
    splitUpdateReaches C w h y := by
  obtain ⟨j,jD,c,z⟩:=A
  exact ⟨s,l,r,b,j,jD,c,z,owner_reaches_all_ancestors C b q j⟩

private theorem changed_owner_left_of_future_reaches (C : Config D) (w : CommonWorld C)
    {h y s l r : ℤ} (q : latest C.width (bottomMark C w.1) y=some s)
    (b : rootAt C w.1 s=some (l,r)) (sh : s≤h) (hy : h<y) {j : ℕ}
    (jD : j<D) (c : nativeChangedAt C b w.2.1 j) : splitUpdateReaches C w h y := by
  have E := own_bracket C b j
  have F := owner_reaches_all_ancestors C b q j
  have H : rootAt (prefixConfig C (cutLevel C b j)) w.1 h=some (cutBounds C b j) :=
    cellAt_some.mpr ⟨E.1.trans sh,hy.trans F.2,E.2.2.1,E.2.2.2.1,E.2.2.2.2⟩
  exact ⟨s,l,r,b,j,jD,c,H,F⟩

private theorem actual_diff_at_same_owner (C : Config D) (w v : CommonWorld C) {y s : ℤ}
    (q : latest C.width (bottomMark C w.1) y=some s)
    (Q : latest C.width (bottomMark C v.1) y=some s)
    (t : w.2.2 s=v.2.2 s) (diff : renderCommon C w y≠renderCommon C v y) :
    anchoredFlag C w.1 (replayRootField C w.2.1) s≠anchoredFlag C v.1 (replayRootField C v.2.1) s := by
  intro eq
  apply diff
  unfold renderCommon renderSparse paintZ
  change (match latest C.width (bottomMark C w.1) y with
    | none=>_ | some i=>_) = (match latest C.width (bottomMark C v.1) y with
    | none=>_ | some i=>_)
  rw [q,Q]
  simp only [codeAt,payloadAt,eq,t]

private theorem same_owner_shared_update (C : Config D) (w v : CommonWorld C) {h y s : ℤ}
    (q : latest C.width (bottomMark C w.1) y=some s)
    (Q : latest C.width (bottomMark C v.1) y=some s)
    {l r L R : ℤ} (b : rootAt C w.1 s=some (l,r)) (B : rootAt C v.1 s=some (L,R))
    (left : Bool) (hs : onSide left h s)
    (geom : ∀ i,onSide left h i → w.1 i=v.1 i)
    (tape : ∀ a : PhysicalNode D,onSide left h a.2 → w.2.1 a=v.2.1 a)
    (shared : ∃ j≤D,onSide left h (cutBounds C b j).1 ∧ onSide left h (cutBounds C b j).2)
    (diff : anchoredFlag C w.1 (replayRootField C w.2.1) s≠anchoredFlag C v.1 (replayRootField C v.2.1) s) :
    splitUpdateReaches C w h y ∨ splitUpdateReaches C v h y :=
  (shared_side_mismatch_forces_split_update C b B left h w.2.1 v.2.1 hs geom tape shared diff).imp
    (reaches_of_known_update C w q b) (reaches_of_known_update C v Q B)

/-- The actual left marked mismatch entails an actual positive split
update reaching the observation. This includes the case where the
far wall of both terminal leaves is not shared. -/
theorem observed_left_mismatch_split (C : Config D) (w v : CommonWorld C) {h y : ℤ}
    (yh : y≤h) (goodw : AllRoots C w.1) (goodv : AllRoots C v.1)
    (geom : ∀ i,i≤h → w.1 i=v.1 i)
    (tape : ∀ a : PhysicalNode D,a.2≤h → w.2.1 a=v.2.1 a)
    (leaf : ∀ i,i≤h → w.2.2 i=v.2.2 i)
    (diff : renderCommon C w y≠renderCommon C v y) :
    splitUpdateReaches C w h y ∨ splitUpdateReaches C v h y := by
  have E : liveStarts C.width (bottomMark C w.1) y=liveStarts C.width (bottomMark C v.1) y := by
    ext s
    simp only [liveStarts,Finset.mem_filter]
    constructor <;> rintro ⟨hs,hm⟩ <;> refine ⟨hs,?_⟩
    · simpa only [bottomMark,marker,geom s ((mem_sleeve.mp hs).1.trans yh)] using hm
    · simpa only [bottomMark,marker,geom s ((mem_sleeve.mp hs).1.trans yh)] using hm
  have Z : latest C.width (bottomMark C w.1) y=latest C.width (bottomMark C v.1) y := by
    unfold latest
    rw [E]
  cases q : latest C.width (bottomMark C w.1) y with
  | none=>
    have Q := Z.symm.trans q
    exfalso
    apply diff
    unfold renderCommon renderSparse paintZ
    change (match latest C.width (bottomMark C w.1) y with
      | none=>_ | some i=>_) = (match latest C.width (bottomMark C v.1) y with
      | none=>_ | some i=>_)
    rw [q,Q]
  | some s=>
    have Q := Z.symm.trans q
    have sh := (mem_sleeve.mp (latest_spec q).1).1.trans yh
    obtain ⟨l,r,b⟩:=goodw s
    obtain ⟨L,R,B⟩:=goodv s
    have ff := actual_diff_at_same_owner C w v q Q (leaf s sh) diff
    by_cases A : ∃ j≤D,(cutBounds C b j).2≤h
    · obtain ⟨j,jD,J⟩:=A
      exact same_owner_shared_update C w v q Q b B true sh geom tape
        ⟨j,jD,(own_bracket C b j).1.trans sh,J⟩ ff
    by_cases Z : ∃ j≤D,(cutBounds C B j).2≤h
    · obtain ⟨j,jD,J⟩:=Z
      exact (same_owner_shared_update C v w Q q B b true sh
        (fun i hi=>(geom i hi).symm) (fun i hi=>(tape i hi).symm)
        ⟨j,jD,(own_bracket C B j).1.trans sh,J⟩ (Ne.symm ff)).symm
    have terminal := shared_left_terminal_flags C b B w.2.1 v.2.1 sh geom tape
    rcases native_flag_mismatch_forces_ancestor_change C b B w.2.1 v.2.1 D D terminal ff with
      ⟨j,jD,Cj⟩ | ⟨j,jD,Cj⟩
    · exact Or.inl (reaches_of_known_update C w q b ⟨j,jD,Cj,
        native_crossing_cut_is_split_cell C b j h (Or.inl ⟨sh,lt_of_not_ge (fun H=>A ⟨j,jD.le,H⟩)⟩)⟩)
    · exact Or.inr (reaches_of_known_update C v Q B ⟨j,jD,Cj,
        native_crossing_cut_is_split_cell C B j h (Or.inl ⟨sh,lt_of_not_ge (fun H=>Z ⟨j,jD.le,H⟩)⟩)⟩)

/-- For actual right paint the only alternatives are a positive
split-cell change reaching the observation or the one width-gated
raw boundary code per world. This is deterministic containment,
not yet the measured sum over levels. -/
theorem observed_right_mismatch_split_or_raw (C : Config D) (w v : CommonWorld C) {h y : ℤ}
    (hy : h<y) (goodw : AllRoots C w.1) (goodv : AllRoots C v.1)
    (geom : ∀ i,h < i → w.1 i=v.1 i)
    (tape : ∀ j : PhysicalNode D,h<j.2 → w.2.1 j=v.2.1 j)
    (leaf : ∀ i,h < i → w.2.2 i=v.2.2 i)
    (diff : renderCommon C w y≠renderCommon C v y) :
    (splitUpdateReaches C w h y ∨ splitUpdateReaches C v h y) ∨
      (y<h+(C.width:ℤ) ∧ (rawBoundaryCode C h w ∨ rawBoundaryCode C h v)) := by
  have caseRight (p P : CommonWorld C)
      (G : ∀ i,h < i → p.1 i=P.1 i) (T : ∀ j : PhysicalNode D,h<j.2 → p.2.1 j=P.2.1 j)
      (L : ∀ i,h < i → p.2.2 i=P.2.2 i) (gp : AllRoots C p.1) (gP : AllRoots C P.1)
      (D' : renderCommon C p y≠renderCommon C P y) (s : ℤ) (hs : h<s)
      (q : latest C.width (bottomMark C p.1) y=some s) :
      splitUpdateReaches C p h y ∨ splitUpdateReaches C P h y := by
    have Q := right_latest_agrees C G q hs
    obtain ⟨l,r,b⟩:=gp s
    obtain ⟨l',r',B⟩:=gP s
    let a := cutBounds C b D
    have base : rootAt (prefixConfig C (0 : Fin (D+1))) p.1 s=some (a.1,a.2) :=
      terminal_bottom_cell C b
    have A := (native_latest_start_covers_observed_cell C p.1 q base).1
    have al : h<a.1 := A.symm ▸ hs
    have ar := al.trans ((own_bracket C b D).1.trans_lt (own_bracket C b D).2.1)
    exact same_owner_shared_update C p P q Q b B false hs G T ⟨D,le_rfl,al,ar⟩
      (actual_diff_at_same_owner C p P q Q (L s hs) D')
  by_cases e : ∃ s,latest C.width (bottomMark C w.1) y=some s ∧ h<s
  · obtain ⟨s,q,hs⟩:=e
    exact Or.inl (caseRight w v geom tape leaf goodw goodv diff s hs q)
  by_cases E : ∃ s,latest C.width (bottomMark C v.1) y=some s ∧ h<s
  · obtain ⟨s,q,hs⟩:=E
    exact Or.inl (caseRight v w (fun i a=>(geom i a).symm) (fun i a=>(tape i a).symm)
      (fun i a=>(leaf i a).symm) goodv goodw (Ne.symm diff) s hs q).symm
  by_cases B : splitUpdateReaches C w h y ∨ splitUpdateReaches C v h y
  · exact Or.inl B
  have raw (p : CommonWorld C) (Gp : AllRoots C p.1)
      (no : ¬∃ s,latest C.width (bottomMark C p.1) y=some s ∧ h<s)
      (noUpd : ¬splitUpdateReaches C p h y) : renderCommon C p y=renderRaw C p y := by
    cases q : latest C.width (bottomMark C p.1) y with
    | none=>
      unfold renderCommon renderSparse renderRaw paintZ
      change (match latest C.width (bottomMark C p.1) y with
        | none=>_ | some i=>_) = (match latest C.width (bottomMark C p.1) y with
        | none=>_ | some i=>_)
      rw [q]
    | some s=>
      have sh : s≤h := le_of_not_gt (fun H=>no ⟨s,q,H⟩)
      obtain ⟨l,r,b⟩:=Gp s
      exact native_paint_eq_raw_at_quiet_owner C p q b
        (fun j jD c=>noUpd (changed_owner_left_of_future_reaches C p q b sh hy jD c))
  have r₁ := raw w goodw e (fun h=>B (Or.inl h))
  have r₂ := raw v goodv E (fun h=>B (Or.inr h))
  exact Or.inr (raw_paint_shared_right_boundary C w v hy geom tape leaf
    (by rw [←r₁,←r₂];exact diff))

end
end C186BM
