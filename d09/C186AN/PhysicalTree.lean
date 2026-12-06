module
public import C186AN.CommonMarks
public import C186AM.ActualRoot

@[expose] public section


/-! Literal consecutive middle markers of the original covering top cell.
Every middle child is an actual half-open cell and its leaves are exactly
the actual bottom starts in that cell. -/
noncomputable section
open Classical Finset C186AM
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
namespace C186AN

variable {H D S : ℕ} {z : StripWord H} {l r : Strip H}

theorem mem_inside {x : Strip H} :
    x∈insideStarts D z l r ↔ l.val≤x.val ∧ x.val<r.val ∧ marker (H/D) (z x)=true := by
  simp [insideStarts]

def nextSet (D : ℕ) (z : StripWord H) (x r : Strip H) :=
  univ.filter (fun j=>x.val<j.val ∧ j.val≤r.val ∧ marker (H/D) (z j)=true)

theorem nextSet_nonempty {x : Strip H} (xr : x.val<r.val) (hr : marker (H/D) (z r)=true) :
    (nextSet D z x r).Nonempty :=
  ⟨r,mem_filter.mpr ⟨mem_univ _,xr,le_rfl,hr⟩⟩

def nextMiddle (z : StripWord H) (D : ℕ) (x r : Strip H)
    (xr : x.val<r.val) (hr : marker (H/D) (z r)=true) : Strip H :=
  (nextSet D z x r).min' (nextSet_nonempty xr hr)

theorem next_middle_spec {x : Strip H} (xr : x.val<r.val) (hr : marker (H/D) (z r)=true) :
    let y:=nextMiddle z D x r xr hr
    x.val<y.val ∧ y.val≤r.val ∧ marker (H/D) (z y)=true ∧
      ∀ j : Strip H,x.val<j.val→j.val<y.val→marker (H/D) (z j)=false := by
  intro y
  have mem : y∈nextSet D z x r := Finset.min'_mem _ _
  obtain ⟨xy,yr,byy⟩ := (mem_filter.mp mem).2
  refine ⟨xy,yr,byy,?_⟩
  intro j xj jy
  by_contra nh
  have jm : j∈nextSet D z x r := mem_filter.mpr ⟨mem_univ _,xj,jy.le.trans yr,by simpa using nh⟩
  have v : y.val≤j.val := Finset.min'_le _ _ jm
  omega

theorem next_middle_le {x j : Strip H} (xr : x.val<r.val) (hr : marker (H/D) (z r)=true)
    (xj : x.val<j.val) (jr : j.val≤r.val) (mj : marker (H/D) (z j)=true) :
    (nextMiddle z D x r xr hr).val≤j.val :=
  Finset.min'_le _ _ (show j∈nextSet D z x r from mem_filter.mpr ⟨mem_univ _,xj,jr,mj⟩)

def childRight (z : StripWord H) (D : ℕ) (l r : Strip H)
    (hr : marker (H/D) (z r)=true) (x : ↥(insideStarts D z l r)) : Strip H :=
  nextMiddle z D x.val r (mem_inside.mp x.property).2.1 hr

theorem child_spec (hr : marker (H/D) (z r)=true) (x : ↥(insideStarts D z l r)) :
    let y:=childRight z D l r hr x
    x.val.val<y.val ∧ y.val≤r.val ∧ marker (H/D) (z y)=true ∧
      ∀ j : Strip H,x.val.val<j.val→j.val<y.val→marker (H/D) (z j)=false :=
  next_middle_spec (mem_inside.mp x.property).2.1 hr

theorem child_right_le {hr : marker (H/D) (z r)=true}
    {x y : ↥(insideStarts D z l r)} (hxy : x.val.val<y.val.val) :
    (childRight z D l r hr x).val≤y.val.val :=
  next_middle_le (mem_inside.mp x.property).2.1 hr hxy
    (mem_inside.mp y.property).2.1.le (mem_inside.mp y.property).2.2

theorem actual_children_partition (hl : marker (H/D) (z l)=true)
    (hr : marker (H/D) (z r)=true) {j : Strip H} (lj : l.val≤j.val) (jr : j.val<r.val) :
    ∃! x : ↥(insideStarts D z l r), x.val.val≤j.val ∧ j.val<(childRight z D l r hr x).val := by
  let f := (insideStarts D z l r).filter (fun y=>y.val≤j.val)
  have lf : l∈f := mem_filter.mpr ⟨mem_inside.mpr ⟨le_rfl,lj.trans_lt jr,hl⟩,lj⟩
  let x := f.max' ⟨l,lf⟩
  have hx : x∈f := max'_mem _ _
  have xx : x∈insideStarts D z l r := (mem_filter.mp hx).1
  have xj := (mem_filter.mp hx).2
  let a : ↥(insideStarts D z l r) := ⟨x,xx⟩
  have jt : j.val<(childRight z D l r hr a).val := by
    by_contra hn
    have ys := child_spec hr a
    let y:=childRight z D l r hr a
    have yf : y∈f := mem_filter.mpr ⟨mem_inside.mpr
      ⟨(mem_inside.mp xx).1.trans ys.1.le,(le_of_not_gt hn).trans_lt jr,ys.2.2.1⟩,le_of_not_gt hn⟩
    have yx : y.val≤x.val := le_max' _ _ yf
    have xy : x.val<y.val := ys.1
    omega
  refine ⟨a,⟨xj,jt⟩,?_⟩
  intro y hy
  have yx : y.val.val≤x.val := le_max' _ _ (mem_filter.mpr ⟨y.property,hy.1⟩)
  by_cases e:y.val.val=x.val
  · exact Subtype.ext (Fin.ext e)
  · have ltx : y.val.val<a.val.val := by dsimp [a];omega
    have v := child_right_le (hr:=hr) ltx
    exact (not_lt_of_ge (v.trans xj) hy.2).elim

theorem child_leaf_nonempty (nest : H/D≤H/S) (hr : marker (H/D) (z r)=true)
    (x : ↥(insideStarts D z l r)) :
    (insideStarts S z x.val (childRight z D l r hr x)).Nonempty :=
  ⟨x.val,mem_inside.mpr ⟨le_rfl,(child_spec hr x).1,
      marker_nested nest _ (mem_inside.mp x.property).2.2⟩⟩

theorem actual_bottom_partition (hl : marker (H/D) (z l)=true)
    (hr : marker (H/D) (z r)=true) {j : Strip H} (hj : j∈insideStarts S z l r) :
    ∃! x : ↥(insideStarts D z l r), j∈insideStarts S z x.val (childRight z D l r hr x) := by
  obtain ⟨lj,jr,mj⟩ := mem_inside.mp hj
  obtain ⟨x,hx,hu⟩ := actual_children_partition hl hr lj jr
  refine ⟨x,mem_inside.mpr ⟨hx.1,hx.2,mj⟩,?_⟩
  intro y hy
  exact hu y ⟨(mem_inside.mp hy).1,(mem_inside.mp hy).2.1⟩

end C186AN
