module

public import ASMPoint.SubLinkRow
public import ASMPoint.SubCentered

/-! A finite link and its local test are preserved when both endpoints are copied to a matching window. The comparison is made at the actual rise roots. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ASM.Paper.Surface Finset
open scoped Topology Classical BigOperators
namespace AlternatingHeight.Point.Cell.Sublinear
open Heat Contour Moves Embed SmoothGrid Green

variable {n L R r : ℕ} {V : ASM n} {X Y : Frame V}
  {e e' f f' : Rises V} {W : Background} {b : Field W}

theorem rooted_match (h : Match r X Y) (he : Twin X Y e e')
    (hp : root e ∈ Sweep.square X.1 R) (hl : R + L ≤ r) :
    Match L (origin e) (origin e') := by
  have h₁ : root e - X.1 ∈ Sweep.square 0 R := by simpa [radius] using hp
  have h₂ := (h.reset he.lo).focus h₁ hl
  have hh : Y.1 + (root e - X.1) = root e' := by rw [he.offset,add_sub_cancel]
  simpa only [focus,reset,add_sub_cancel,hh,origin] using h₂

theorem rooted_twin (he : Twin X Y e e') (hf : Twin X Y f f') :
    Twin (origin e) (origin e') f f' := by
  have h₂ := (hf.reset_base he.lo).focus_base (root e - X.1)
  have hh : Y.1 + (root e - X.1) = root e' := by rw [he.offset,add_sub_cancel]
  simpa only [focus,reset,add_sub_cancel,hh,origin] using h₂

theorem fits_pair_iff (he : Twin X Y e e') (hf : Twin X Y f f') :
    FitsPair L e f ↔ FitsPair L e' f' := by
  rw [FitsPair,FitsPair,he.length,(rooted_twin he hf).inside]

theorem capacity_match (h : Match r X Y) (he : Twin X Y e e') (hf : Twin X Y f f')
    (hp : root e ∈ Sweep.square X.1 R) (hl : R+L ≤ r) :
    capacity L e f = capacity L e' f' := by
  by_cases hh : FitsPair L e f
  · rw [capacity,capacity,ite_eq_left hh,ite_eq_left ((fits_pair_iff he hf).mp hh)]
    exact inner_match (rooted_match h he hp hl) (rooted_twin he he) (rooted_twin he hf)
  rw [capacity_zero hh,capacity_zero (mt (fits_pair_iff he hf).mpr hh)]

theorem co_difference (h : Lattice) (he : Twin X Y e e') (hf : Twin X Y f f') :
    co h (root e) - co h (root f) = co h (root e') - co h (root f') := by
  have eq : root e - root f = root e' - root f' := by
    rw [← sub_sub_sub_cancel_right (root e) (root f) X.1,he.offset,hf.offset,
      sub_sub_sub_cancel_right]
  have hi (a b : Lattice) : co h (a-b) = co h a - co h b := by
    simp only [co,Prod.fst_sub,Prod.snd_sub,Int.cast_sub]
    ring
  rw [← hi,← hi,eq]

theorem finite_test_match (L : ℕ) (h : Lattice) (hb : Cell.Local b) :
    ∃ d : ℕ, ∀ (n r R : ℕ), R + L + d ≤ r →
      ∀ (X Y : Frame (W n)), Match r X Y →
      ∀ (e f e' f' : Rises (W n)), e ∈ active X R →
      Twin X Y e e' → Twin X Y f f' →
      finiteLink L h (b n) e f = finiteLink L h (b n) e' f' := by
  obtain ⟨d,_,_,hh⟩ := hb
  refine ⟨d,fun n r R hr X Y hm e f e' f' ha he hf => ?_⟩
  have hp := (mem_active.mp ha).2.1
  have ht := capacity_match hm he hf hp (L:=L) (by omega)
  rw [link_formula,link_formula,← ht]
  by_cases hp' : FitsPair L e f
  · have hy : root f ∈ Sweep.square X.1 (R+L) := subdomain hp le_rfl hp'.root_mem
    have hc := (hh n).2.2
    rw [testDiff,testDiff,co_difference h he hf,
      hc e e' (rooted_match hm he hp (by omega)) (rooted_twin he he),
      hc f f' (rooted_match hm hf hy hr) (rooted_twin hf hf)]
  rw [capacity_zero hp',zero_mul,zero_mul]

end AlternatingHeight.Point.Cell.Sublinear
