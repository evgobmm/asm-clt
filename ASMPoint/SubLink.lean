module

public import ASMPoint.SubLinkBound

/-! Support and uniform size bounds of a fixed test on internal links. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ASM.Paper.Surface Finset
open scoped Topology Classical BigOperators
namespace AlternatingHeight.Point.Cell.Sublinear
open Heat Contour Moves Embed SmoothGrid Green

variable {n L R r : ℕ} {V : ASM n} {X : Frame V} {e f : Rises V}

def FitsPair (L : ℕ) (e f : Rises V) := #e.support ≤ L ∧ Inside (origin e) L f

def capacity (L : ℕ) (e f : Rises V) :=
  if FitsPair L e f then innerLink (origin e) L e f else 0

theorem capacity_nn (L : ℕ) (e f : Rises V) : 0 ≤ capacity L e f := by
  unfold capacity
  split
  · exact inner_nonneg ..
  exact le_rfl

theorem link_formula (L : ℕ) (h : Lattice) (b : Labels V) (e f : Rises V) :
    finiteLink L h b e f = capacity L e f * testDiff h b e f := by
  by_cases hp : FitsPair L e f
  · rw [capacity,ite_eq_left hp]
    unfold FitsPair at hp
    rw [finiteLink,ite_eq_left hp]
  rw [capacity,ite_eq_right hp,zero_mul]
  unfold FitsPair at hp
  rw [finiteLink,ite_eq_right hp]

theorem short_inside (he : #e.support ≤ L) : Inside (origin e) L e :=
  starts (k:=0) rfl (square_center ..) (by omega)

theorem pair_of_capacity (h : 0 < capacity L e f) : FitsPair L e f := by
  by_contra hn
  rw [capacity,ite_eq_right hn] at h
  exact (lt_irrefl _ h)

theorem pair_of_link {h : Lattice} {b : Labels V} (hb : finiteLink L h b e f ≠ 0) :
    FitsPair L e f := by
  rw [link_formula] at hb
  exact pair_of_capacity (lt_of_le_of_ne (capacity_nn ..) (left_ne_zero_of_mul hb).symm)

theorem capacity_bound (L : ℕ) (e f : Rises V) : capacity L e f ≤ linkSize L := by
  unfold capacity
  split
  · next hg => exact inner_bound (short_inside hg.1) hg.2
  exact (linkSize_pos L).le

theorem capacity_le (L : ℕ) (e f : Rises V) : capacity L e f ≤ bond e f := by
  unfold capacity
  split
  · next hg => exact inner_le (short_inside hg.1) hg.2
  exact bond_nn ..

theorem FitsPair.root_mem (h : FitsPair L e f) : root f ∈ Sweep.square (root e) L :=
  h.2.support (rooted f)

theorem FitsPair.limit (h : FitsPair L e f) : #f.support ≤ (2*L+1)^2 := by
  have ht := card_le_card h.2.support
  rw [Triangle.card_square] at ht
  exact ht

theorem FitsPair.see (h : FitsPair L e f) (he : e ∈ active X R) (hl : R+L ≤ r) :
    Inside X r f := by
  have h₁ := (mem_active.mp he).1
  have h₂ := (mem_active.mp he).2.1
  have hs : Sweep.square (origin e).1 L ⊆ Sweep.square X.1 r :=
    fun _ hy => subdomain h₂ hl hy
  have hs' (a : States V) (ha : Core (origin e) L a) : Core X r a := by
    intro p hp hm
    have hi := ha p hp (mt (@hs p) hm)
    simpa only [origin,h₁] using hi
  exact ⟨hs' _ h.2.1,hs' _ h.2.2⟩

theorem link_support (L : ℕ) (h : Lattice) (b : Labels V) {e f : Rises V}
    (hf : f ∉ room (origin e) L) : finiteLink L h b e f = 0 :=
  not_ne_iff.mp fun hg => hf (mem_room.mpr (pair_of_link hg).2)

end AlternatingHeight.Point.Cell.Sublinear
