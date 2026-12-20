module

public import ASMPoint.WeightedLaw

/-! Changing a finite pattern inside a square with prescribed exterior. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ASM.Paper.Surface Finset
open scoped Topology Classical BigOperators
namespace AlternatingHeight.Point
open Heat Contour Moves Embed SmoothGrid

namespace Cell

abbrev Frame {n : ℕ} (W : ASM n) := Lattice × States W

variable {n m l r k : ℕ} {W : ASM n} {V : ASM m} {U : ASM l}
  {X : Frame W} {Y : Frame V} {Z : Frame U}
  {a b c d : States W} {a' b' c' d' : States V} {p q : Lattice}

def Wide (X : Frame W) (r : ℕ) :=
  Fits n (2*(r+1)) (lowerCorner X.1 (r+1))

def localTile (X : Frame W) (r : ℕ) :=
  Embed.restrict (2*r) (lowerCorner X.1 r) X.2.val

structure Match (r : ℕ) (X : Frame W) (Y : Frame V) : Prop where
  left : Wide X r
  right : Wide Y r
  eq : localTile X (r+1) = localTile Y (r+1)

def Core (X : Frame W) (r : ℕ) (a : States W) :=
  Fixed (Sweep.square X.1 r) X.2.val a.val

def diff (X : Frame W) (a : States W) (p : Lattice) : ℤ :=
  if X.1+p ∈ Moves.box n then table a.val (X.1+p) - table X.2.val (X.1+p) else 0

def Copy (X : Frame W) (Y : Frame V) (a : States W) (b : States V) :=
  diff X a = diff Y b

theorem region_eq (p : Lattice) (r : ℕ) :
    region (2*(r+1)) (lowerCorner p (r+1)) = Sweep.square p r := by
  ext q
  simp only [mem_region,Moves.interior,lowerCorner,Prod.fst_sub,Prod.snd_sub,
    Sweep.mem_square,abs_le]
  omega

theorem Wide.sites (h : Wide X r) : Sweep.square X.1 r ⊆ Moves.sites n := by
  rw [← region_eq]
  exact h.region_subset

theorem core_origin (X : Frame W) (r : ℕ) : Core X r X.2 := Fixed.refl _ _

theorem diff_self (X : Frame W) : diff X X.2 = 0 := by
  ext p
  simp [diff]

theorem diff_le : diff X a ≤ diff X b ↔ a ≤ b := by
  constructor
  · intro h
    apply Board.le_iff.mpr
    intro p hp
    have := h (p-X.1)
    simp only [diff,add_sub_cancel,ite_eq_left hp] at this
    omega
  · intro h p
    unfold diff
    split
    · exact sub_le_sub (Board.le_iff.mp h _ ‹_›) le_rfl
    exact le_rfl

theorem diff_inj (h : diff X a = diff X b) : a = b :=
  le_antisymm (diff_le.mp h.le) (diff_le.mp h.ge)

theorem core_iff : Core X r a ↔ ∀ p ∉ Sweep.square 0 r, diff X a p = 0 := by
  constructor
  · intro h p hp
    unfold diff
    split
    · exact sub_eq_zero.mpr (h _ ‹_› (by simpa [Sweep.mem_square] using hp)).symm
    rfl
  intro h p hp hs
  have hh := h (p-X.1) (by simpa [Sweep.mem_square] using hs)
  simp only [diff,add_sub_cancel,ite_eq_left hp] at hh
  omega

theorem Match.symm (h : Match r X Y) : Match r Y X :=
  ⟨h.right,h.left,h.eq.symm⟩

theorem Match.trans (h : Match r X Y) (g : Match r Y Z) : Match r X Z :=
  ⟨h.left,g.right,h.eq.trans g.eq⟩

theorem Copy.origin (X : Frame W) (Y : Frame V) : Copy X Y X.2 Y.2 :=
  (diff_self X).trans (diff_self Y).symm

theorem Copy.le (h : Copy X Y a a') (g : Copy X Y b b') : a ≤ b ↔ a' ≤ b' := by
  rw [← diff_le (X:=X),← diff_le (X:=Y),show diff X a = _ from h,show diff X b = _ from g]

theorem Copy.eq (h : Copy X Y a a') (g : Copy X Y b b') : a = b ↔ a' = b' := by
  rw [le_antisymm_iff,h.le g,g.le h,le_antisymm_iff]

theorem Copy.core (h : Copy X Y a a') : Core X r a ↔ Core Y r a' := by
  rw [core_iff,core_iff,show diff X a = _ from h]

end Cell
end AlternatingHeight.Point
