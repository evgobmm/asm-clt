module

public import ASMPoint.Root

/-! A local view records height differences. It is compatible with recentering and with matching changes of filling. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ASM.Paper.Surface Finset
open scoped Topology Classical BigOperators
namespace AlternatingHeight.Point
open Heat Contour Moves Embed SmoothGrid

namespace Cell

variable {n m l r k : ℕ} {W : ASM n} {V : ASM m} {U : ASM l}
  {X : Frame W} {Y : Frame V} {Z : Frame U}
  {a b c d : States W} {a' b' c' d' : States V} {p q : Lattice}
variable {e f : Rises W} {e' f' : Rises V}

def read (X : Frame W) (p : Lattice) :=
  table X.2.val (X.1+p) - table X.2.val X.1

theorem corner_mem (p : Lattice) (r : ℕ) : lowerCorner p r ∈ Sweep.square p r := by
  simp only [Sweep.mem_square,lowerCorner,abs_le]
  omega

theorem Wide.iff : Wide X r ↔ Sweep.square X.1 (r+1) ⊆ Moves.box n := by
  refine ⟨fun h p hp => ?_, fits_block⟩
  have he := add_sub_cancel (lowerCorner X.1 (r+1)) p
  have hm := h (p-lowerCorner X.1 (r+1)) (box_iff.mpr (corner_box.mp (by rwa [he])))
  rwa [he] at hm

theorem Wide.add (h : Wide X r) (hp : p ∈ Sweep.square 0 (r+1)) : X.1+p ∈ Moves.box n :=
  Wide.iff.mp h (by simpa [Sweep.mem_square] using hp)

theorem translate_corner (p q i : Lattice) (r : ℕ) :
    lowerCorner p r + i - p = lowerCorner q r + i - q := by
  ext <;> simp only [lowerCorner,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub] <;> ring

theorem tile_read_at (X : Frame W) (hp : p ∈ Sweep.square 0 r) :
    read X p = (localTile X r).valAt (X.1+p-lowerCorner X.1 r) -
      (localTile X r).valAt (X.1-lowerCorner X.1 r) := by
  have ht : X.1+p ∈ Sweep.square X.1 r := by simpa [Sweep.mem_square] using hp
  have h₁ := box_iff.mpr (corner_box.mp (show lowerCorner X.1 r +
      (X.1+p-lowerCorner X.1 r) ∈ Sweep.square X.1 r by rwa [add_sub_cancel]))
  have h₂ := box_iff.mpr (corner_box.mp (show lowerCorner X.1 r +
      (X.1-lowerCorner X.1 r) ∈ Sweep.square X.1 r by rw [add_sub_cancel]; exact square_center ..))
  rw [localTile,restrict_read _ _ h₁,restrict_read _ _ h₂,add_sub_cancel,add_sub_cancel,read]
  ring

theorem read_eq (h : localTile X r = localTile Y r) (hp : p ∈ Sweep.square 0 r) :
    read X p = read Y p := by
  have eq (u v t : Lattice) : u+t-lowerCorner u r = v+t-lowerCorner v r := by
    ext <;> simp only [lowerCorner,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub] <;> ring
  have h₀ := eq X.1 Y.1 0
  rw [add_zero,add_zero] at h₀
  rw [tile_read_at X hp,tile_read_at Y hp,h,eq X.1 Y.1 p,h₀]

theorem tile_of_read (h : ∀ p ∈ Sweep.square 0 r, read X p = read Y p) :
    localTile X r = localTile Y r := by
  have aux (t) (ht : lowerCorner X.1 r + t ∈ Sweep.square X.1 r) :
      read X (lowerCorner X.1 r+t-X.1) = read Y (lowerCorner Y.1 r+t-Y.1) := by
    rw [translate_corner Y.1 X.1]
    exact h _ (by simpa [Sweep.mem_square] using ht)
  have ha := aux 0 (by rw [add_zero]; exact corner_mem ..)
  apply ASM.Paper.Surface.Patch.ext_val
  intro t ht
  have hb := aux t (corner_box.mpr ht)
  simp only [read,add_sub_cancel,add_zero] at ha hb
  rw [localTile,localTile,restrict_read _ _ (box_iff.mpr ht),restrict_read _ _ (box_iff.mpr ht)]
  omega

theorem Match.focus (h : Match r X Y) (hp : p ∈ Sweep.square 0 k) (hk : k+l ≤ r) :
    Match l (Cell.focus X p) (Cell.focus Y p) := by
  have sub {s : Lattice} (hs : s ∈ Sweep.square 0 (l+1)) :
      p+s ∈ Sweep.square 0 (r+1) := by
    simp only [Sweep.mem_square,abs_le,Prod.fst_zero,Prod.snd_zero,
      Prod.fst_add,Prod.snd_add] at hp hs ⊢
    omega
  have wide {n : ℕ} {W : ASM n} (X : Frame W) (hx : Wide X r) : Wide (Cell.focus X p) l := by
    apply Wide.iff.mpr
    intro t ht
    refine Wide.iff.mp hx ?_
    exact subdomain (p:=X.1+p) (X:=X) (by simpa [Sweep.mem_square] using hp)
      (k:=l+1) (by omega) ht
  refine ⟨wide _ h.left,wide _ h.right,tile_of_read ?_⟩
  intro t ht
  have ha := read_eq h.eq (sub ht)
  have hb := read_eq h.eq (square_sub 0 (show k ≤ r+1 by omega) hp)
  simp only [read,Cell.focus,add_assoc] at ha hb ⊢
  omega

theorem Match.reset (h : Match r X Y) (ha : Copy X Y a a') :
    Match r (Cell.reset X a) (Cell.reset Y a') := by
  refine ⟨h.left,h.right,tile_of_read ?_⟩
  intro t ht
  have aux (p) (hp : p ∈ Sweep.square 0 (r+1)) :=
    show diff X a p = diff Y a' p from congrFun ha p
  have h₁ := aux t ht
  have h₂ := aux 0 (square_center ..)
  rw [diff,diff,ite_eq_left (h.left.add ht),ite_eq_left (h.right.add ht)] at h₁
  rw [diff,diff,ite_eq_left (h.left.add (square_center ..)),
    ite_eq_left (h.right.add (square_center ..)),add_zero,add_zero] at h₂
  have hb := read_eq h.eq ht
  simp only [read,Cell.reset] at hb ⊢
  omega

end Cell
end AlternatingHeight.Point
