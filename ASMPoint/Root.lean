module

public import ASMPoint.RowMass

/-! A translation-equivariant choice of the marked site. The estimates on the source term are independent of that choice. -/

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

def root (e : Rises W) := (exists_min_image e.support toLex (card_pos.mp e.support_pos)).choose

theorem rooted (e : Rises W) : root e ∈ e.support :=
  (exists_min_image e.support toLex (card_pos.mp e.support_pos)).choose_spec.1

theorem root_site (e : Rises W) : root e ∈ sites n := e.support_site (rooted e)

theorem root_le (h : p ∈ e.support) : toLex (root e) ≤ toLex p :=
  (exists_min_image e.support toLex (card_pos.mp e.support_pos)).choose_spec.2 _ h

theorem root_eq (h : e.support = f.support) : root e = root f := by
  have eq : toLex (root e) = toLex (root f) := le_antisymm
    (root_le (by rw [h]; exact rooted f)) (root_le (by rw [←h]; exact rooted e))
  exact congrArg ofLex eq

theorem Remote.root (h : Remote e f) : Cell.root e = Cell.root f := root_eq h.support

theorem Twin.offset_le (h : Twin X Y e e') :
    toLex (root e - X.1) ≤ toLex (root e' - Y.1) := by
  have hh := root_le ((h.mem (root e' - Y.1)).mpr (by rw [add_sub_cancel]; exact rooted e'))
  simp only [Prod.Lex.toLex_le_toLex,Prod.fst_add,Prod.snd_add,
    Prod.fst_sub,Prod.snd_sub] at hh ⊢
  omega

theorem Twin.offset (h : Twin X Y e e') : root e - X.1 = root e' - Y.1 :=
  congrArg ofLex (le_antisymm h.offset_le h.symm.offset_le)

def origin (e : Rises W) : Frame W := (root e,e.lo)

def focus (X : Frame W) (d : Lattice) : Frame W := (X.1+d,X.2)

def reset (X : Frame W) (a : States W) : Frame W := (X.1,a)

theorem diff_reset (X : Frame W) (a b : States W) :
    diff (reset X a) b = diff X b - diff X a := by
  ext p
  simp only [diff,reset,Pi.sub_apply]
  by_cases h : X.1+p ∈ Moves.box n <;> simp [h]

theorem diff_focus (X : Frame W) (t : Lattice) (a : States W) (p : Lattice) :
    diff (focus X t) a p = diff X a (t+p) := by simp [diff,focus,add_assoc]

theorem Copy.reset_base (ha : Copy X Y a a') (hb : Copy X Y b b') :
    Copy (reset X a) (reset Y a') b b' := by
  rw [Copy,diff_reset,diff_reset,show diff X b = _ from hb,show diff X a = _ from ha]

theorem Copy.focus_base (ha : Copy X Y a a') (t : Lattice) :
    Copy (focus X t) (focus Y t) a a' := by
  funext p
  rw [diff_focus,diff_focus,show diff X a = _ from ha]

theorem Twin.reset_base (h : Twin X Y e e') (ha : Copy X Y a a') :
    Twin (reset X a) (reset Y a') e e' :=
  ⟨ha.reset_base h.lo,ha.reset_base h.hi⟩

theorem Twin.focus_base (h : Twin X Y e e') (t : Lattice) :
    Twin (focus X t) (focus Y t) e e' :=
  ⟨h.lo.focus_base t,h.hi.focus_base t⟩

theorem subdomain (hp : p ∈ Sweep.square X.1 r) (hk : r+k ≤ l)
    (hq : q ∈ Sweep.square p k) : q ∈ Sweep.square X.1 l := by
  simp only [Sweep.mem_square,abs_le] at hp hq ⊢
  omega

theorem support_small (hp : root e ∈ Sweep.square X.1 k) (hl : k+#e.support ≤ r) :
    e.support ⊆ Sweep.square X.1 r :=
  fun _ hq => subdomain hp hl (Edge.small_diam (rooted e) hq).mem

theorem starts (he : e.lo = X.2) (hp : root e ∈ Sweep.square X.1 k) (hl : k+#e.support ≤ r) :
    Inside X r e := by
  have ha : Core X r e.lo := by rw [he]; exact core_origin _ _
  exact ⟨ha,(core_step (support_small hp hl)).mp ha⟩

end Cell
end AlternatingHeight.Point
