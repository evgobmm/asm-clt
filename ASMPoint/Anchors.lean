module

public import ASMPoint.Primitive

/-! The anchors that can be transported through a change of the filling. -/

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
variable {R : ℕ} {u : Rises W} {P : Plan} {A : Ensemble W} {H : Data W}

def before (p : Lattice) (u : Rises W) : Frame W := (p,u.lo)
def after (p : Lattice) (u : Rises W) : Frame W := (p,u.hi)

def low (p : Lattice) (R) (u : Rises W) :=
  (active (before p u) R).filter fun g => ∃ k, Carry u g k

def high (p : Lattice) (R) (u : Rises W) :=
  (active (after p u) R).filter fun g => ∃ k, Carry u k g

def up (u g : Rises W) := if h : ∃ k, Carry u g k then h.choose else g

def down (u g : Rises W) := if h : ∃ k, Carry u k g then h.choose else g

theorem mem_low : e ∈ low p R u ↔ e ∈ active (before p u) R ∧ ∃ k, Carry u e k := mem_filter

theorem mem_high : f ∈ high p R u ↔ f ∈ active (after p u) R ∧ ∃ k, Carry u k f := mem_filter

theorem up_lift (he : e ∈ low p R u) : Carry u e (up u e) := by
  have h := (mem_low.mp he).2
  rw [up,dite_eq_left h]
  exact h.choose_spec

theorem down_lift (hf : f ∈ high p R u) : Carry u (down u f) f := by
  have h := (mem_high.mp hf).2
  rw [down,dite_eq_left h]
  exact h.choose_spec

theorem Carry.active_iff (h : Carry u e f) :
    e ∈ active (before p u) R ↔ f ∈ active (after p u) R := by
  simp only [mem_active,before,after,h.low,h.high,root_eq h.same,h.same]

theorem up_mem (he : e ∈ low p R u) : up u e ∈ high p R u :=
  mem_high.mpr ⟨(up_lift he).active_iff.mp (mem_low.mp he).1,_,up_lift he⟩

theorem down_mem (hf : f ∈ high p R u) : down u f ∈ low p R u :=
  mem_low.mpr ⟨(down_lift hf).active_iff.mpr (mem_high.mp hf).1,_,down_lift hf⟩

theorem anchor_sum (F G : Labels W)
    (h : ∀ g ∈ low p R u, F g = G (up u g)) :
    ∑ e ∈ low p R u, F e = ∑ f ∈ high p R u, G f :=
  sum_nbij' (up u) (down u) (fun _ => up_mem) (fun _ => down_mem)
    (fun _ he => (down_lift (up_mem he)).left (up_lift he))
    (fun _ hf => (up_lift (down_mem hf)).right (down_lift hf)) h

theorem low_subset (p : Lattice) (R : ℕ) (u : Rises W) :
    low p R u ⊆ active (before p u) R := filter_subset ..

theorem high_subset (p : Lattice) (R : ℕ) (u : Rises W) :
    high p R u ⊆ active (after p u) R := filter_subset ..

theorem low_touch (he : e ∈ active (before p u) R \ low p R u) : ¬e.Far u := by
  obtain ⟨ha,hb⟩ := mem_sdiff.mp he
  intro hf
  obtain ⟨g,k,hg⟩ := hf.square (i:=false) (j:=false) ((mem_active.mp ha).1)
  exact hb (mem_low.mpr ⟨ha,g,k,hg⟩)

theorem high_touch (he : e ∈ active (after p u) R \ high p R u) : ¬e.Far u := by
  obtain ⟨ha,hb⟩ := mem_sdiff.mp he
  intro hf
  obtain ⟨g,k,hg⟩ := hf.square (i:=false) (j:=true) ((mem_active.mp ha).1)
  exact hb (mem_high.mpr ⟨ha,g,k,hg.swap_row⟩)

end Cell
end AlternatingHeight.Point
