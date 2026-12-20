module

public import ASMPoint.Diamonds

/-! When two successive rises commute, the only four edges visible in the diagram are the sides of that square. -/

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
  {i j : Diagram (States W)} {i' j' : Diagram (States V)}

variable {u g k t : Rises W}

abbrev bond (e f : Rises W) := (net W).link (rates W).z (rates W).coeff e f

theorem bond_nn (e f : Rises W) : 0 ≤ bond e f := (rates W).link_nonneg _ _

theorem bond_swap (e f : Rises W) : bond e f = bond f e := Network.link_symm ..

theorem at_step (hs : i.Step e u) (hsq : Edge.Square e k g u false false)
    (hf : (rates W).z i f ≠ 0) : f = e ∨ f = u ∨ f = k ∨ f = g := by
  have hx : e.lo = k.lo := hsq.common
  have hy : g.hi = u.hi := hsq.endpt
  have hw : k.hi = g.lo := hsq.col
  have hd := hsq.diamond
  rw [hy] at hd
  have hb : ChainPartner e.lo e.hi u.hi g.lo := Or.inr hd
  have ha : Across e.lo e.hi u.hi f ∨ Across e.lo g.lo u.hi f := by
    have ht : Across i.x i.v i.y f ∨ Across i.x i.w i.y f :=
      ((rates W).z_trichotomy i f).elim (fun a => Or.inl a.1)
        (fun a => Or.inr (a.resolve_right hf).1)
    rcases hs with ⟨_,h1,h2,h3|h3⟩
    · have hc := i.valid
      rw [h1,h2,h3] at hc
      rw [h1,h2,h3,hc.unique hb] at ht
      exact ht
    have hc := i.reverse (by rw [h3,h1]; exact e.lt.ne.symm)
    rw [h1,h2,h3] at hc
    rw [h1,h2,h3,hc.unique hb] at ht
    exact ht.symm
  rcases ha with (⟨a,b⟩|⟨a,b⟩)|(⟨a,b⟩|⟨a,b⟩)
  · exact Or.inl (Edge.ext a b)
  · exact Or.inr (Or.inl (Edge.ext (a.trans hs.1) b))
  · exact Or.inr (Or.inr (Or.inl (Edge.ext (a.trans hx) (b.trans hw.symm))))
  exact Or.inr (Or.inr (Or.inr (Edge.ext a (b.trans hy.symm))))

def Remote (e f : Rises W) : Prop :=
  ∃ (u k : Rises W) (j : Bool), Edge.Square e u f k false j

theorem Remote.symm (h : Remote e f) : Remote f e := by
  obtain ⟨u,k,j,h⟩ := h
  exact ⟨u,k,!j,h.swap_row⟩

theorem Remote.support (h : Remote e f) : e.support = f.support := by
  obtain ⟨u,k,j,h⟩ := h
  exact h.horiz.support

theorem far_first (hs : i.Step e u) (hu : e.Far u)
    (hf : (rates W).z i f ≠ 0) (hne : e ≠ f) :
    u.support = f.support ∨
      (Remote e f ∧ f.hi = u.hi) := by
  obtain ⟨g,k,h⟩ := hu.square (i:=true) (j:=false) hs.1
  have sq : Edge.Square e k g u false false := h.swap_col
  rcases at_step hs sq hf with h|h|h|h
  · exact (hne h.symm).elim
  · exact Or.inl (congrArg Edge.support h.symm)
  · exact Or.inl (sq.vert.support.symm.trans (congrArg Edge.support h.symm))
  subst f
  exact Or.inr ⟨⟨k,u,false,sq⟩,sq.endpt⟩

theorem far_last (hs : i.Step u e) (hu : e.Far u)
    (hf : (rates W).z i f ≠ 0) (hne : e ≠ f) :
    u.support = f.support ∨
      (Remote e f ∧ f.lo = u.lo) := by
  obtain ⟨g,k,h⟩ := hu.symm.square (i:=true) (j:=false) hs.1
  have sq : Edge.Square u k g e false false := h.swap_col
  rcases at_step hs sq hf with h|h|h|h
  · exact Or.inl (congrArg Edge.support h.symm)
  · exact (hne h.symm).elim
  · subst f
    exact Or.inr ⟨⟨u,g,true,sq.transpose.swap_row⟩,Eq.symm sq.common⟩
  exact Or.inl (sq.horiz.support.trans (congrArg Edge.support h.symm))

theorem alternatives (he : (rates W).z i e ≠ 0) :
    (e.lo = i.x ∧ e.hi = i.y) ∨ ∃ u, i.Step e u ∨ i.Step u e := by
  have via {v} (hv : i.v = v ∨ i.w = v) (a : ChainPath i.x v i.y)
      (b : Across i.x v i.y e) : ∃ u, i.Step e u ∨ i.Step u e := by
    rcases b with ⟨g,h⟩|⟨g,h⟩
    · exact ⟨Edge.mk a.2,Or.inl ⟨h,g.symm,rfl,h.symm ▸ hv⟩⟩
    exact ⟨Edge.mk a.1,Or.inr ⟨g.symm,rfl,h.symm,hv⟩⟩
  rcases (rates W).z_trichotomy i e with ⟨h,_⟩|⟨h,_⟩|h
  · exact Or.inr (via (Or.inl rfl) i.path h)
  · rcases i.other with ⟨g,_⟩|a
    · rw [g] at h
      rcases h with ⟨g,h⟩|h
      · exact (e.lt.ne (g.trans h.symm)).elim
      exact Or.inl h
    exact Or.inr (via (Or.inr rfl) a h)
  exact (he h).elim

end Cell
end AlternatingHeight.Point
