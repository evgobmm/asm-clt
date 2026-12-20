module

public import ASMPoint.Quadrangle
public import ASMPoint.DiagramCost

/-! Restriction of the link matrix to a matching patch. A commuting square extending outside the patch can only contribute through the opposite edge. -/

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

structure Shield (X : Frame W) (r : ℕ) (e : Rises W) : Prop where
  inside : Inside X r e
  near : ∀ u : Rises W, (Edge.Incident e.lo u ∨ Edge.Incident e.hi u) → ¬e.Far u →
    u.support ⊆ Sweep.square X.1 r
  range : ∀ f : Rises W, 0 < bond e f → f.support ⊆ Sweep.square X.1 r

theorem of_budget {A : ℕ} (ha : 0 < A) (he : Core X r e.lo) (hp : p ∈ e.support)
    (hs : Sweep.square p (Edge.budget A e.lo.val p ^ 2) ⊆ Sweep.square X.1 r) :
    Shield X r e := by
  have hi : Edge.Incident e.lo e := .inl rfl
  have hn : ¬e.Far e := fun h => h.disjoint hp hp
  have hy := Edge.near_extent ha hp hi hi hn hi
  refine ⟨⟨he,(core_step (hy.trans hs)).mp he⟩,?_,?_⟩
  · intro u hu hf
    rcases hu with hu|hu
    · exact (Edge.near_extent ha hp hi hi hf hu).trans hs
    exact (Edge.near_extent ha hp hi (.inr rfl) hf hu).trans hs
  exact fun f h => ((Edge.bulk_four W).link_range_side ha hp hi h).trans hs

theorem Shield.control (h : Shield X r e) (hne : e ≠ f)
    (hf : f.support ⊆ Sweep.square X.1 r) (hi : (rates W).update e f i ≠ 0) :
    Enclosed X r i ∨ (Remote e f ∧ ¬ Inside X r f) := by
  have he : (rates W).z i e ≠ 0 := fun a => hi (by simp [Rank.update,a])
  have hg : (rates W).z i f ≠ 0 := fun a => hi (by simp [Rank.update,a])
  rcases alternatives he with ⟨a,b⟩|⟨u,hu|hu⟩
  · rw [Enclosed,←a,←b]
    exact Or.inl h.inside
  · have near (ha : u.support ⊆ Sweep.square X.1 r) : Enclosed X r i := by
      rw [Enclosed,hu.2.1,hu.2.2.1]
      exact ⟨h.inside.1,(core_step ha).mp (by rw [← hu.1]; exact h.inside.2)⟩
    by_cases hn : e.Far u
    · rcases far_first hu hn hg hne with hu'|⟨hR,hg⟩
      · exact Or.inl (near (by rw [hu']; exact hf))
      by_cases hy : Inside X r f
      · rw [Enclosed,hu.2.1,hu.2.2.1,←hg]
        exact Or.inl ⟨h.inside.1,hy.2⟩
      exact Or.inr ⟨hR,hy⟩
    exact Or.inl (near (h.near _ (.inr (.inl hu.1.symm)) hn))
  have near (ha : u.support ⊆ Sweep.square X.1 r) : Enclosed X r i := by
    rw [Enclosed,hu.2.1,hu.2.2.1]
    exact ⟨(core_step ha).mpr (by rw [hu.1]; exact h.inside.1),h.inside.2⟩
  by_cases hn : e.Far u
  · rcases far_last hu hn hg hne with hu'|⟨hR,hg⟩
    · exact Or.inl (near (by rw [hu']; exact hf))
    by_cases hy : Inside X r f
    · rw [Enclosed,hu.2.1,hu.2.2.1,←hg]
      exact Or.inl ⟨hy.1,h.inside.2⟩
    exact Or.inr ⟨hR,hy⟩
  exact Or.inl (near (h.near _ (.inl (.inr hu.1)) hn))

theorem diagram_inside (h : Enclosed X r i) (hf : (rates W).z i f ≠ 0) :
    Inside X r f := by
  obtain ⟨v,hv,_,ha⟩ := (rates W).across_of_ne hf
  have ht : Core X r v := by
    rcases hv with rfl|rfl
    · exact h.left
    exact h.right
  rcases ha with ⟨a,b⟩|⟨a,b⟩ <;> rw [Inside,a,b]
  · exact ⟨h.1,ht⟩
  exact ⟨ht,h.2⟩

theorem Shield.sum_cost (h : Shield X r e) (hne : e ≠ f) (hf : Inside X r f) :
    ∑ i, (rates W).update e f i = ∑ i ∈ smallDiagrams X r, (rates W).update e f i := by
  symm
  apply sum_subset (subset_univ _)
  intro i _ hi
  by_contra hne'
  have hd := (h.control hne hf.support hne').resolve_right (fun g => g.2 hf)
  exact hi (mem_filter.mpr ⟨mem_univ _,hd⟩)

theorem bond_match (h : Match r X Y) (he : Twin X Y e e') (hf : Twin X Y f f')
    (hx : Shield X r e) (hy : Shield Y r e') (ht : Inside X r f) :
    bond e f = bond e' f' := by
  by_cases hn : e = f
  · simp only [bond,Network.link,ite_eq_left hn,ite_eq_left ((he.eq hf).mp hn)]
  have hb := (hx.sum_cost hn ht).trans ((h.cost he hf).trans
    (hy.sum_cost (mt (he.eq hf).mpr hn) (hf.inside.mp ht)).symm)
  rw [bond,bond,Network.link,Network.link,ite_eq_right hn,ite_eq_right (mt (he.eq hf).mpr hn),
    Network.M,Network.M,Rank.incidence,Rank.incidence]
  congr 2
  · simp only [he.hi.eq hf.hi,he.hi.eq hf.lo,he.lo.eq hf.hi,he.lo.eq hf.lo,he.mult,hf.mult]

end Cell
end AlternatingHeight.Point
