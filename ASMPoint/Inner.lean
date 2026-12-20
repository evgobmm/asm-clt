module

public import ASMPoint.Reroot

/-! Restrict the quadratic corrections to the observed tile. The off-diagonal conductances can only decrease under this restriction. -/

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

def innerLink (X : Frame W) (r : ℕ) (e f : Rises W) :=
  if e = f then 0 else max 0 (- ((∑ x, (net W).inc x e * (net W).inc x f) +
    ∑ i ∈ smallDiagrams X r, (rates W).update e f i))

theorem inner_nonneg (X : Frame W) (r) (e f : Rises W) : 0 ≤ innerLink X r e f := by
  unfold innerLink
  split
  · exact le_rfl
  exact le_max_left ..

theorem inner_match (h : Match r X Y) (he : Twin X Y e e') (hf : Twin X Y f f') :
    innerLink X r e f = innerLink Y r e' f' := by
  have hb := h.cost he hf
  simp only [innerLink,he.eq hf,hb]
  rw [show net W = (rates W).graph from rfl,show net V = (rates V).graph from rfl,
    Rank.incidence,Rank.incidence]
  simp only [he.hi.eq hf.hi,he.hi.eq hf.lo,he.lo.eq hf.hi,he.lo.eq hf.lo,he.mult,hf.mult]

theorem inner_le (he : Inside X r e) (hf : Inside X r f) :
    innerLink X r e f ≤ bond e f := by
  by_cases hn : e = f
  · rw [innerLink,ite_eq_left hn]; exact bond_nn ..
  rw [innerLink,ite_eq_right hn]
  refine max_le (bond_nn ..) ?_
  rw [bond,Network.link,ite_eq_right hn,Network.M]
  apply neg_le_neg
  apply add_le_add le_rfl
  refine sum_le_sum_of_subset_of_nonpos (subset_univ _) ?_
  intro i _ hi
  change (rates W).update e f i ≤ 0
  by_contra! hp
  apply hi
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  rcases (rates W).step_of_pos hn hp with h|h
  · rw [Enclosed,h.2.1,h.2.2.1]
    exact ⟨he.1,hf.2⟩
  rw [Enclosed,h.2.1,h.2.2.1]
  exact ⟨hf.1,he.2⟩

theorem Shield.inner (he : Shield X r e) (hf : Inside X r f) :
    innerLink X r e f = bond e f := by
  by_cases hn : e = f
  · rw [innerLink,ite_eq_left hn,bond,Network.link,ite_eq_left hn]
  rw [innerLink,ite_eq_right hn,←he.sum_cost hn hf]
  have hh := bond_nn e f
  rw [bond,Network.link,ite_eq_right hn] at hh ⊢
  exact max_eq_right hh

end Cell
end AlternatingHeight.Point
