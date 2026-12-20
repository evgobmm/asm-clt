module

public import ASMPoint.Inner

/-! Opposite rows of a commuting square. The local and full weights agree for these links as soon as all four endpoints are in the patch. -/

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

variable {u k₁ g : Rises W} {j : Bool}

def Carry (u e f : Rises W) := ∃ k, Edge.Square e u f k false false

theorem Carry.low (h : Carry u e f) : e.lo = u.lo := h.choose_spec.common
theorem Carry.high (h : Carry u e f) : f.lo = u.hi := Eq.symm h.choose_spec.col
theorem Carry.same (h : Carry u e f) : e.support = f.support := h.choose_spec.horiz.support
theorem Carry.remote (h : Carry u e f) : Remote e f := ⟨u,h.choose,false,h.choose_spec⟩
theorem Carry.left (h : Carry u e f) (k : Carry u g f) : e = g :=
  Edge.eq_of_support (j:=false) (h.low.trans k.low.symm) (h.same.trans k.same.symm)
theorem Carry.right (h : Carry u e f) (k : Carry u e g) : f = g :=
  Edge.eq_of_support (j:=false) (h.high.trans k.high.symm) (h.same.symm.trans k.same)
theorem Carry.edge (h : Carry u e f) (k : Carry g e f) : u = g :=
  Edge.ext (h.low.symm.trans k.low) (h.high.symm.trans k.high)

theorem Carry.rate (h : Carry u e f) :
    bond e f = (net W).mass e * (net W).mult u / (net W).len u :=
  h.choose_spec.link (rates W)

theorem Carry.diamond (h : Carry u e f) : ChainDiamond e.lo e.hi f.hi f.lo :=
  h.choose_spec.diamond

theorem down_or_up : Remote e f ↔ (∃ u, Carry u e f) ∨ (∃ u, Carry u f e) := by
  constructor
  · rintro ⟨u,k,j,h⟩
    cases j
    · exact Or.inl ⟨u,k,h⟩
    exact Or.inr ⟨u,k,h.swap_row⟩
  rintro (⟨_,hu⟩|⟨_,hu⟩)
  · exact hu.remote
  exact hu.remote.symm

theorem Carry.form (h : Carry u e f) {i : Diagram (States W)}
    (hi : (rates W).update e f i ≠ 0) : i.x = e.lo ∧ i.y = f.hi := by
  have ht := (rates W).parallel_has h.diamond.2.1.1.1 h.diamond.1.2.1.ne hi
  exact ⟨ht.1,ht.2.1⟩

theorem Remote.inner (h : Remote e f) (he : Inside X r e) (hf : Inside X r f) :
    innerLink X r e f = bond e f := by
  have hw : ∑ i, (rates W).update e f i = ∑ i ∈ smallDiagrams X r, (rates W).update e f i := by
    symm
    apply sum_subset (subset_univ _)
    intro i _ hi
    by_contra hg
    apply hi
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rcases down_or_up.mp h with ⟨u,hu⟩|⟨u,hu⟩
    · have hh := hu.form hg
      rw [Enclosed,hh.1,hh.2]
      exact ⟨he.1,hf.2⟩
    have h' : (rates W).update f e i ≠ 0 := by rw [Rank.update,mul_right_comm]; exact hg
    have hh := hu.form h'
    rw [Enclosed,hh.1,hh.2]
    exact ⟨hf.1,he.2⟩
  by_cases hn : e = f
  · rw [innerLink,ite_eq_left hn,bond,Network.link,ite_eq_left hn]
  rw [innerLink,ite_eq_right hn,←hw]
  have hh := bond_nn e f
  rw [bond,Network.link,ite_eq_right hn] at hh ⊢
  exact max_eq_right hh

theorem mass_copy (h : e.support = f.support) : (net W).mass e = (net W).mass f := by
  have hl : (net W).len e = (net W).len f := by rw [(Edge.bulk_four W).len,(Edge.bulk_four W).len,h]
  have hm : (net W).mult e = (net W).mult f := by
    change (if (net W).len e ≤ 1 then 2 else 1 : ℝ) = (if (net W).len f ≤ 1 then 2 else 1)
    rw [hl]
  rw [Network.mass,Network.mass,hl,hm]

end Cell
end AlternatingHeight.Point
