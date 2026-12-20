module

public import ASMPoint.SubConditional

/-! Sublinear growth in conditional first moment, uniformly in the fixed tile radius. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ASM.Paper.Surface Finset
open scoped Topology Classical BigOperators
namespace AlternatingHeight.Point.Cell.Sublinear
open Heat Contour Moves Embed SmoothGrid Green

variable {W : Background} {ω : Ultrafilter ℕ} {z : Plane} {k : ℕ}
  {α : Fin k → Weights} {Q : Fin k → Field W} {ε : ℝ}

theorem travel (hω : (ω : Filter ℕ) ≤ atTop) (hc : Cluster ω z α Q)
    (hm : Balanced ω α Q) (he : 0 < ε) :
    ∃ C > (0:ℝ), ∀ (t : Lattice) (D r : ℕ), ∀ᶠ n in (ω : Filter ℕ),
      (mixture W α D n).law (fun X =>
        |(mixture W α D n).conditional r X (offsetRead α Q t n)|) ≤ ε * rad t + C := by
  obtain ⟨K,hK,hu⟩ := current_growth hω hc hm ε he
  refine ⟨K+1,by positivity,fun t D r => ?_⟩
  let F := vote α D r (offsetRead α Q t)
  have hf : UnitTest F := vote_unit ..
  have hu' : currents ω α Q t F < ε * rad t + (K+1) :=
    ((le_abs_self _).trans (hu t _ hf)).trans_lt (by rw [← add_assoc]; exact lt_add_one _)
  have h₁ := (current_limit hω hc t hf.2.bdd).eventually_le_const hu'
  have h₂ := mixture_full (fun i => (hc i).weight) W D
  filter_upwards [h₁,h₂.filter_mono hω] with n hn hi
  rw [vote_pair,law_response hi]
  exact hn

end AlternatingHeight.Point.Cell.Sublinear
