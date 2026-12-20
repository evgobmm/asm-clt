module

public import ASMPoint.Vertical
public import ASMPoint.Drag
public import ASMPoint.ProjectedEnergy

/-! Area bound for the displacement of the anchor average under internal moves. -/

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

theorem drag_cost (hr : 2*R ≤ r) (X : Frame W) (Q : Labels W) :
    ∑ u ∈ within X r, drag X.1 R Q u / (net W).len u ≤ insideCost X R r Q := by
  have h (u) (hu : u ∈ within X r) : low X.1 R u ⊆ active X R := by
    have hl := low_subset X.1 R u
    rwa [before_eq hu] at hl
  refine le_trans (b:= ∑ u ∈ within X r, ∑ e ∈ active X R,
    if e ∈ low X.1 R u then (net W).mass e * (Q e-Q (up u e))^2 / (net W).len u
    else 0) ?_ ?_
  · apply le_of_eq
    apply sum_congr rfl
    intro u hu
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (h u hu),drag, sum_div]
  rw [sum_comm]
  apply sum_le_sum
  intro e _
  rw [← sum_filter]
  exact carries_bound hr X Q e

theorem variance_unit (P : Plan) (Q : Labels W) (p : Lattice) (u) :
    mass P (before p u) * variation P p Q u / (net W).len u ≤
    2 * (drag p P.R Q u / (net W).len u) + (8 * P.K ^ 2 / P.m) * damage p P.R u ^ 2 := by
  have hm := mass_pos P (before p u)
  have h := P.pos
  have ht := (net W).len_pos u
  have hle := (mass_ge P (before p u)).trans (le_mul_of_one_le_right hm.le (len_one u))
  refine le_trans (b:= 2 * (drag p P.R Q u / (net W).len u) +
    (8 * P.K ^ 2 / (mass P (before p u)*(net W).len u)) * damage p P.R u ^ 2) ?_ ?_
  · unfold variation
    exact le_of_eq (by field_simp; ring)
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_left (by positivity) h hle) (sq_nonneg _))

def movement (P : Plan) (X : Frame W) (r : ℕ) (Q : Labels W) :=
  ∑ u ∈ within X r, mass P X * variation P X.1 Q u / (net W).len u

def debris (X : Frame W) (R r : ℕ) :=
  ∑ u ∈ within X r, damage X.1 R u ^ 2

theorem movement_bound (hr : 2*P.R ≤ r) (X : Frame W) (Q : Labels W) :
    movement P X r Q ≤
      2 * insideCost X P.R r Q + (8 * P.K ^ 2 / P.m) * debris X P.R r := by
  apply le_trans _ (add_le_add (mul_le_mul_of_nonneg_left (drag_cost hr X Q) (by norm_num : (0:ℝ) ≤ 2)) le_rfl)
  rw [debris,mul_sum,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro u hu
  have hv := variance_unit P Q X.1 u
  rwa [before_eq hu] at hv

end Cell
end AlternatingHeight.Point
