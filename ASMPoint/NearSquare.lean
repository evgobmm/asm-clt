module

public import ASMPoint.NearTruncate

/-! The common-center row energy splits into the projected energy and the cost of transporting the base filling. -/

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
variable {ω : Ultrafilter ℕ} {B : Background} {z : Plane} {D : ℕ}
  {α : Fin k → Green.Weights} {Q : Fin k → Field B}
variable {L j : ℕ} {κ Λ : ℝ}
open Green
namespace Near
open Charges Sublinear
variable {d₀ a₀ : ℕ}

def atSite (P : Plan) (A : Ensemble W) (r : ℕ) (H : Data W) (p : Lattice) (e : Rises W) :=
  primitive P A r H (p,e.lo) e

theorem atSite_bound (P : Plan) (A : Ensemble W) (r : ℕ) (H : Data W) (p : Lattice)
    (e : Rises W) : |atSite P A r H p e| ≤ P.K := label_le ..

def row (a₀ d₀ : ℕ) (P : Plan) (A : Ensemble W) (r : ℕ) (H : Data W) (p : Lattice)
    (e : Rises W) :=
  ∑ f, kept a₀ d₀ e f * (atSite P A r H p e - atSite P A r H p f)^2

theorem row_bound (ha : 0 < a₀) (d₀ : ℕ) (P : Plan) (A : Ensemble W)
    (r : ℕ) (H : Data W) (p : Lattice) (e : Rises W) :
    |row a₀ d₀ P A r H p e| ≤ ceilingMass d₀ * (2*P.K)^2 := by
  unfold row
  refine (abs_sum_le_sum_abs ..).trans (le_trans ?_
    (mul_le_mul_of_nonneg_right (kept_limit ha d₀ e) (sq_nonneg _)))
  rw [sum_mul]
  apply sum_le_sum
  intro f _
  rw [abs_of_nonneg (mul_nonneg (kept_nn ..) (sq_nonneg _))]
  apply mul_le_mul_of_nonneg_left _ (kept_nn ..)
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub ..).trans
    ((add_le_add (atSite_bound ..) (atSite_bound ..)).trans_eq (two_mul _).symm)) _

theorem proj_row (ha : 0 < a₀) (he : e ∈ active X R)
    (hL : R + d₀^2 ≤ r) (q : Labels W) :
    ∑ f, kept a₀ d₀ e f * (q e - q f)^2 ≤
      ∑ f ∈ room X r, innerLink X r e f * (q e - q f)^2 := by
  have h (f : Rises W) (_ : f ∈ univ) (hn : f ∉ room X r) :
      kept a₀ d₀ e f * (q e - q f)^2 = 0 := by
    by_cases ht : kept a₀ d₀ e f = 0
    · rw [ht,zero_mul]
    exact (hn (mem_room.mpr (kept_inner ha he hL ht).1)).elim
  rw [← sum_subset (subset_univ (room X r)) h]
  apply sum_le_sum
  intro f _
  by_cases ht : kept a₀ d₀ e f = 0
  · rw [ht,zero_mul]
    exact mul_nonneg (inner_nonneg ..) (sq_nonneg _)
  exact le_of_eq (congrArg (· * _) (kept_inner ha he hL ht).2)

theorem split_row (ha : 0 < a₀) (he : e ∈ active X P.R)
    (hL : P.R + d₀^2 ≤ r) (A : Ensemble W) (H : Data W) :
    row a₀ d₀ P A r H X.1 e ≤
      2 * (∑ f ∈ room X r, innerLink X r e f *
        (A.project r H X e - A.project r H X f)^2) +
      2 * (∑ f, kept a₀ d₀ e f *
        (centerData P A r H X f - primitive P A r H X f)^2) := by
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left
    (proj_row ha he hL (A.project r H X)) (by norm_num : (0:ℝ) ≤ 2)) le_rfl)
  rw [mul_sum,mul_sum,←sum_add_distrib]
  apply sum_le_sum
  intro f _
  have hh : (X.1,e.lo) = X := Prod.ext rfl (mem_active.mp he).1
  have h : atSite P A r H X.1 e = primitive P A r H X e := by rw [atSite,hh]
  have hx : (primitive P A r H X e - primitive P A r H X f)^2 ≤
      (A.project r H X e - A.project r H X f)^2 :=
    sq_le_sq.mpr (sweep_lip ..)
  rw [h]
  change _ * (primitive P A r H X e - centerData P A r H X f)^2 ≤ _
  have hg : (primitive P A r H X e - centerData P A r H X f)^2 ≤
      2*(A.project r H X e - A.project r H X f)^2 +
      2*(centerData P A r H X f - primitive P A r H X f)^2 := by
    linarith only [hx,sq_nonneg (primitive P A r H X e + centerData P A r H X f -
      2 * primitive P A r H X f)]
  exact (mul_le_mul_of_nonneg_left hg (kept_nn ..)).trans_eq (by ring)

end Near

end Cell
end AlternatingHeight.Point
