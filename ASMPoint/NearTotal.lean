module

public import ASMPoint.NearBoundary
public import ASMPoint.NearLimit
public import ASMPoint.NearEnergy

/-! The short-range energy bound after averaging the displaced local gradients. -/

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

theorem boundary_total (ha : 0 < a₀) (hd : Cut d₀ P.R) (ht : Tuned P κ)
    (A : Ensemble W) (r : ℕ) (H : Data W) (e : Rises W) :
    (∑ f, nearby e f * (dbox P A r H e - dbox P A r H f)^2) ≤
      2 * (𝔼 t ∈ Sweep.square 0 P.R, localRow a₀ d₀ P A r H t e) +
      1048576 * Charges.budget a₀ e ^ 196 := by
  have hm : (∑ f, nearby e f) * (2048 * Charges.budget a₀ e ^ 160) ≤
      1048576 * Charges.budget a₀ e ^ 196 := by
    apply le_trans (mul_le_mul_of_nonneg_right (nearby_le ha e) (by positivity))
    rw [show (196:ℕ) = 36 + 160 from rfl, pow_add]
    exact le_of_eq (by ring)
  refine le_trans ?_ (add_le_add le_rfl hm)
  rw [sum_mul]
  by_cases he : Edge.budget a₀ e.lo.val (root e) ≤ d₀
  · have he' : #e.support ≤ P.R :=
      ((Nat.cast_le (α:=ℝ)).mp (size_le ha e)).trans (he.trans
        (by simpa only [pow_one] using hd.pow_le (i:=1) (by decide)))
    simp only [localRow,ite_eq_left he',row,kept,ite_eq_left he,expect_sum_comm,
      mul_sum,← sum_add_distrib]
    refine sum_le_sum fun f _ => ?_
    by_cases hf : nearby e f = 0
    · simp [hf]
    rw [← mul_expect, mul_left_comm (2:ℝ),← mul_add]
    exact mul_le_mul_of_nonneg_left (within_cut ha hd ht A r H he hf) (nearby_nn ..)
  refine le_add_of_nonneg_of_le (mul_nonneg (by norm_num) (expect_nonneg ?_)) ?_
  · intro t _
    unfold localRow
    exact ite_nonneg (sum_nonneg fun _ _ => mul_nonneg (kept_nn ..) (sq_nonneg _)) le_rfl
  exact sum_le_sum fun f _ => mul_le_mul_of_nonneg_left
    (outside_cut hd ht A r H f (lt_of_not_ge he)) (nearby_nn ..)

theorem energy (hω : (ω : Filter ℕ) ≤ atTop) (hz : z ∈ liquid) (hp : Cluster ω z α Q) :
    NearBound ω α Q :=
  near_of_box (box_limit hω hz hp (fun ha hd ht => boundary_total ha hd ht))

end Near

end Cell
end AlternatingHeight.Point
