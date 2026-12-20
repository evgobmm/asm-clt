module

public import ASMPoint.NearSample
public import ASMPoint.FluxDisparity
public import ASMPoint.Average

/-! The energy cost of shifting to a common center in the retained rows. -/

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

theorem square_with_error {S : Finset Lattice} (hs : S.Nonempty) (g : Lattice → ℝ)
    {x t : ℝ} (he : |x - 𝔼 i ∈ S, g i| ≤ 32*t^80) :
    x^2 ≤ 2 * (𝔼 i ∈ S, (g i)^2) + 2048 * t^160 := by
  have he' := sq_le_sq.mpr (he.trans (le_abs_self _))
  linarith only [sq_nonneg (x-2*(𝔼 i ∈ S, g i)),he',square_expect hs g]

theorem within_cut (ha : 0 < a₀) (hd : Cut d₀ P.R) (ht : Tuned P κ)
    (A : Ensemble W) (r : ℕ) (H : Data W)
    (he : Edge.budget a₀ e.lo.val (root e) ≤ d₀) (hf : nearby e f ≠ 0) :
    (dbox P A r H e - dbox P A r H f)^2 ≤
      2 * (𝔼 t ∈ Sweep.square 0 P.R,
        (atSite P A r H (root e+t) e - atSite P A r H (root e+t) f)^2)
      + 2048 * Charges.budget a₀ e ^ 160 := by
  let b := Edge.budget a₀ e.lo.val (root e)
  have h : kept a₀ b e f ≠ 0 := by
    rwa [kept,ite_eq_left (show Edge.budget a₀ e.lo.val (root e) ≤ b from le_rfl)]
  have hi := kept_info ha h
  have hp : FitsPair (b^2) e f := ⟨hi.1,hi.2.1⟩
  have hb : b^2 ≤ d₀^2 := Nat.pow_le_pow_left he 2
  have hc := hb.trans (hd.pow_le (by decide))
  have hr : (2*b^2+1)^2 ≤ P.R := by
    refine le_trans ?_ hd.tower
    gcongr
  apply square_with_error (square_ne ..)
  rw [expect_sub_distrib]
  refine (Centering.disparity_le ht hc hr hp A r H).trans ?_
  have he' : (↑(b^2) : ℝ) ≤ Charges.budget a₀ e ^ 80 := by
    rw [Nat.cast_pow]
    exact pow_le_pow_right₀ (budget_one ha e) (by decide)
  exact (mul_le_of_le_one_right (by positivity) (pow_le_one₀ ht.pos.le ht.small)).trans
    (mul_le_mul_of_nonneg_left he' (by norm_num))

theorem outside_cut (hd : Cut d₀ P.R) (ht : Tuned P κ)
    (A : Ensemble W) (r : ℕ) (H : Data W) (f : Rises W)
    (he : d₀ < Edge.budget a₀ e.lo.val (root e)) :
    (dbox P A r H e - dbox P A r H f)^2 ≤ 2048 * Charges.budget a₀ e ^ 160 := by
  have hr : (P.R:ℝ) ≤ Charges.budget a₀ e ^ 80 := by
    unfold Charges.budget
    exact_mod_cast hd.tall _ he
  have hk : P.K ≤ Charges.budget a₀ e ^ 80 := by
    rw [ht.clip]
    exact (mul_le_of_le_one_left (Nat.cast_nonneg _)
      (pow_le_one₀ ht.pos.le ht.small)).trans hr
  have he' := (abs_sub ..).trans (add_le_add ((dbox_bound P A r H e).trans hk)
    ((dbox_bound P A r H f).trans hk))
  refine (sq_le_sq.mpr (he'.trans (le_abs_self _))).trans ?_
  rw [← two_mul, mul_pow, ← pow_mul]
  exact mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg (Nat.cast_nonneg _) _)

end Near

end Cell
end AlternatingHeight.Point
