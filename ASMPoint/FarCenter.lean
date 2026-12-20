module

public import ASMPoint.FarShift
public import ASMPoint.FluxExpansion

/-! Average over offsets at a marked root equals a sum over active rises in the sampled frame. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ASM.Paper.Surface Finset
open scoped Topology Classical BigOperators
namespace AlternatingHeight.Point.Cell.Charges
open Heat Contour Moves Green

variable {n k : ℕ} {W : ASM n} {B : Background} {z : Plane} {α : Fin k → Weights}

open Sublinear

theorem shiftedMean_law {D : ℕ}
    (hi : ∀ p, 0 < sigma α n p → p ∈ (mixture B α D n).sites)
    (R : ℕ) (F : Lattice → Labels (B n)) :
    (𝔼 t ∈ Sweep.square 0 R, shiftedMean α t (fun e =>
      if #e.support ≤ R then F (root e+t) e else 0)) =
      (mixture B α D n).law (fun X => ∑ e ∈ active X R, F X.1 e) / area R := by
  have ht (p : Lattice) : (∑ x, ∑ e ∈ active (p,x) R, F p e) =
      ∑ e, if root e ∈ Sweep.square p R then
        (if #e.support ≤ R then F p e else 0) else 0 := by
    simpa only [ite_and] using Centering.roots_at p R (fun X : Frame (B n) => F X.1)
  symm
  rw [law_at,expect_eq_sum_div_card,area_eq]
  simp only [Fintype.expect_eq_sum_div_card,ht,← mul_div_assoc,
    ← sum_div,mul_sum,shiftedMean]
  refine congrArg (· / area R) ?_
  refine congrArg (· / _) ?_
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun e _ =>
    Centering.sites_at hi e R (fun p => if #e.support ≤ R then F p e else 0)

end AlternatingHeight.Point.Cell.Charges
