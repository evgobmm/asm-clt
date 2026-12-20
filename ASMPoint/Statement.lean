module

public import ASMCLT.Statement
public import Mathlib.Probability.Distributions.Gaussian.Real

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology Real BoundedContinuousFunction

namespace AlternatingHeight

/-- Determinant of the stiffness in the two corner-sum coordinates. -/
def stiffnessDet (c e : Plane → ℝ) (z : Plane) : ℝ :=
  let A := stiffness c e z
  A (1, 0) (1, 0) * A (0, 1) (0, 1) - A (1, 0) (0, 1) * A (0, 1) (1, 0)

/-- The coefficient of the logarithmic variance. -/
def pointVariance (c e : Plane → ℝ) (z : Plane) : ℝ :=
  (2 * π * Real.sqrt (stiffnessDet c e z))⁻¹

/-- The bilinearly interpolated corner sum, centered at size n and divided by √(log n). -/
def pointHeight {n : ℕ} (M : ASM n) (z : Plane) : ℝ :=
  centered M z / Real.sqrt (Real.log n)

/-- Weak convergence to a real normal law and the corresponding asymptotic variance. -/
def PointLimit (x : ℕ → Plane) (v : ℝ) : Prop :=
  (∀ φ : ℝ →ᵇ ℝ,
    Tendsto (fun n : ℕ => ∫ M, φ (pointHeight M (x n)) ∂uniform n)
      atTop (𝓝 (∫ y, φ y ∂gaussianReal 0 v.toNNReal))) ∧
  Tendsto (fun n : ℕ => (∫ M, (centered M (x n)) ^ 2 ∂uniform n) / Real.log n)
    atTop (𝓝 v)

/-- Theorem 1.2. The limit point may be the center or lie on a midline.
The observation points need not be lattice sites or lie in the liquid region. -/
def OnePointFluctuations : Prop :=
  (∀ n : ℕ, IsProbabilityMeasure (uniform (n + 1))) ∧ FredholmDefined ∧
  ∃ c₀ e : Plane → ℝ, IsLowerShape c₀ ∧ IsEntropy e ∧
    ∀ z ∈ liquid, HasStiffness (surface c₀) e z ∧
      0 < stiffnessDet (surface c₀) e z ∧
      ∀ x : ℕ → Plane, (∀ n, x n ∈ square) → Tendsto x atTop (𝓝 z) →
        PointLimit x (pointVariance (surface c₀) e z)

end AlternatingHeight
