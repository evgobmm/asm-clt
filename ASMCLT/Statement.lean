module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.Distributions.Gaussian.Basic
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Topology.ContinuousMap.Bounded.Basic

/-!
# Global fluctuations for the uniform alternating sign matrix

The shape uses the stationary value of the Fredholm expression. Entropy is
specified by counting rectangular patches. All the random vectors in the statement
have finite dimension, which may depend on the choice of tests.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped BoundedContinuousFunction Classical ContDiff Real Topology

namespace AlternatingHeight

/-- The real coordinate plane, also used for pairs of slopes and of spectral parameters. -/
abbrev Plane := ℝ × ℝ

/-- The closed unit square. -/
def square : Set Plane := Icc 0 1 ×ˢ Icc 0 1

/-- The interior of the unit square. -/
def openSquare : Set Plane := Ioo 0 1 ×ˢ Ioo 0 1

/-- A continuous real function on the whole closed square. -/
abbrev Test := C(↥square, ℝ)

/-- Zero extension of a test function to the plane. -/
def extend (f : Test) (z : Plane) : ℝ :=
  if hz : z ∈ square then f ⟨z, hz⟩ else 0

/-! ## The random surface -/

/-- The three allowed integer entries, −1, 0 and 1. -/
abbrev Entry := ↥(Icc (-1 : ℤ) 1)

/-- Sum of the first t entries of a row or column. -/
def lineSum {n : ℕ} (a : Fin n → Entry) (t : ℕ) : ℤ :=
  ∑ j : Fin n, if j.val < t then (a j : ℤ) else 0

/-- The nonzero entries alternate in sign, starting and ending with +1, encoded by prefix sums. -/
def legalLine {n : ℕ} (a : Fin n → Entry) : Prop :=
  (∀ t ≤ n, lineSum a t = 0 ∨ lineSum a t = 1) ∧ lineSum a n = 1

/-- Size-n alternating sign matrices, with the same condition on rows and columns. -/
abbrev ASM (n : ℕ) :=
  {M : Fin n → Fin n → Entry //
    (∀ i, legalLine (M i)) ∧ (∀ j, legalLine (fun i => M i j))}

/-- Uniform counting probability on the finite set of size-n matrices. -/
def uniform (n : ℕ) : Measure (ASM n) :=
  Measure.uniformOfFinset Finset.univ

/-- Sum in the rectangle formed by the first p rows and first q columns. -/
def corner {n : ℕ} (M : ASM n) (p q : Fin (n + 1)) : ℤ :=
  ∑ i : Fin n, if i.val < p.val then lineSum (M.val i) q.val else 0

/-- Piecewise linear hat at grid point p/n, of height one and radius 1/n, for positive n. -/
def hat {n : ℕ} (p : Fin (n + 1)) (x : ℝ) : ℝ :=
  max 0 (1 - |(n : ℝ) * x - (p.val : ℝ)|)

/-- Unscaled corner sums, bilinearly interpolated on the grid of mesh 1/n. -/
def height {n : ℕ} (M : ASM n) (z : Plane) : ℝ :=
  ∑ p : Fin (n + 1), ∑ q : Fin (n + 1),
    (corner M p q : ℝ) * hat p z.1 * hat q z.2

/-- Height minus its pointwise expectation at the same matrix size. -/
def centered {n : ℕ} (M : ASM n) (z : Plane) : ℝ :=
  height M z - ∫ B, height B z ∂uniform n

/-- Integral of the centered height against f with respect to area on the square. -/
def fluctuation {n : ℕ} (M : ASM n) (f : Test) : ℝ :=
  ∫ z in square, extend f z * centered M z

/-! ## Entropy in the corner-sum convention -/

/-- Height arrays on the vertices of an r by k rectangle, with range 0 through r + k. -/
abbrev Patch (r k : ℕ) := Fin (r + 1) → Fin (k + 1) → Fin (r + k + 1)

/-- An allowed forward increment of a corner height is zero or one. -/
def step {m : ℕ} (a b : Fin m) : Prop :=
  b.val = a.val ∨ b.val = a.val + 1

/-- Bottom left height zero and allowed increments along every positive coordinate edge. -/
def legalPatch {r k : ℕ} (T : Patch r k) : Prop :=
  T 0 0 = 0 ∧
  (∀ i : Fin r, ∀ j, step (T i.castSucc j) (T i.succ j)) ∧
  (∀ i, ∀ j : Fin k, step (T i j.castSucc) (T i j.succ))

/-- Equality of heights on all four sides of the rectangle. -/
def sameBoundary {r k : ℕ} (U T : Patch r k) : Prop :=
  (∀ j, U 0 j = T 0 j ∧ U (Fin.last r) j = T (Fin.last r) j) ∧
  (∀ i, U i 0 = T i 0 ∧ U i (Fin.last k) = T i (Fin.last k))

/-- Number of legal fillings with the prescribed boundary heights. -/
def boundaryCount {r k : ℕ} (T : Patch r k) : ℕ :=
  Fintype.card {U : Patch r k // legalPatch U ∧ sameBoundary U T}

/-- Slopes and lower bounds on log counts per cell, with constant height offsets on opposite sides. -/
def patchHypograph : Set (Plane × ℝ) :=
  {w | ∃ r k : ℕ, 0 < r ∧ 0 < k ∧ ∃ (T : Patch r k) (a b : ℕ),
    legalPatch T ∧
    (∀ j, (T (Fin.last r) j).val = (T 0 j).val + a) ∧
    (∀ i, (T i (Fin.last k)).val = (T i 0).val + b) ∧
    w.1 = ((a : ℝ) / r, (b : ℝ) / k) ∧
    w.2 ≤ Real.log (boundaryCount T : ℝ) / ((r : ℝ) * k)}

/-- At each slope take the supremum of the vertical section after closing the patch hypograph. -/
def IsEntropy (e : Plane → ℝ) : Prop :=
  ∀ p ∈ square, IsLUB {h : ℝ | (p, h) ∈ closure patchHypograph} (e p)

/-! ## Liquid region and deterministic surface -/

/-- Reflect each coordinate into the lower half of the unit interval. -/
def fold (z : Plane) : Plane :=
  (min z.1 (1 - z.1), min z.2 (1 - z.2))

/-- Polynomial whose negative set cuts out the liquid part of the lower quarter. -/
def arctic (p : Plane) : ℝ :=
  p.1 ^ 2 + p.2 ^ 2 - p.1 * p.2 - p.1 - p.2 + 1 / 4

/-- Open liquid region, including the center and the liquid parts of the midlines. -/
def liquid : Set Plane :=
  {z | z ∈ openSquare ∧ arctic (fold z) < 0}

/-- A scalar complex kernel in two real variables. -/
abbrev Kernel := ℝ → ℝ → ℂ

/-- Translation kernel of the unperturbed integral operator. -/
def K (t : ℝ) : ℝ :=
  Real.sqrt 3 / (2 * π * (1 + 2 * Real.cosh t))

/-- Rank-one perturbation factor evaluated at s + iv for |v| < π. -/
def L (t : ℂ) : ℂ :=
  (Real.sqrt 3 : ℂ) /
    (4 * (π : ℂ) * Complex.cosh (t / 2) * (2 * Complex.cosh (t / 2) + (Real.sqrt 3 : ℂ)))

/-- Negative translation kernel, in the Fredholm convention det(I + J). -/
def J : Kernel := fun t s => -(K (t - s) : ℂ)

/-- Kernel J plus the rank-one term with imaginary shift v. -/
def shifted (v : ℝ) : Kernel :=
  fun t s => J t s + L ((s : ℂ) + Complex.I * v)

/-- Cartesian product of m copies of the integration interval [−B,B]. -/
def box (B : ℝ) (m : ℕ) : Set (Fin m → ℝ) :=
  {t | ∀ i, t i ∈ Icc (-B) B}

/-- Determinant of the kernel matrix at an ordered tuple of integration points. -/
def minor (R : Kernel) {m : ℕ} (t : Fin m → ℝ) : ℂ :=
  Matrix.det (Matrix.of fun i j : Fin m => R (t i) (t j))

/-- Term of degree m + 1 of the Fredholm expansion, with the factorial normalization. -/
def coefficient (B : ℝ) (R : Kernel) (m : ℕ) : ℂ :=
  (∫ t in box B (m + 1), minor R t) / (Nat.factorial (m + 1) : ℂ)

/-- Fredholm series with constant term one. -/
def fredholm (B : ℝ) (R : Kernel) : ℂ :=
  1 + ∑' m, coefficient B R m

/-- All positive-degree integrands are integrable and the complex series converges. -/
def SeriesDefined (B : ℝ) (R : Kernel) : Prop :=
  (∀ m : ℕ, IntegrableOn (minor R) (box B (m + 1))) ∧ Summable (coefficient B R)

/-- Convergence of both series and a nonzero denominator on the full parameter domain. -/
def FredholmDefined : Prop :=
  ∀ B : ℝ, 0 < B → SeriesDefined B J ∧ fredholm B J ≠ 0 ∧
    ∀ v : ℝ, |v| < π → SeriesDefined B (shifted v)

/-- Real part of the perturbed determinant ratio minus one. -/
def response (B v : ℝ) : ℝ :=
  (fredholm B (shifted v) / fredholm B J - 1).re

/-- Angular half-width of the stationary point strip. -/
def alpha : ℝ := π / 3

/-- Linear combination of the three responses at the folded point p, with q = (B, θ). -/
def phase (p q : Plane) : ℝ :=
  p.1 * response q.1 (q.2 - 2 * alpha) +
  p.2 * response q.1 (q.2 + 2 * alpha) +
  (p.1 + p.2 - 1) * response q.1 q.2

/-- Interior spectral parameter at which the full derivative of the phase in q vanishes. -/
def stationary (p q : Plane) : Prop :=
  0 < q.1 ∧ |q.2| < alpha ∧ HasFDerivAt (phase p) (0 : Plane →L[ℝ] ℝ) q

/-- Part of the open liquid region strictly below both midlines. -/
def lowerLiquid : Set Plane :=
  {p | p ∈ Ioo 0 (1 / 2) ×ˢ Ioo 0 (1 / 2) ∧ arctic p < 0}

/-- Unique stationary value on the lower liquid quarter, extended by zero elsewhere. -/
def IsLowerShape (c₀ : Plane → ℝ) : Prop :=
  ∀ p : Plane, if p ∈ lowerLiquid then
    ∃ q, stationary p q ∧ (∀ r, stationary p r → r = q) ∧ c₀ p = phase p q
  else c₀ p = 0

/-- Reflection sign of a coordinate, with value zero on the midline. -/
def sigma (t : ℝ) : ℝ :=
  if t < 1 / 2 then 1 else if 1 / 2 < t then -1 else 0

/-- Reconstruct the deterministic surface by reflection, with value xy on the midlines. -/
def surface (c₀ : Plane → ℝ) (z : Plane) : ℝ :=
  z.1 * z.2 + sigma z.1 * sigma z.2 * (c₀ (fold z) - (fold z).1 * (fold z).2)

/-! ## The Dirichlet variational formula -/

/-- The two partial derivatives, read from the Fréchet derivative in the coordinate directions. -/
def grad (u : Plane → ℝ) (z : Plane) : Plane :=
  (fderiv ℝ u z (1, 0), fderiv ℝ u z (0, 1))

/-- Negative Hessian of entropy evaluated at the local slope of the deterministic surface. -/
def stiffness (c e : Plane → ℝ) (z : Plane) : Plane →L[ℝ] Plane →L[ℝ] ℝ :=
  -fderiv ℝ (fderiv ℝ e) (grad c z)

/-- Pointwise quadratic energy of the gradient of u. -/
def density (c e u : Plane → ℝ) (z : Plane) : ℝ :=
  stiffness c e z (grad u z) (grad u z)

/-- Smooth function on the plane with compact support contained in the open liquid region. -/
def admissible (u : Plane → ℝ) : Prop :=
  ContDiff ℝ ∞ u ∧ HasCompactSupport u ∧ tsupport u ⊆ liquid

/-- Attainable values of twice the pairing with f minus the Dirichlet energy. -/
def objectives (c e : Plane → ℝ) (f : Test) : Set ℝ :=
  {v | ∃ u : Plane → ℝ, admissible u ∧
    v = 2 * (∫ z in liquid, extend f z * u z) - ∫ z in liquid, density c e u z}

/-- Existence of the surface gradient and the entropy Hessian at an interior slope. -/
def HasStiffness (c e : Plane → ℝ) (z : Plane) : Prop :=
  DifferentiableAt ℝ c z ∧ grad c z ∈ openSquare ∧
    (∀ᶠ p in 𝓝 (grad c z), DifferentiableAt ℝ e p) ∧
    DifferentiableAt ℝ (fderiv ℝ e) (grad c z)

/-- Almost-everywhere regularity, integrability, a finite variational supremum and polarization. -/
def IsDirichletCovariance (c e : Plane → ℝ) (Q : Test → Test → ℝ) : Prop :=
  (∀ᵐ z ∂volume.restrict liquid, HasStiffness c e z) ∧
  (∀ u, admissible u → IntegrableOn (density c e u) liquid) ∧
  (∀ f, IsLUB (objectives c e f) (Q f f)) ∧
  (∀ f g, Q f g = (1 / 4) * (Q (f + g) (f + g) - Q (f - g) (f - g)))

/-! ## Finite-dimensional laws -/

/-- Centered Gaussian probability law with the prescribed mixed moments, possibly singular. -/
def IsCenteredGaussian {k : ℕ} (fs : Fin k → Test) (Q : Test → Test → ℝ)
    (μ : Measure (Fin k → ℝ)) : Prop :=
  IsProbabilityMeasure μ ∧ IsGaussian μ ∧
  (∀ i, (∫ y, y i ∂μ) = 0) ∧
  (∀ i j, (∫ y, y i * y j ∂μ) = Q (fs i) (fs j))

/-- Convergence against all bounded continuous observables and of every mixed second moment. -/
def JointLimit {k : ℕ} (fs : Fin k → Test) (Q : Test → Test → ℝ) : Prop :=
  ∃ μ : Measure (Fin k → ℝ), IsCenteredGaussian fs Q μ ∧
    (∀ φ : (Fin k → ℝ) →ᵇ ℝ,
      Tendsto (fun n : ℕ => ∫ M, φ (fun i => fluctuation M (fs i)) ∂uniform (n + 1))
        atTop (𝓝 (∫ y, φ y ∂μ))) ∧
    (∀ i j, Tendsto
      (fun n : ℕ => ∫ M, fluctuation M (fs i) * fluctuation M (fs j) ∂uniform (n + 1))
      atTop (𝓝 (Q (fs i) (fs j))))

/-- One covariance for the joint limits along all positive sizes, for every finite list of tests. -/
def GlobalFluctuations : Prop :=
  (∀ n : ℕ, IsProbabilityMeasure (uniform (n + 1))) ∧ FredholmDefined ∧
  ∃ (c₀ e : Plane → ℝ) (Q : Test → Test → ℝ),
    IsLowerShape c₀ ∧ IsEntropy e ∧ IsDirichletCovariance (surface c₀) e Q ∧
    ∀ (k : ℕ) (fs : Fin k → Test), JointLimit fs Q

end AlternatingHeight
