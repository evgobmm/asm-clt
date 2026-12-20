module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Topology.Algebra.Support

/-!
# Global and one-point fluctuations of uniform alternating sign matrices

All heights use the corner-sum convention. The deterministic limits in §1.1 are part of
both conclusions so that neither statement presupposes their existence.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped BoundedContinuousFunction Classical ContDiff Matrix Topology

noncomputable section

namespace ASMFluctuations

abbrev Point := ℝ × ℝ
abbrev FieldOnPlane := Point → ℝ

def S : Set Point := Set.Icc (0, 0) (1, 1)

def openSquare : Set Point := Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1

/-- The liquid region (1.1), including the center. -/
def D : Set Point :=
  {z ∈ openSquare |
    let s := min z.1 (1 - z.1)
    let t := min z.2 (1 - z.2)
    s ^ 2 + t ^ 2 - s * t - s - t + 1 / 4 < 0}

/-! ## The finite ensemble -/

abbrev Grid (n : ℕ) := Fin (n + 1)

/-- A height starting at zero and increasing by at most one per step lies in [0, 2n]. -/
abbrev Height (n : ℕ) := Grid n → Grid n → Fin (2 * n + 1)

def step (a b : ℕ) : Prop := b = a ∨ b = a + 1

def admissible {n : ℕ} (h : Height n) : Prop :=
  ∀ (i : Fin n) (j : Grid n),
    step (h i.castSucc j).val (h i.succ j).val ∧
    step (h j i.castSucc).val (h j i.succ).val

/-- The corner sums of ASMs of order n, in bijection with the matrices by (2.3)–(2.4). -/
def Ω (n : ℕ) : Finset (Height n) :=
  Finset.univ.filter fun h =>
    admissible h ∧ ∀ i : Grid n,
      (h 0 i).val = 0 ∧ (h i 0).val = 0 ∧
      (h (Fin.last n) i).val = i.val ∧ (h i (Fin.last n)).val = i.val

def mean (n : ℕ) (Y : Height n → ℝ) : ℝ :=
  (∑ h ∈ Ω n, Y h) / (Ω n).card

/-- Piecewise linear basis function in one coordinate at node i/n. -/
def tent (n : ℕ) (i : Grid n) (x : ℝ) : ℝ :=
  max 0 (1 - |(n : ℝ) * x - i.val|)

/-- Tensor product interpolation of the corner sums on the closed square. -/
def C (n : ℕ) (h : Height n) (z : Point) : ℝ :=
  ∑ i : Grid n, ∑ j : Grid n, (h i j).val * tent n i z.1 * tent n j z.2

def centered (n : ℕ) (h : Height n) (z : Point) : ℝ :=
  C n h z - mean n (fun k => C n k z)

/-- Weak convergence of the uniform laws, tested by all bounded continuous functions. -/
def convergesInLaw {E : Type} [TopologicalSpace E] [MeasurableSpace E]
    (Y : (n : ℕ) → Height n → E) (μ : Measure E) : Prop :=
  ∀ φ : E →ᵇ ℝ, Tendsto (fun n => mean n fun h => φ (Y n h)) atTop (𝓝 (∫ x, φ x ∂μ))

/-! ## The shape and the surface tension -/

/-- Uniform convergence in probability on S of the height divided by n. -/
def isLimitShape (c : FieldOnPlane) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    Tendsto (fun n => mean n fun h =>
      if ∃ z ∈ S, ε < |C n h z / n - c z| then 1 else 0) atTop (𝓝 0)

/-- Height functions with boundary values given by the floor of the plane of slope p. -/
def fillings (n : ℕ) (p : Point) : Finset (Height n) :=
  Finset.univ.filter fun h =>
    admissible h ∧ ∀ i j : Grid n,
      i.val = 0 ∨ i.val = n ∨ j.val = 0 ∨ j.val = n →
        ((h i j).val : ℤ) = ⌊p.1 * i.val + p.2 * j.val⌋

/-- The entropy per cell converges to the negative of the surface tension. -/
def isSurfaceTension (τ : FieldOnPlane) : Prop :=
  ∀ p ∈ openSquare, (∀ n, (fillings n p).Nonempty) ∧
    Tendsto (fun n => Real.log (fillings n p).card / (n : ℝ) ^ 2) atTop (𝓝 (-τ p))

def axis (i : Fin 2) : Point := if i = 0 then (1, 0) else (0, 1)

def grad (f : FieldOnPlane) (z : Point) : Point :=
  (fderiv ℝ f z (axis 0), fderiv ℝ f z (axis 1))

/-- The slope Hessian of τ evaluated at the physical slope ∇c(z), as in (1.2). -/
def A (c τ : FieldOnPlane) (z : Point) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j => fderiv ℝ (fderiv ℝ τ) (grad c z) (axis i) (axis j)

/-- Existence and regularity needed to interpret (1.2) on all of D. -/
def model (c τ : FieldOnPlane) : Prop :=
  (∀ n, (Ω n).Nonempty) ∧ isLimitShape c ∧ isSurfaceTension τ ∧
  (∀ z ∈ D, DifferentiableAt ℝ c z ∧ grad c z ∈ openSquare) ∧
  (∀ p ∈ openSquare, ContDiffAt ℝ 2 τ p) ∧
  ContinuousOn (A c τ) D ∧ (∀ z ∈ D, (A c τ z).PosDef)

/-! ## The Dirichlet variational problem and the global field -/

/-- Continuous test functions on D, extended by zero to the plane. -/
def test (f : FieldOnPlane) : Prop :=
  Continuous f ∧ HasCompactSupport f ∧ tsupport f ⊆ D

def smoothTest (w : FieldOnPlane) : Prop :=
  ContDiff ℝ ∞ w ∧ HasCompactSupport w ∧ tsupport w ⊆ D

def X (n : ℕ) (f : FieldOnPlane) (h : Height n) : ℝ :=
  ∫ z in D, f z * centered n h z

def L (f w : FieldOnPlane) : ℝ := ∫ z in D, f z * w z

def energy (c τ w : FieldOnPlane) : ℝ :=
  ∫ z in D, let v := fun i : Fin 2 => fderiv ℝ w z (axis i)
            v ⬝ᵥ (A c τ z *ᵥ v)

def trialValues (c τ f : FieldOnPlane) : Set ℝ :=
  {r | ∃ w, smoothTest w ∧ r = 2 * L f w - energy c τ w}

def V (c τ f : FieldOnPlane) : ℝ := sSup (trialValues c τ f)

def Q (c τ f g : FieldOnPlane) : ℝ :=
  (V c τ (f + g) - V c τ (f - g)) / 4

/-- The variational supremum is a real least upper bound and the diagonal of a
symmetric bilinear form on the test functions. -/
def finiteNonnegativeQuadratic (c τ : FieldOnPlane) : Prop :=
  (∀ f, test f → IsLUB (trialValues c τ f) (V c τ f) ∧
    0 ≤ V c τ f ∧ V c τ f = Q c τ f f) ∧
  (∀ f g, test f → test g → Q c τ f g = Q c τ g f) ∧
  (∀ f g h, test f → test g → test h → ∀ a : ℝ,
    Q c τ (a • f + g) h = a * Q c τ f h + Q c τ g h)

/-- Theorem 1.1. Joint weak limits for all finite families and convergence of covariances. -/
theorem global_fluctuations :
    ∃ c τ, model c τ ∧ finiteNonnegativeQuadratic c τ ∧
      (∀ d : ℕ, 1 ≤ d → ∀ f : Fin d → FieldOnPlane, (∀ i, test (f i)) →
        let M := Matrix.of fun i j => Q c τ (f i) (f j)
        M.PosSemidef ∧
          convergesInLaw (fun n h => WithLp.toLp 2 fun i => X n (f i) h)
            (multivariateGaussian 0 M)) ∧
      (∀ f g, test f → test g →
        Tendsto (fun n => mean n fun h => X n f h * X n g h) atTop (𝓝 (Q c τ f g))) := by
  sorry

/-! ## The field at one moving point -/

def sigmaSq (c τ : FieldOnPlane) (z : Point) : ℝ :=
  (2 * Real.pi * Real.sqrt (A c τ z).det)⁻¹

/-- Theorem 1.2. The one-point central limit theorem and logarithmic variance asymptotic. -/
theorem one_point_fluctuations :
    ∃ c τ, model c τ ∧
      ∀ z ∈ D, ∀ u : ℕ → Point, (∀ n, u n ∈ S) → Tendsto u atTop (𝓝 z) →
        0 < sigmaSq c τ z ∧
        convergesInLaw (fun n h => centered n h (u n) / Real.sqrt (Real.log n))
          (gaussianReal 0 (sigmaSq c τ z).toNNReal) ∧
        Tendsto (fun n => mean n (fun h => centered n h (u n) ^ 2) / Real.log n)
          atTop (𝓝 (sigmaSq c τ z)) := by
  sorry

end ASMFluctuations
