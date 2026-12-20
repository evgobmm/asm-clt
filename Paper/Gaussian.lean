module

public import ASMCLT.Statement
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-!
# Identifying the Gaussian limit in Euclidean coordinates

The mixed moments determine the covariance bilinear form after the change of
coordinates. Its nonnegativity allows singular covariance matrices as well.
-/

@[expose] public section

open AlternatingHeight ProbabilityTheory MeasureTheory
open scoped BoundedContinuousFunction Matrix

namespace ASMFluctuations.Bridge

variable {d : ℕ} {fs : Fin d → Test} {Q : Test → Test → ℝ} {μ : Measure (Fin d → ℝ)}

/-- The Euclidean image of the centered law is the multivariate Gaussian whose
covariance matrix consists of the prescribed mixed moments. -/
theorem gaussian_map (h : IsCenteredGaussian fs Q μ) :
    let M := Matrix.of fun i j => Q (fs i) (fs j)
    M.PosSemidef ∧ μ.map (WithLp.toLp 2) = multivariateGaussian 0 M := by
  intro M
  obtain ⟨hμ, hg, hm, hq⟩ := h
  let X (i : Fin d) (y : Fin d → ℝ) := y i
  have hX (i : Fin d) : MemLp (X i) 2 μ :=
    IsGaussian.memLp_dual μ (ContinuousLinearMap.proj i) 2 (by simp)
  have hc (i j : Fin d) : cov[X i, X j; μ] = M i j := by
    simpa only [covariance, X, hm, sub_zero, M, Matrix.of_apply] using hq i j
  have hB (x y : EuclideanSpace ℝ (Fin d)) :
      covarianceBilin (μ.map (WithLp.toLp 2)) x y = x ⬝ᵥ M *ᵥ y := by
    refine (covarianceBilin_apply_pi hX x y).trans ?_
    simp only [hc, Matrix.mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      by rw [mul_assoc, mul_comm (y j)]
  have hM : M.PosSemidef := by
    refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨Matrix.IsHermitian.ext ?_, ?_⟩
    · intro i j
      rw [star_trivial, ← hc, ← hc, covariance_comm]
    · intro x
      rw [star_trivial]
      exact (hB (WithLp.toLp 2 x) (WithLp.toLp 2 x)) ▸
        covarianceBilin_self_nonneg (WithLp.toLp 2 x)
  refine ⟨hM, ?_⟩
  have : IsGaussian (μ.map (WithLp.toLp 2)) :=
    isGaussian_map_equiv (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm
  apply IsGaussian.ext
  · rw [integral_id_multivariateGaussian', integral_map (by fun_prop) (by fun_prop)]
    ext i
    simp only [id_eq]
    rw [eval_integral_piLp (q := 2) (fun j => (hX j).integrable (by simp))]
    exact hm i
  · ext x y
    exact (hB x y).trans (covarianceBilin_multivariateGaussian hM x y).symm

/-- Every bounded continuous observable has the same expectation after identifying
the coordinate law with its Euclidean multivariate Gaussian. -/
theorem gaussian (h : IsCenteredGaussian fs Q μ) :
    let M := Matrix.of fun i j => Q (fs i) (fs j)
    M.PosSemidef ∧ ∀ φ : EuclideanSpace ℝ (Fin d) →ᵇ ℝ,
      (∫ y, φ (WithLp.toLp 2 y) ∂μ) = ∫ x, φ x ∂multivariateGaussian 0 M := by
  obtain ⟨hM, hmap⟩ := gaussian_map h
  refine ⟨hM, fun φ => ?_⟩
  rw [← hmap, integral_map (by fun_prop) φ.continuous.aestronglyMeasurable]

end ASMFluctuations.Bridge
