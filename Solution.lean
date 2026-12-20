module

public import Paper.MatrixLimits
public import Paper.Integrated
public import Paper.Point

/-! Theorems 1.1 and 1.2 in the notation of the manuscript. -/

@[expose] public section

open Filter ProbabilityTheory
open scoped Topology

noncomputable section

namespace ASMFluctuations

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
  obtain ⟨_, _, c₀, e, q, hc, he, hq, hj⟩ := ASM.Paper.central_limit_theorem
  exact ⟨AlternatingHeight.surface c₀, -e, Bridge.data hc he, Bridge.quadratic hq hj,
    fun _ _ => Bridge.joint hq hj, fun _ _ => Bridge.mixed hq hj⟩

/-- Theorem 1.2. The one-point central limit theorem and logarithmic variance asymptotic. -/
theorem one_point_fluctuations :
    ∃ c τ, model c τ ∧
      ∀ z ∈ D, ∀ u : ℕ → Point, (∀ n, u n ∈ S) → Tendsto u atTop (𝓝 z) →
        0 < sigmaSq c τ z ∧
        convergesInLaw (fun n h => centered n h (u n) / Real.sqrt (Real.log n))
          (gaussianReal 0 (sigmaSq c τ z).toNNReal) ∧
        Tendsto (fun n => mean n (fun h => centered n h (u n) ^ 2) / Real.log n)
          atTop (𝓝 (sigmaSq c τ z)) := by
  obtain ⟨c, τ, hm, _⟩ := global_fluctuations
  exact ⟨c, τ, hm, fun _ hz _ => Bridge.point hm hz⟩

end ASMFluctuations
