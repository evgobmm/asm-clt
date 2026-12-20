module

public import ASMPoint.Characteristic
public import Mathlib.MeasureTheory.Measure.LevyConvergence

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Complex
open scoped Topology Classical BoundedContinuousFunction

namespace AlternatingHeight.Point
open Heat (wave)

/-- Both the distributional and second-moment information are needed. -/
def GaussianLimit (X : Observable) (v : ℝ) : Prop :=
  (∀ φ : ℝ →ᵇ ℝ, Tendsto (fun n => ∫ M, φ (X n M) ∂uniform n)
    atTop (𝓝 (∫ y, φ y ∂gaussianReal 0 v.toNNReal))) ∧
  Tendsto (second X) atTop (𝓝 v)

def scalarLaw (X : Observable) (n : ℕ) : ProbabilityMeasure ℝ :=
  ⟨(uniform n).map (X n),
    (Measure.isProbabilityMeasure_map_iff (measurable_of_finite _).aemeasurable).mpr inferInstance⟩

theorem scalarLaw_charFun (X : Observable) (n : ℕ) (t : ℝ) :
    charFun (scalarLaw X n) t = characteristic X n t := by
  rw [charFun_apply_real]
  exact integral_map (measurable_of_finite _).aemeasurable
    (Continuous.aestronglyMeasurable (by fun_prop))

theorem weak_of_characteristic {X : Observable} {v : ℝ} (hv : 0 ≤ v)
    (hc : ∀ t : ℝ, Tendsto (fun n => characteristic X n t) atTop
      (𝓝 (exp (-(v : ℂ) * t ^ 2 / 2)))) (φ : ℝ →ᵇ ℝ) :
    Tendsto (fun n => ∫ M, φ (X n M) ∂uniform n) atTop
      (𝓝 (∫ y, φ y ∂gaussianReal 0 v.toNNReal)) := by
  let ν : ProbabilityMeasure ℝ := ⟨gaussianReal 0 v.toNNReal, inferInstance⟩
  have hw : Tendsto (scalarLaw X) atTop (𝓝 ν) := by
    apply ProbabilityMeasure.tendsto_iff_tendsto_charFun.mpr
    intro t
    change Tendsto _ _ (𝓝 (charFun (gaussianReal 0 v.toNNReal) t))
    simp only [scalarLaw_charFun, charFun_gaussianReal, Real.coe_toNNReal _ hv,
      ofReal_zero, mul_zero, zero_mul, zero_sub, ← neg_div, ← neg_mul]
    exact hc t
  have hi (n) : (∫ y, φ y ∂scalarLaw X n) = ∫ M, φ (X n M) ∂uniform n :=
    integral_map (measurable_of_finite _).aemeasurable φ.continuous.aestronglyMeasurable
  have ht := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hw φ
  simp only [hi] at ht
  exact ht

theorem gaussian_of_stein {X : Observable} {v : ℝ} (hv : 0 ≤ v)
    (hm : Tendsto (second X) atTop (𝓝 v))
    (hs : ∀ t, Tendsto (fun n => steinError X v n t) atTop (𝓝 0)) :
    GaussianLimit X v :=
  ⟨weak_of_characteristic hv (characteristic_of_stein hm hs), hm⟩

def observation (x : ℕ → Plane) : Observable := fun n M => pointHeight M (x n)

theorem second_observation (x : ℕ → Plane) (n : ℕ) :
    second (observation x) n =
      (∫ M, (centered M (x n)) ^ 2 ∂uniform n) / Real.log n := by
  by_cases hn : n = 0
  · simp [second, observation, pointHeight, hn]
  have h : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn)
  simp only [second, observation, pointHeight, div_pow, Real.sq_sqrt h, integral_div]

theorem pointLimit_iff {x : ℕ → Plane} {v : ℝ} :
    PointLimit x v ↔ GaussianLimit (observation x) v := by
  have h := funext (second_observation x)
  unfold PointLimit GaussianLimit
  rw [h]
  rfl

end AlternatingHeight.Point
