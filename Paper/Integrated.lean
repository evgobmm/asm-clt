module

public import Paper.Heights
public import Paper.Dirichlet
public import Paper.Gaussian

/-! Restriction of the global limit to the test functions of Theorem 1.1. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology BoundedContinuousFunction
open AlternatingHeight (Test ASM square liquid compact_square liquid_subset fluctuation
  uniform IsDirichletCovariance JointLimit mixed_moment_limit)

namespace ASMFluctuations.Bridge

/-- Equality of the two statistics holds before passage to the limit. -/
theorem integrated {n : ℕ} {f : FieldOnPlane} (hf : test f) (M : ASM n) :
    X n f (encode M) = fluctuation M (restrict hf) := by
  have hF : AlternatingHeight.extend (restrict hf) = f := by
    funext z
    by_cases hz : z ∈ square
    · rw [AlternatingHeight.extend, dite_eq_left hz]
      rfl
    rw [AlternatingHeight.extend, dite_eq_right hz]
    exact (image_eq_zero_of_notMem_tsupport (fun h => hz (liquid_subset (hf.2.2 h)))).symm
  simp only [X, centered_eq, fluctuation, hF]
  symm
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
    compact_square.isClosed.measurableSet liquid_subset ?_
  intro z hz
  rw [image_eq_zero_of_notMem_tsupport (f := f) (x := z) (fun h => hz.2 (hf.2.2 h)), zero_mul]

variable {c e : FieldOnPlane} {q : Test → Test → ℝ} (hq : IsDirichletCovariance c e q)
  (hj : ∀ k : ℕ, ∀ fs : Fin k → Test, JointLimit fs q)
include hq hj

theorem mixed {f g : FieldOnPlane} (hf : test f) (hg : test g) :
    Tendsto (fun n => mean n fun h => X n f h * X n g h) atTop (𝓝 (Q c (-e) f g)) := by
  have he : Q c (-e) f g = q (restrict hf) (restrict hg) :=
    covariance_eq hq (fun _ => rfl) (fun _ => rfl)
  simp only [mean_eq, integrated hf, integrated hg, he]
  exact mixed_moment_limit hj _ _

theorem joint {d : ℕ} (f : Fin d → FieldOnPlane) (hf : ∀ i, test (f i)) :
    let M := Matrix.of fun i j => Q c (-e) (f i) (f j)
    M.PosSemidef ∧
      convergesInLaw (fun n h => WithLp.toLp 2 fun i => X n (f i) h)
        (multivariateGaussian 0 M) := by
  let F (i : Fin d) := restrict (hf i)
  have he (i j : Fin d) : Q c (-e) (f i) (f j) = q (F i) (F j) :=
    covariance_eq hq (fun _ => rfl) (fun _ => rfl)
  simp only [he]
  obtain ⟨μ, hg, hlim, _⟩ := hj d F
  obtain ⟨hM, hφ⟩ := gaussian hg
  refine ⟨hM, fun φ => ?_⟩
  let T : C(Fin d → ℝ, EuclideanSpace ℝ (Fin d)) :=
    ⟨WithLp.toLp 2, by fun_prop⟩
  have hX (n : ℕ) (M : ASM n) (i : Fin d) :
      X n (f i) (encode M) = fluctuation M (F i) := integrated (hf i) _
  rw [← hφ, ← tendsto_add_atTop_iff_nat 1]
  simp only [mean_eq, hX]
  exact hlim (φ.compContinuous T)

end ASMFluctuations.Bridge
