module

public import Paper.Stiffness
public import ASMCLT.Supremum

/-! Bilinearity and nonnegativity pass to the limit in the finite-size second moments. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace AlternatingHeight

variable {q : Test → Test → ℝ} (hj : ∀ (k : ℕ) (fs : Fin k → Test), JointLimit fs q)
include hj

theorem mixed_moment_limit (f g : Test) :
    Tendsto (fun n : ℕ => ∫ M, fluctuation M f * fluctuation M g ∂uniform n)
      atTop (𝓝 (q f g)) := by
  obtain ⟨_, _, _, hm⟩ := hj 2 ![f, g]
  rw [← tendsto_add_atTop_iff_nat 1]
  exact hm 0 1

theorem covariance_nonneg (f : Test) : 0 ≤ q f f :=
  ge_of_tendsto (mixed_moment_limit hj f f)
    (Eventually.of_forall fun _ => integral_nonneg fun _ => mul_self_nonneg _)

theorem covariance_symm (f g : Test) : q f g = q g f := by
  apply tendsto_nhds_unique (mixed_moment_limit hj f g)
  refine (mixed_moment_limit hj g f).congr fun n => ?_
  exact integral_congr_ae (Eventually.of_forall fun _ => mul_comm _ _)

theorem covariance_linear (f g h : Test) (a : ℝ) :
    q (a • f + g) h = a * q f h + q g h := by
  apply tendsto_nhds_unique (mixed_moment_limit hj (a • f + g) h)
  refine (((mixed_moment_limit hj f h).const_mul a).add (mixed_moment_limit hj g h)).congr
    fun n => ?_
  rw [← integral_const_mul, ← integral_add Integrable.of_finite Integrable.of_finite]
  apply integral_congr_ae
  filter_upwards with M
  have he : fluctuation M (a • f + g) = a * fluctuation M f + fluctuation M g := by
    change statistic M (a • f + g) = a * statistic M f + statistic M g
    rw [map_add, map_smul, smul_eq_mul]
  rw [he, add_mul, mul_assoc]

end AlternatingHeight

/-! ## The Dirichlet principle in the liquid region -/

open AlternatingHeight (Test square liquid liquid_subset IsDirichletCovariance JointLimit
  objectives covariance_nonneg covariance_symm covariance_linear)

namespace ASMFluctuations.Bridge

def restrict {f : FieldOnPlane} (hf : test f) : Test :=
  ⟨fun z => f z, hf.1.comp continuous_subtype_val⟩

theorem energy_eq (c e w : FieldOnPlane) :
    energy c (-e) w = ∫ z in liquid, AlternatingHeight.density c e w z := by
  have h : fderiv ℝ (-e) = -fderiv ℝ e := funext fun _ => fderiv_neg
  simp only [energy, matrix_quad, h, fderiv_neg, grad_eq, AlternatingHeight.density,
    AlternatingHeight.stiffness]
  rfl

/-- The two problems have exactly the same attainable values. -/
theorem trials {f : FieldOnPlane} {F : Test} (hf : ∀ z : ↥square, F z = f z)
    (c e : FieldOnPlane) : trialValues c (-e) f = objectives c e F := by
  have hL (w : FieldOnPlane) :
      L f w = ∫ z in liquid, AlternatingHeight.extend F z * w z := by
    refine setIntegral_congr_fun AlternatingHeight.measurable_liquid fun z hz => ?_
    rw [AlternatingHeight.extend, dite_eq_left (liquid_subset hz), hf]
  simp only [trialValues, objectives, hL, energy_eq]
  rfl

variable {c e : FieldOnPlane} {q : Test → Test → ℝ} (hq : IsDirichletCovariance c e q)
include hq

theorem variance_eq {f : FieldOnPlane} {F : Test} (hf : ∀ z : ↥square, F z = f z) :
    V c (-e) f = q F F := by
  rw [V, trials hf]
  have hv := hq.2.2.1 F
  exact hv.csSup_eq hv.nonempty

theorem covariance_eq {f g : FieldOnPlane} {F G : Test} (hf : ∀ z : ↥square, F z = f z)
    (hg : ∀ z : ↥square, G z = g z) : Q c (-e) f g = q F G := by
  have hp (z : ↥square) : (F + G) z = (f + g) z := by simp [hf, hg]
  have hm (z : ↥square) : (F - G) z = (f - g) z := by simp [hf, hg]
  rw [Q, variance_eq hq hp, variance_eq hq hm, hq.2.2.2 F G]
  ring

theorem quadratic (hj : ∀ k : ℕ, ∀ fs : Fin k → Test, JointLimit fs q) :
    finiteNonnegativeQuadratic c (-e) := by
  have h (f g : FieldOnPlane) (hf : test f) (hg : test g) :
      Q c (-e) f g = q (restrict hf) (restrict hg) :=
    covariance_eq hq (fun _ => rfl) (fun _ => rfl)
  refine ⟨?_, ?_, ?_⟩
  · intro f hf
    have ht (z : ↥square) : restrict hf z = f z := rfl
    rw [variance_eq hq ht, trials ht, h f f hf hf]
    exact ⟨hq.2.2.1 _, covariance_nonneg hj _, rfl⟩
  · intro f g hf hg
    rw [h f g hf hg, h g f hg hf, covariance_symm hj]
  · intro f g k hf hg hk a
    have hs (z : ↥square) : (a • restrict hf + restrict hg) z = (a • f + g) z := rfl
    rw [covariance_eq hq hs (show ∀ z : ↥square, restrict hk z = k z from fun _ => rfl),
      h f k hf hk, h g k hg hk, covariance_linear hj]

end ASMFluctuations.Bridge
