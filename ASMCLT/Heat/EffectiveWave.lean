module

public import ASMCLT.Heat.EffectivePositive
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

@[expose] public section

/-! Test a quadratic form with the two real phases of the same wave.
The cross terms cancel pointwise, so all that remains is a scalar
sign test on the coefficient of the frequency squared. -/

noncomputable section
open Finset Filter MeasureTheory Module
open scoped Classical Topology ContDiff

namespace AlternatingHeight.Heat.Effective

variable {X D : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {Ω : Set X} {φ : X → ℝ} [Fintype D] {A : X → D → D → ℝ} (e : Basis D ℝ X)

def quad (A : D → D → ℝ) (ξ : D → ℝ) := ∑ a, ∑ b, A a b * (ξ a * ξ b)

def grad (φ : X → ℝ) (x : X) (a : D) := fderiv ℝ φ x (e a)

def energy (μ : Measure X) (A : X → D → D → ℝ) (φ : X → ℝ) :=
  ∫ x, quad (A x) (grad e φ x) ∂μ

omit [BorelSpace X] [IsFiniteMeasure μ] [FiniteDimensional ℝ X] [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem quad_integrable (hi : ∀ a b, Integrable (fun x => A x a b) μ) (ξ : D → ℝ) :
    Integrable (fun x => quad (A x) ξ) μ :=
  integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    (hi i j).mul_const _

omit [FiniteDimensional ℝ X] [IsFiniteMeasure μ] [Fintype D] in
theorem grad_mem (h : Test Ω φ) (a b : D) :
    MemLp (fun x => grad e φ x a * grad e φ x b) ⊤ μ := by
  have hd (a : D) : Continuous (fun x => grad e φ x a) :=
    (h.1.continuous_fderiv (by simp)).clm_apply continuous_const
  exact ((hd a).mul (hd b)).memLp_top_of_hasCompactSupport
    (h.2.1.fderiv_apply ℝ (e a)).mul_right μ

omit [FiniteDimensional ℝ X] [IsFiniteMeasure μ] in
theorem grad_integrable (hi : ∀ a b, Integrable (fun x => A x a b) μ)
    (h : Test Ω φ) : Integrable (fun x => quad (A x) (grad e φ x)) μ :=
  integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    (hi i j).mul_of_top_left (grad_mem e h i j)

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
theorem Test.mul {ψ : X → ℝ} (h : Test Ω φ) (hd : ContDiff ℝ ∞ ψ) :
    Test Ω (φ * ψ) :=
  ⟨h.1.mul hd,h.2.1.mul_right,tsupport_mul_subset_left.trans h.2.2⟩

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
theorem wave_point (h : Test Ω φ) (x : X) (L : X →L[ℝ] ℝ) (A : D → D → ℝ) :
    quad A (grad e (φ * fun z => Real.sin (L z)) x) +
    quad A (grad e (φ * fun z => Real.cos (L z)) x) =
    quad A (grad e φ x) + φ x ^ 2 * quad A (fun a => L (e a)) := by
  have hd := h.1.differentiable (by simp) x
  have hl := L.differentiableAt (x := x)
  simp only [quad,grad,fderiv_mul hd hl.sin,fderiv_mul hd hl.cos,fderiv_sin hl,fderiv_cos hl,
    L.fderiv,add_apply,smul_apply,
    smul_eq_mul,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  linear_combination (A i j * (fderiv ℝ φ x (e i) * fderiv ℝ φ x (e j) +
    φ x ^ 2 * L (e i) * L (e j))) * Real.sin_sq_add_cos_sq (L x)

private theorem leading_nonneg {x y : ℝ} (h : ∀ k : ℝ, 0 ≤ x + k^2 * y) : 0 ≤ y := by
  by_contra! hy
  have hn := h (√((|x|+1)/(-y)))
  rw [Real.sq_sqrt (div_nonneg (by positivity) (neg_nonneg.mpr hy.le)),div_neg,neg_mul,div_mul_cancel₀ _ hy.ne] at hn
  linarith only [hn,le_abs_self x]

omit [IsFiniteMeasure μ] in
theorem wave_nonneg (hi : ∀ a b, Integrable (fun x => A x a b) μ)
    (he : ∀ ψ, Test Ω ψ → 0 ≤ energy e μ A ψ) (h : Test Ω φ) (ξ : D → ℝ) :
    0 ≤ ∫ x, φ x ^ 2 * quad (A x) ξ ∂μ := by
  apply leading_nonneg (x := energy e μ A φ)
  intro k
  let L := (e.constr ℝ (fun a => k * ξ a)).toContinuousLinearMap
  have hl (a : D) : L (e a) = k * ξ a := e.constr_basis ℝ _ a
  have hs := h.mul (L.contDiff.sin)
  have hc := h.mul (L.contDiff.cos)
  have hp := add_nonneg (he _ hs) (he _ hc)
  have hu : Integrable (fun x => φ x ^ 2 * quad (A x) ξ) μ := by
    have hm : MemLp (fun x => φ x ^ 2) ⊤ μ := (h.1.continuous.pow 2).memLp_top_of_hasCompactSupport
      (by rw [sq]; exact h.2.1.mul_right) μ
    exact (quad_integrable hi ξ).mul_of_top_right hm
  apply hp.trans_eq
  unfold energy
  rw [← integral_add (grad_integrable e hi hs) (grad_integrable e hi hc),
    ← integral_const_mul,← integral_add (grad_integrable e hi h) (hu.const_mul (k^2))]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [wave_point e h x L]
  simp only [hl,quad,mul_sum]
  congr 1
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem ae_positive (ho : IsOpen Ω) (hi : ∀ a b, Integrable (fun x => A x a b) μ)
    (he : ∀ ψ, Test Ω ψ → 0 ≤ energy e μ A ψ) :
    ∀ᵐ x ∂μ, x ∈ Ω → ∀ ξ, 0 ≤ quad (A x) ξ := by
  have hp (ξ : D → ℝ) : ∀ᵐ x ∂μ, x ∈ Ω → 0 ≤ quad (A x) ξ :=
    bump_nonneg ho (quad_integrable hi ξ) fun _ h => wave_nonneg e hi he h ξ
  have hd := TopologicalSpace.denseRange_denseSeq (D → ℝ)
  filter_upwards [ae_all_iff.mpr fun n => hp (TopologicalSpace.denseSeq (D → ℝ) n)] with x hx
  intro hΩ ξ
  refine hd.induction_on ξ ?_ fun n => hx n hΩ
  apply isClosed_le continuous_const
  unfold quad
  fun_prop

omit [FiniteDimensional ℝ X] [IsFiniteMeasure μ] in
theorem sub_energy {B : X → D → D → ℝ} (hi : ∀ a b, Integrable (fun x => A x a b) μ)
    (hi' : ∀ a b, Integrable (fun x => B x a b) μ)
    (h : Test Ω φ) : energy e μ (A-B) φ = energy e μ A φ - energy e μ B φ := by
  unfold energy
  rw [← integral_sub (grad_integrable e hi h) (grad_integrable e hi' h)]
  simp only [quad,Pi.sub_apply,sub_mul,sum_sub_distrib]

private theorem quad_polar (A : D → D → ℝ) (i j : D) :
    let z := fun k a : D => if a = k then (1:ℝ) else 0
    quad A (z i + z j) - quad A (z i) - quad A (z j) = A i j + A j i := by
  dsimp only [quad,Pi.add_apply]
  simp [mul_add,mul_ite,sum_add_distrib]
  ring

theorem ae_unique {B : X → D → D → ℝ} (ho : IsOpen Ω)
    (hi : ∀ a b, Integrable (fun x => A x a b) μ) (hi' : ∀ a b, Integrable (fun x => B x a b) μ)
    (hs : ∀ᵐ x ∂μ, x ∈ Ω → ∀ i j, A x i j = A x j i)
    (hs' : ∀ᵐ x ∂μ, x ∈ Ω → ∀ i j, B x i j = B x j i)
    (he : ∀ ψ, Test Ω ψ → energy e μ A ψ = energy e μ B ψ) :
    ∀ᵐ x ∂μ, x ∈ Ω → A x = B x := by
  have hp : ∀ᵐ x ∂μ, x ∈ Ω → ∀ ξ, 0 ≤ quad ((A-B) x) ξ :=
    ae_positive e ho (fun a b => (hi a b).sub (hi' a b)) fun φ h => by
      rw [sub_energy e hi hi' h,he _ h,sub_self]
  have hp' : ∀ᵐ x ∂μ, x ∈ Ω → ∀ ξ, 0 ≤ quad ((B-A) x) ξ :=
    ae_positive e ho (fun a b => (hi' a b).sub (hi a b)) fun φ h => by
      rw [sub_energy e hi' hi h,he _ h,sub_self]
  filter_upwards [hp,hp',hs,hs'] with x h1 h2 h3 h4
  intro hx
  have hz (ξ : D → ℝ) : quad ((A-B) x) ξ = 0 := by
    have ht : quad ((B-A) x) ξ = -quad ((A-B) x) ξ := by
      simp only [quad,Pi.sub_apply,sub_mul,sum_sub_distrib]; ring
    exact le_antisymm (neg_nonneg.mp (ht ▸ h2 hx ξ)) (h1 hx ξ)
  funext i j
  have h := quad_polar ((A-B) x) i j
  simp only [hz] at h
  simp only [Pi.sub_apply,h3 hx j i,h4 hx j i] at h
  linarith only [h]

end AlternatingHeight.Heat.Effective
