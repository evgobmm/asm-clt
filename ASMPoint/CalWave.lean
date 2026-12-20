module

public import ASMPoint.CalEnergy

/-! A single real wave with a uniformly nonvanishing leading term. The two
phases have complementary masses, so the larger one can be normalized
without a Fourier decay estimate. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ASM.Paper.Surface Finset
open scoped Topology Classical BigOperators
namespace AlternatingHeight.Point.Cell.Cal
open Heat Moves

open scoped ContDiff
variable {Ω : Set Plane} {φ η : Plane → ℝ} {z : Plane}

def size (φ : Plane → ℝ) := ∫ x, (φ x)^2

theorem size_integrable (h : Effective.Test Ω φ) : Integrable (fun x => φ x ^ 2) := by
  simp_rw [sq]
  exact (h.1.continuous.mul h.1.continuous).integrable_of_hasCompactSupport
    h.2.1.mul_right

theorem size_pos (h : Effective.Test Ω φ) (hz : φ z ≠ 0) : 0 < size φ := by
  apply Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
    (h.1.continuous.pow 2) _ (fun x => sq_nonneg _) (pow_ne_zero 2 hz)
  simp_rw [sq]
  exact h.2.1.mul_right

theorem size_on (h : Effective.Test Ω φ) : size φ = ∫ x in Ω, φ x ^ 2 :=
  (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
    rw [h.out hx,zero_pow (by decide : 2 ≠ 0)]).symm

def rescale (c : ℝ) (f : Plane → ℝ) := fun x => c * f x

theorem rescale_test (h : Effective.Test Ω φ) (c : ℝ) : Effective.Test Ω (rescale c φ) := by
  rw [show rescale c φ = φ * (fun _ => c) by funext x; exact mul_comm ..]
  exact h.mul contDiff_const

theorem grad_rescale (h : Effective.Test Ω φ) (c : ℝ) (x : Plane) :
    grad (rescale c φ) x = c • grad φ x := by
  unfold rescale
  rw [grad,fderiv_const_mul (h.1.differentiable (by simp) x)]
  ext <;> simp [grad]

theorem grad_mul (h : Effective.Test Ω φ) (hη : ContDiff ℝ ∞ η) (x : Plane) :
    grad (φ * η) x = φ x • grad η x + η x • grad φ x := by
  ext <;> simp [grad,fderiv_mul (h.1.differentiable (by simp) x) (hη.differentiable (by simp) x)]

theorem grad_bound (h : Effective.Test Ω φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖grad φ x‖ ≤ C := by
  obtain ⟨C,hc⟩ := h.regular
  refine ⟨C,hc.pos,fun x => ?_⟩
  rw [grad,Prod.norm_def]
  exact max_le
    (((fderiv ℝ φ x).le_opNorm _).trans (by simpa [Prod.norm_def] using hc.bound x))
    (((fderiv ℝ φ x).le_opNorm _).trans (by simpa [Prod.norm_def] using hc.bound x))

theorem phase (h : Effective.Test Ω φ) (k : ℝ) (ξ : Plane) :
    ∃ η τ : Plane → ℝ, ContDiff ℝ ∞ η ∧ ContDiff ℝ ∞ τ ∧
      (∀ x, |η x| ≤ 1) ∧ (∀ x, |τ x| ≤ 1) ∧ (∀ x, grad η x = (k * τ x) • ξ) ∧
      size φ / 2 ≤ size (φ * τ) := by
  let L := (k * ξ.1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
    (k * ξ.2) • ContinuousLinearMap.snd ℝ ℝ ℝ
  let a := fun x => Real.sin (L x)
  let b := fun x => Real.cos (L x)
  have ha : ContDiff ℝ ∞ a := L.contDiff.sin
  have hb : ContDiff ℝ ∞ b := L.contDiff.cos
  have hs : size (φ * b) + size (φ * (-a)) = size φ := by
    unfold size
    rw [← integral_add (size_integrable (h.mul hb)) (size_integrable (h.mul (ψ := -a) ha.neg))]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by
      simp only [Pi.mul_apply,Pi.neg_apply,a,b,mul_pow,neg_sq,← mul_add,
        Real.cos_sq_add_sin_sq,mul_one]
  by_cases hu : size φ / 2 ≤ size (φ * b)
  · refine ⟨a,b,ha,hb,fun x => Real.abs_sin_le_one _,fun x => Real.abs_cos_le_one _,?_,hu⟩
    intro x
    have hd := L.differentiableAt (x := x)
    unfold a
    rw [grad,fderiv_sin hd,L.fderiv]
    ext <;> simp [b,L] <;> ring
  refine ⟨b,-a,hb,ha.neg,fun x => Real.abs_cos_le_one _,?_,?_,by linarith only [hs,hu]⟩
  · intro x
    simpa [a] using Real.abs_sin_le_one (L x)
  intro x
  have hd := L.differentiableAt (x := x)
  unfold b
  rw [grad,fderiv_cos hd,L.fderiv]
  ext <;> simp [a,L] <;> ring

end AlternatingHeight.Point.Cell.Cal
