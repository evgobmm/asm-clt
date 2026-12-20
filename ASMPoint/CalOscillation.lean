module

public import ASMPoint.CalWave

/-! Prescribe a direction and adjust the frequency of the carrier to suppress
the gradient of the envelope. Both tests remain in the original support. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ASM.Paper.Surface Finset
open scoped Topology Classical BigOperators
namespace AlternatingHeight.Point.Cell.Cal
open Heat Moves

open scoped ContDiff
variable {Ω : Set Plane} {φ η τ : Plane → ℝ} {z : Plane}
  {b k c ε : ℝ}

theorem normalized_size (h : size φ = c^2) (hc : 0 < c) :
    size (rescale c⁻¹ φ) = 1 := by
  simp only [size,rescale,mul_pow,integral_const_mul]
  rw [show (∫ x, φ x ^ 2) = c^2 from h]
  field_simp

theorem normalized_gradient (h : Effective.Test Ω φ) (hη : ContDiff ℝ ∞ η)
    (hk : 0 < k) (hc : 0 < c) (ξ : Plane)
    (hd : ∀ x, grad η x = (k * τ x) • ξ) (x : Plane) :
    grad (rescale (k*c)⁻¹ (φ*η)) x - rescale c⁻¹ (φ*τ) x • ξ =
      ((k*c)⁻¹ * η x) • grad φ x := by
  rw [grad_rescale (h.mul hη),grad_mul h hη,hd,smul_add,smul_smul,smul_smul,smul_smul]
  rw [show (k*c)⁻¹ * φ x * (k * τ x) = rescale c⁻¹ (φ*τ) x by
    simp only [rescale,Pi.mul_apply]; field_simp]
  abel

theorem waves (h : Effective.Test Ω φ) (hz : φ z ≠ 0) (ξ : Plane) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ ε > (0:ℝ), ∃ f a : Plane → ℝ,
      Effective.Test Ω f ∧ Effective.Test Ω a ∧ size a = 1 ∧ (∀ x, |a x| ≤ B) ∧
      ∀ x, ‖grad f x - a x • ξ‖ ≤ ε := by
  obtain ⟨F,hF,hf⟩ := Edge.test_bound h
  obtain ⟨D,hD,hd⟩ := grad_bound h
  let b := Real.sqrt (size φ / 2)
  have hb : 0 < b := Real.sqrt_pos.mpr (half_pos (size_pos h hz))
  refine ⟨b⁻¹ * F,by positivity,fun ε he => ?_⟩
  let k := (D+1)/(ε*b)
  have hk : 0 < k := by unfold k; positivity
  obtain ⟨η,τ,hη,hτ,hη',hτ',ht,hm⟩ := phase h k ξ
  let c := Real.sqrt (size (φ * τ))
  have hbc : b ≤ c := Real.sqrt_le_sqrt hm
  have hc := hb.trans_le hbc
  let a := rescale c⁻¹ (φ * τ)
  let f := rescale (k*c)⁻¹ (φ * η)
  refine ⟨f,a,rescale_test (h.mul hη) _,rescale_test (h.mul hτ) _,
    normalized_size (Real.sq_sqrt ((half_pos (size_pos h hz)).le.trans hm)).symm hc,?_,?_⟩
  · intro x
    rw [show a x = c⁻¹ * (φ x * τ x) from rfl,abs_mul,abs_of_pos (by positivity : 0 < c⁻¹),abs_mul]
    exact mul_le_mul (inv_anti₀ hb hbc)
      ((mul_le_of_le_one_right (abs_nonneg _) (hτ' x)).trans (hf x)) (by positivity) (by positivity)
  intro x
  unfold f a
  rw [normalized_gradient h hη hk hc ξ ht,norm_smul,Real.norm_eq_abs,abs_mul,
    abs_of_pos (by positivity : 0 < (k*c)⁻¹)]
  refine (mul_le_mul (mul_le_of_le_one_right (by positivity) (hη' x)) (hd x)
    (norm_nonneg _) (by positivity)).trans ?_
  rw [inv_mul_le_iff₀ (by positivity)]
  apply le_trans (b := k * b * ε)
  · unfold k
    field_simp
    linarith
  gcongr

end AlternatingHeight.Point.Cell.Cal
