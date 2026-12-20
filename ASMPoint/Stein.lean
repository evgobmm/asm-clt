module

public import ASMPoint.Limit

/-! A real-variable Stein criterion. Only the increment bounds used by
the equation on rises are required, with explicit slope and Taylor constants. -/

@[expose] public section
noncomputable section
open Filter MeasureTheory ProbabilityTheory Complex
open scoped Topology Classical

namespace AlternatingHeight.Point
open Heat (wave norm_wave wave_taylor)

structure SmoothProbe (P D : ℝ → ℝ) (K : ℝ) : Prop where
  nonneg : 0 ≤ K
  increasing : Monotone P
  lip : ∀ x y, |P y - P x| ≤ K * |y - x|
  bound : ∀ x, |D x| ≤ K
  taylor : ∀ x y, |P y - P x - (y - x) * D x| ≤ K * (y - x) ^ 2

def residual (X : Observable) (v : ℝ) (P D : ℝ → ℝ) (n : ℕ) : ℝ :=
  (∫ M, X n M * P (X n M) ∂uniform n) - v * ∫ M, D (X n M) ∂uniform n

def Stein (X : Observable) (v : ℝ) : Prop :=
  ∀ P D K, SmoothProbe P D K → Tendsto (residual X v P D) atTop (𝓝 0)

theorem linear_probe : SmoothProbe id (fun _ => 1) 1 :=
  ⟨by norm_num, monotone_id, by simp, by simp, by simp [sq_nonneg]⟩

theorem Stein.second_moment {X : Observable} {v : ℝ} (h : Stein X v) :
    Tendsto (second X) atTop (𝓝 v) := by
  have hm := (h _ _ _ linear_probe).add_const v
  unfold second
  simpa [residual, second, pow_two] using hm

theorem wave_lip (t x y : ℝ) :
    ‖wave t y - wave t x‖ ≤ |t| * |y - x| := by
  have h : wave t y = exp (I * (↑(t*(y-x)) : ℂ)) * wave t x := by
    unfold wave
    rw [← exp_add]
    congr 1
    push_cast
    ring
  rw [h, ← sub_one_mul, norm_mul, norm_wave, mul_one, ← abs_mul]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

variable (L : ℂ →L[ℝ] ℝ) (t : ℝ)

def riseProbe (x : ℝ) := L (wave t x) + |t| * x

def riseSlope (x : ℝ) := L (I * t * wave t x) + |t|

theorem projected_probe (hL : ∀ z, |L z| ≤ ‖z‖) :
    SmoothProbe (riseProbe L t) (riseSlope L t) (2 * |t| + t ^ 2) := by
  have h (x y : ℝ) : |L (wave t y) - L (wave t x)| ≤ |t| * |y-x| := by
    rw [← map_sub]
    exact (hL _).trans (wave_lip ..)
  constructor
  · positivity
  · intro x y hxy
    have hb := (abs_le.mp (h x y)).1
    rw [abs_of_nonneg (sub_nonneg.mpr hxy)] at hb
    unfold riseProbe
    linarith
  · intro x y
    simp only [riseProbe, add_sub_add_comm, ← mul_sub]
    apply (abs_add_le ..).trans
    rw [abs_mul, abs_abs]
    nlinarith [h x y, mul_nonneg (sq_nonneg t) (abs_nonneg (y-x))]
  · intro x
    apply (abs_add_le ..).trans
    have hb := hL (I * t * wave t x)
    rw [norm_mul, norm_mul, norm_I, norm_wave, norm_real, Real.norm_eq_abs] at hb
    rw [abs_abs]
    nlinarith [sq_nonneg t]
  · intro x y
    have he : riseProbe L t y - riseProbe L t x - (y-x) * riseSlope L t x =
        L (wave t y - wave t x - I * t * (↑(y-x) : ℂ) * wave t x) := by
      have hm : I * t * (↑(y-x) : ℂ) * wave t x = (y-x) • (I * t * wave t x) := by
        rw [real_smul]
        ring
      rw [hm, map_sub, map_sub, map_smul, smul_eq_mul]
      unfold riseProbe riseSlope
      ring
    rw [he]
    apply (hL _).trans ((wave_taylor ..).trans _)
    nlinarith [mul_nonneg (abs_nonneg t) (sq_nonneg (y-x)), mul_nonneg (sq_nonneg t) (sq_nonneg (y-x))]

theorem projection_identity (X : Observable) (v : ℝ) (n : ℕ) :
    L (steinError X v n t) =
      residual X v (riseProbe L t) (riseSlope L t) n - |t| * (second X n - v) := by
  have ha (M : ASM n) : (X n M : ℂ) * wave t (X n M) = X n M • wave t (X n M) :=
    (real_smul ..).symm
  have hb (M : ASM n) : I * t * v * wave t (X n M) = v • (I * t * wave t (X n M)) := by
    rw [real_smul]
    ring
  unfold steinError characteristic residual second riseProbe riseSlope
  rw [← integral_const_mul, map_sub, ← L.integral_comp_comm Integrable.of_finite,
    ← L.integral_comp_comm Integrable.of_finite]
  simp only [ha, hb, map_smul, smul_eq_mul, mul_add]
  rw [integral_add Integrable.of_finite Integrable.of_finite,
    integral_add Integrable.of_finite Integrable.of_finite, integral_const_mul]
  have hm (M : ASM n) : X n M * (|t| * X n M) = |t| * (X n M)^2 := by ring
  simp only [hm, integral_const_mul, integral_const, probReal_univ, one_smul]
  ring

theorem Stein.complex_error {X : Observable} {v : ℝ} (h : Stein X v) (t : ℝ) :
    Tendsto (fun n => steinError X v n t) atTop (𝓝 0) := by
  have hp (L : ℂ →L[ℝ] ℝ) (hL : ∀ z, |L z| ≤ ‖z‖) :
      Tendsto (fun n => L (steinError X v n t)) atTop (𝓝 0) := by
    simp_rw [projection_identity]
    simpa only [sub_self, mul_zero, sub_zero] using
      (h _ _ _ (projected_probe L t hL)).sub
        ((h.second_moment.sub_const v).const_mul |t|)
  have hr := hp reCLM abs_re_le_norm
  have hi := hp imCLM abs_im_le_norm
  have hc := (continuous_ofReal.continuousAt.tendsto.comp hr).add
    ((continuous_ofReal.continuousAt.tendsto.comp hi).mul_const I)
  simpa [Function.comp_def] using hc

theorem Stein.gaussian {X : Observable} {v : ℝ} (h : Stein X v) (hv : 0 ≤ v) :
    GaussianLimit X v :=
  gaussian_of_stein hv h.second_moment h.complex_error

end AlternatingHeight.Point
