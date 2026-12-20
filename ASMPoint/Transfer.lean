module

public import ASMPoint.Stein

/-! Stability under the mean-square approximation in (13.2). -/

@[expose] public section
noncomputable section
open Filter MeasureTheory ProbabilityTheory Complex Finset
open scoped Topology Classical

namespace AlternatingHeight.Point

def Close (X Y : Observable) : Prop := Tendsto (second (X-Y)) atTop (𝓝 0)

theorem second_nonneg (X : Observable) (n : ℕ) : 0 ≤ second X n :=
  integral_nonneg fun _ => sq_nonneg _

theorem mean_schwarz {n : ℕ} (g a b : ASM n → ℝ)
    (ha : ∀ M, 0 ≤ a M) (hb : ∀ M, 0 ≤ b M)
    (h : ∀ M, g M ^ 2 ≤ a M * b M) :
    (∫ M, g M ∂uniform n)^2 ≤ (∫ M, a M ∂uniform n) * ∫ M, b M ∂uniform n := by
  simp only [uniformIntegral, div_pow, div_mul_div_comm, sq (↑(Fintype.card _) : ℝ)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun i _ => ha i) (fun i _ => hb i) (fun i _ => h i)

theorem second_sub_bound (X Y : Observable) (n : ℕ) :
    (second X n - second Y n)^2 ≤ second (X-Y) n * (2 * second (X-Y) n + 8 * second Y n) := by
  unfold second
  rw [← integral_sub Integrable.of_finite Integrable.of_finite, ← integral_const_mul,
    ← integral_const_mul, ← integral_add Integrable.of_finite Integrable.of_finite]
  apply mean_schwarz _ _ _ (fun _ => sq_nonneg _) (fun _ => by positivity)
  intro M
  simp only [Pi.sub_apply]
  have h := mul_nonneg (sq_nonneg (X n M-Y n M)) (sq_nonneg (X n M-3*Y n M))
  linarith

theorem characteristic_sub_bound (X Y : Observable) (n : ℕ) (t : ℝ) :
    ‖characteristic X n t - characteristic Y n t‖ ^ 2 ≤ second (X - Y) n * t^2 := by
  unfold characteristic
  rw [← integral_sub Integrable.of_finite Integrable.of_finite]
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_integral_norm _) 2).trans
  have h : (∫ _M : ASM n, t^2 ∂uniform n) = t^2 := by simp
  refine (mean_schwarz _ (fun M => ((X - Y) n M)^2) (fun _ => t^2)
    (fun _ => sq_nonneg _) (fun _ => sq_nonneg _) ?_).trans (le_of_eq (congrArg _ h))
  intro M
  exact (pow_le_pow_left₀ (norm_nonneg _) (wave_lip t (Y n M) (X n M)) 2).trans
    (le_of_eq (by simp only [mul_pow, sq_abs, Pi.sub_apply]; ring))

theorem small_of_sq {E : Type} [NormedAddCommGroup E] {f : ℕ → E} {g : ℕ → ℝ}
    (h : ∀ n, ‖f n‖ ^ 2 ≤ g n) (hg : Tendsto g atTop (𝓝 0)) :
    Tendsto f atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero (fun _ => norm_nonneg _) (fun n => (Real.le_sqrt_of_sq_le (h n)))
  simpa using hg.sqrt

theorem Close.second_moment {X Y : Observable} {v : ℝ} (h : Close X Y)
    (hy : Tendsto (second Y) atTop (𝓝 v)) :
    Tendsto (second X) atTop (𝓝 v) := by
  have hs : Tendsto (fun n => second X n - second Y n) atTop (𝓝 0) := by
    unfold Close at h
    apply small_of_sq (g := fun n => second (X-Y) n * (2 * second (X-Y) n + 8 * second Y n))
    · intro n
      simpa only [Real.norm_eq_abs, sq_abs] using second_sub_bound X Y n
    · simpa only [zero_mul] using h.mul ((h.const_mul 2).add (hy.const_mul 8))
  simpa only [sub_add_cancel, zero_add] using hs.add hy

theorem Close.gaussian_of_stein {X Y : Observable} {v : ℝ} (h : Close X Y)
    (hy : Stein Y v) (hv : 0 ≤ v) : GaussianLimit X v := by
  refine ⟨weak_of_characteristic hv ?_, h.second_moment hy.second_moment⟩
  intro t
  have hc : Tendsto (fun n => characteristic X n t - characteristic Y n t) atTop (𝓝 0) := by
    unfold Close at h
    apply small_of_sq (fun n => characteristic_sub_bound X Y n t)
    simpa only [zero_mul] using h.mul_const (t^2)
  simpa only [sub_add_cancel, zero_add] using
    hc.add (characteristic_of_stein hy.second_moment hy.complex_error t)

theorem limit_of_approximation {x : ℕ → Plane} {v : ℝ} {W : Observable}
    (h : Close (observation x) W) (hw : Stein W v) (hv : 0 ≤ v) : PointLimit x v :=
  pointLimit_iff.mpr (h.gaussian_of_stein hw hv)

end AlternatingHeight.Point
