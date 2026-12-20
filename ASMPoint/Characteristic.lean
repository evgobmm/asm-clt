module

public import ASMPoint.Statement
public import ASMCLT.Heat.NearPair

/-! The integrating factor in Lemma 12.1 for arbitrary scalar observables on ASMs. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Complex
open scoped Topology Classical

namespace AlternatingHeight.Point
open Heat (wave norm_wave)

abbrev Observable := ∀ n, ASM n → ℝ

def second (X : Observable) (n : ℕ) : ℝ :=
  ∫ M, (X n M) ^ 2 ∂uniform n

def characteristic (X : Observable) (n : ℕ) (t : ℝ) : ℂ :=
  ∫ M, wave t (X n M) ∂uniform n

def steinError (X : Observable) (v : ℝ) (n : ℕ) (t : ℝ) : ℂ :=
  (∫ M, (X n M : ℂ) * wave t (X n M) ∂uniform n) -
    I * t * v * characteristic X n t

private theorem deriv_characteristic (X : Observable) (n : ℕ) (t : ℝ) :
    HasDerivAt (characteristic X n)
      (I * ∫ M, (X n M : ℂ) * wave t (X n M) ∂uniform n) t := by
  rw [← integral_const_mul]
  unfold characteristic
  simp only [integral_fintype Integrable.of_finite]
  apply HasDerivAt.fun_sum
  intro M _
  apply HasDerivAt.const_smul
  unfold wave
  convert (((hasDerivAt_id' t).ofReal_comp.mul_const (X n M : ℂ)).mul_const I).cexp
    using 1
  push_cast
  ring

private def factor (v t : ℝ) : ℂ := exp ((v : ℂ) * t ^ 2 / 2)

private theorem deriv_corrected (X : Observable) (v : ℝ) (n : ℕ) (t : ℝ) :
    HasDerivAt (fun s => factor v s * characteristic X n s)
      (factor v t * I * steinError X v n t) t := by
  have h := (((((hasDerivAt_id' t).ofReal_comp.pow 2).const_mul (v : ℂ)).div_const
    2).cexp).mul (deriv_characteristic X n t)
  unfold factor steinError
  convert h using 1
  simp only [Pi.pow_apply, ofReal_one, Nat.cast_ofNat]
  ring_nf
  simp only [I_sq]
  ring

private theorem continuous_error (X : Observable) (v : ℝ) (n : ℕ) : Continuous (steinError X v n) := by
  unfold steinError characteristic wave
  simp only [integral_fintype Integrable.of_finite]
  fun_prop

private theorem norm_error (X : Observable) (v : ℝ) (n : ℕ) (t : ℝ) :
    ‖steinError X v n t‖ ≤ (1 + second X n) + ‖I * t * v‖ := by
  unfold steinError
  apply (norm_sub_le ..).trans
  apply add_le_add
  · apply (norm_integral_le_integral_norm _).trans
    have h : (∫ M, (1 + (X n M)^2) ∂uniform n) = 1 + second X n := by
      rw [integral_add Integrable.of_finite Integrable.of_finite]
      simp [second]
    rw [← h]
    apply integral_mono Integrable.of_finite Integrable.of_finite
    intro M
    simp only [norm_mul, norm_real, Real.norm_eq_abs, norm_wave, mul_one]
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (X n M + 1), sq_nonneg (X n M - 1)]
  · rw [norm_mul]
    apply mul_le_of_le_one_right (norm_nonneg _)
    unfold characteristic
    exact (norm_integral_le_integral_norm _).trans (by simp)

theorem characteristic_of_stein {X : Observable} {v : ℝ}
    (hv : Tendsto (fun n => second X n) atTop (𝓝 v))
    (hs : ∀ t, Tendsto (fun n => steinError X v n t) atTop (𝓝 0)) (t : ℝ) :
    Tendsto (fun n => characteristic X n t) atTop
      (𝓝 (exp (-(v : ℂ) * t ^ 2 / 2))) := by
  obtain ⟨C, hC⟩ := hv.bddAbove_range
  let d (n : ℕ) (s : ℝ) := factor v s * I * steinError X v n s
  let b (s : ℝ) := ‖factor v s * I‖ * (1 + C + ‖I * s * v‖)
  have hc (n) : Continuous (d n) := by
    have := continuous_error X v n
    unfold d factor
    fun_prop
  have hi : Tendsto (fun n => ∫ s in (0:ℝ)..t, d n s) atTop
      (𝓝 (∫ _s in (0:ℝ)..t, (0:ℂ))) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (F := d)
      (f := fun _ => (0:ℂ)) b (Eventually.of_forall fun n => (hc n).aestronglyMeasurable) ?_
      ((show Continuous b by unfold b factor; fun_prop).intervalIntegrable ..) ?_
    · filter_upwards with n
      filter_upwards with s
      intro _
      unfold d b
      rw [norm_mul]
      have hvn : second X n ≤ C := hC (Set.mem_range_self n)
      exact mul_le_mul_of_nonneg_left ((norm_error X v n s).trans (by gcongr)) (norm_nonneg _)
    · filter_upwards with s
      intro _
      simpa only [mul_zero] using (hs s).const_mul (factor v s * I)
  have hft (n) : (∫ s in (0:ℝ)..t, d n s) =
      factor v t * characteristic X n t - 1 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ => deriv_corrected X v n s) ((hc n).intervalIntegrable ..)]
    simp [characteristic, factor, wave]
  simp only [hft, intervalIntegral.integral_zero] at hi
  have hm : Tendsto (fun n => factor v t * characteristic X n t) atTop (𝓝 1) := by
    simpa only [sub_add_cancel, zero_add] using hi.add_const 1
  have hn : factor v t ≠ 0 := exp_ne_zero _
  rw [neg_mul, neg_div, exp_neg]
  change Tendsto _ _ (𝓝 (factor v t)⁻¹)
  simpa only [← mul_assoc, inv_mul_cancel₀ hn, one_mul, mul_one] using
    hm.const_mul ((factor v t)⁻¹)

end AlternatingHeight.Point
