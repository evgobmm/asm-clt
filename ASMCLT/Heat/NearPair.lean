module

public import ASMCLT.Reduction
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import ASMCLT.Heat.HeatFlow
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section

noncomputable section
/-! Fixed-frequency integration by parts and the joint fluctuation law. -/

open Filter MeasureTheory ProbabilityTheory Complex
open scoped Topology Classical

namespace AlternatingHeight.Heat

def wave (t x : ℝ) : ℂ := exp (t * x * I)

def characteristic (n : ℕ) (f : Test) (t : ℝ) : ℂ :=
  ∫ M, wave t (score n f M) ∂uniform n

theorem global_of_characteristic
    (hv : ∀ f, Tendsto (fun n => variance n f) atTop (𝓝 (dirichlet f)))
    (hc : ∀ f t, Tendsto (fun n => characteristic n f t) atTop
      (𝓝 (exp (-(dirichlet f : ℂ) * t ^ 2 / 2)))) : GlobalFluctuations := by
  refine ScalarLimit.global ⟨hv, ?_⟩
  intro k fs ν hν L f he
  obtain ⟨U, hu, hw⟩ := mapClusterPt_iff_ultrafilter.mp hν
  apply Measure.ext_of_charFun
  funext t
  have ht := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp hw
    (BoundedContinuousFunction.probCharDual (t • L))
  rw [charFun_map_eq_charFunDual_smul, charFun_gaussianReal]
  apply tendsto_nhds_unique ht
  simp only [Real.coe_toNNReal _ (dirichlet_nonneg f), ofReal_zero, mul_zero, zero_mul,
    zero_sub, ← neg_div, ← neg_mul]
  apply ((hc f t).mono_left hu).congr'
  filter_upwards with n
  change characteristic n f t = charFunDual ((uniform n).map (vector fs)) (t • L)
  rw [charFunDual_apply, integral_map (measurable_of_finite _).aemeasurable
    (Continuous.aestronglyMeasurable (by fun_prop))]
  simp [characteristic, wave, he]

def steinError (n : ℕ) (f : Test) (t : ℝ) : ℂ :=
  (∫ M, (score n f M : ℂ) * wave t (score n f M) ∂uniform n) -
    I * t * dirichlet f * characteristic n f t

@[simp] theorem norm_wave (t x : ℝ) : ‖wave t x‖ = 1 := by
  rw [wave, ← ofReal_mul, norm_exp_ofReal_mul_I]

private theorem deriv_characteristic (n : ℕ) (f : Test) (t : ℝ) :
    HasDerivAt (characteristic n f)
      (I * ∫ M, (score n f M : ℂ) * wave t (score n f M) ∂uniform n) t := by
  rw [← integral_const_mul]
  unfold characteristic
  simp only [integral_fintype Integrable.of_finite]
  apply HasDerivAt.fun_sum
  intro M _
  apply HasDerivAt.const_smul
  unfold wave
  convert (((hasDerivAt_id' t).ofReal_comp.mul_const (score n f M : ℂ)).mul_const I).cexp
    using 1
  push_cast
  ring

private def factor (v t : ℝ) : ℂ := exp ((v : ℂ) * t ^ 2 / 2)

private theorem deriv_corrected (n : ℕ) (f : Test) (t : ℝ) :
    HasDerivAt (fun s => factor (dirichlet f) s * characteristic n f s)
      (factor (dirichlet f) t * I * steinError n f t) t := by
  have h := (((((hasDerivAt_id' t).ofReal_comp.pow 2).const_mul (dirichlet f : ℂ)).div_const
    2).cexp).mul (deriv_characteristic n f t)
  unfold factor steinError
  convert h using 1
  simp only [Pi.pow_apply, ofReal_one, Nat.cast_ofNat]
  ring_nf
  simp only [I_sq]
  ring

private theorem continuous_error (n : ℕ) (f : Test) : Continuous (steinError n f) := by
  unfold steinError characteristic wave
  simp only [integral_fintype Integrable.of_finite]
  fun_prop

private theorem norm_error (n : ℕ) (f : Test) (t : ℝ) :
    ‖steinError n f t‖ ≤ (1 + variance n f) + ‖I * t * dirichlet f‖ := by
  unfold steinError
  apply (norm_sub_le ..).trans
  apply add_le_add
  · apply (norm_integral_le_integral_norm _).trans
    have h : (∫ M, (1 + (score n f M)^2) ∂uniform n) = 1 + variance n f := by
      rw [integral_add Integrable.of_finite Integrable.of_finite]
      simp [variance]
    rw [← h]
    apply integral_mono Integrable.of_finite Integrable.of_finite
    intro M
    simp only [norm_mul, norm_real, Real.norm_eq_abs, norm_wave, mul_one]
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (score n f M + 1), sq_nonneg (score n f M - 1)]
  · rw [norm_mul]
    apply mul_le_of_le_one_right (norm_nonneg _)
    unfold characteristic
    exact (norm_integral_le_integral_norm _).trans (by simp)

theorem characteristic_of_stein {f : Test}
    (hv : Tendsto (fun n => variance n f) atTop (𝓝 (dirichlet f)))
    (hs : ∀ t, Tendsto (fun n => steinError n f t) atTop (𝓝 0)) (t : ℝ) :
    Tendsto (fun n => characteristic n f t) atTop
      (𝓝 (exp (-(dirichlet f : ℂ) * t ^ 2 / 2))) := by
  obtain ⟨C, hC⟩ := hv.bddAbove_range
  let d (n : ℕ) (s : ℝ) := factor (dirichlet f) s * I * steinError n f s
  let b (s : ℝ) := ‖factor (dirichlet f) s * I‖ * (1 + C + ‖I * s * dirichlet f‖)
  have hc (n) : Continuous (d n) := by
    have := continuous_error n f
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
      have hvn : variance n f ≤ C := hC (Set.mem_range_self n)
      exact mul_le_mul_of_nonneg_left ((norm_error n f s).trans (by gcongr)) (norm_nonneg _)
    · filter_upwards with s
      intro _
      simpa only [mul_zero] using (hs s).const_mul (factor (dirichlet f) s * I)
  have hft (n) : (∫ s in (0:ℝ)..t, d n s) =
      factor (dirichlet f) t * characteristic n f t - 1 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ => deriv_corrected n f s) ((hc n).intervalIntegrable ..)]
    simp [characteristic, factor, wave]
  simp only [hft, intervalIntegral.integral_zero] at hi
  have hm : Tendsto (fun n => factor (dirichlet f) t * characteristic n f t) atTop (𝓝 1) := by
    simpa only [sub_add_cancel, zero_add] using hi.add_const 1
  have hn : factor (dirichlet f) t ≠ 0 := exp_ne_zero _
  rw [neg_mul, neg_div, exp_neg]
  change Tendsto _ _ (𝓝 (factor (dirichlet f) t)⁻¹)
  simpa only [← mul_assoc, inv_mul_cancel₀ hn, one_mul, mul_one] using
    hm.const_mul ((factor (dirichlet f) t)⁻¹)

theorem global_of_stein
    (hv : ∀ f, Tendsto (fun n => variance n f) atTop (𝓝 (dirichlet f)))
    (hs : ∀ f t, Tendsto (fun n => steinError n f t) atTop (𝓝 0)) : GlobalFluctuations :=
  global_of_characteristic hv fun f => characteristic_of_stein (hv f) (hs f)

def trialError (n : ℕ) (f : Test) (t : ℝ) (Y : ASM n → ℝ) : ℂ :=
  (∫ M, (Y M : ℂ) * wave t (score n f M) ∂uniform n) -
    I * t * (∫ M, score n f M * Y M ∂uniform n : ℝ) * characteristic n f t

private theorem integral_product_bound {n : ℕ} (X D : ASM n → ℝ) {r : ℝ}
    (hr : 0 < r) (hd : (∫ M, D M ^ 2 ∂uniform n) ≤ r ^ 2) :
    (∫ M, |X M * D M| ∂uniform n) ≤ r * ((∫ M, X M ^ 2 ∂uniform n) + 1) := by
  apply le_of_mul_le_mul_left _ hr
  rw [← integral_const_mul]
  calc
    _ ≤ ∫ M, r ^ 2 * X M ^ 2 + D M ^ 2 ∂uniform n := by
      apply integral_mono Integrable.of_finite Integrable.of_finite
      intro M
      dsimp only
      rw [← abs_of_pos hr, ← abs_mul, abs_le, sq_abs]
      constructor <;> nlinarith [sq_nonneg (r * X M + D M), sq_nonneg (r * X M - D M)]
    _ ≤ _ := by
      rw [integral_add Integrable.of_finite Integrable.of_finite, integral_const_mul]
      linarith

theorem norm_steinError_le_trial {n : ℕ} {f : Test} {t r : ℝ} {Y : ASM n → ℝ}
    (hr : 0 < r) (hd : (∫ M, (score n f M - Y M)^2 ∂uniform n) ≤ r ^ 2) :
    ‖steinError n f t‖ ≤ ‖trialError n f t Y‖ + (r * (1 + 1) +
      |t| * (|dirichlet f - variance n f| + r * (variance n f + 1))) := by
  let X := score n f
  let a := ∫ M, X M * Y M ∂uniform n
  have hc : |dirichlet f - a| ≤ |dirichlet f - variance n f| + r * (variance n f + 1) := by
    apply (abs_sub_le _ (variance n f) _).trans
    apply add_le_add le_rfl
    unfold variance a X
    rw [← integral_sub Integrable.of_finite Integrable.of_finite]
    apply (abs_integral_le_integral_abs).trans
    simpa only [mul_sub, ← sq] using integral_product_bound X (fun M => X M - Y M) hr hd
  apply (norm_le_insert' (steinError n f t) (trialError n f t Y)).trans
  apply add_le_add le_rfl
  have e : steinError n f t - trialError n f t Y =
      (∫ M, ((X M - Y M : ℝ) : ℂ) * wave t (X M) ∂uniform n) -
        I * t * ((dirichlet f - a : ℝ) : ℂ) * characteristic n f t := by
    simp only [steinError, trialError, X, a, ofReal_sub, sub_mul,
      integral_sub Integrable.of_finite Integrable.of_finite]
    ring
  rw [e]
  apply (norm_sub_le ..).trans
  apply add_le_add
  · apply (norm_integral_le_integral_norm _).trans
    simpa [norm_mul, -ofReal_sub] using integral_product_bound (fun _ => 1) (fun M => X M - Y M) hr hd
  · rw [norm_mul]
    apply (mul_le_of_le_one_right (norm_nonneg _) (show ‖characteristic n f t‖ ≤ 1 from
      (norm_integral_le_integral_norm _).trans (by simp))).trans
    simpa [norm_mul, -ofReal_sub] using mul_le_mul_of_nonneg_left hc (abs_nonneg t)

/-- A trial can depend on the board size, the test, the frequency and the tolerance. -/
def OneSquare (f : Test) : Prop :=
  ∀ (t ε : ℝ), 0 < ε → ∀ᶠ n in atTop, ∃ Y : ASM n → ℝ,
    (∫ M, (score n f M - Y M)^2 ∂uniform n) ≤ variance n f - dirichlet f + ε ∧
    ‖trialError n f t Y‖ ≤ ε

theorem OneSquare.variance_lower {f : Test} (h : OneSquare f) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, dirichlet f ≤ variance n f + ε := by
  filter_upwards [h 0 ε hε] with n hY
  obtain ⟨Y, hY, _⟩ := hY
  have hg := (integral_nonneg (fun M => sq_nonneg _)).trans hY
  linarith

theorem OneSquare.variance_limit {f : Test} (h : OneSquare f)
    (hu : ∀ ε > 0, ∀ᶠ n in atTop, variance n f ≤ dirichlet f + ε) :
    Tendsto (fun n => variance n f) atTop (𝓝 (dirichlet f)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hu _ (half_pos hε), h.variance_lower (half_pos hε)] with n hn hg
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

theorem OneSquare.stein_limit {f : Test} (h : OneSquare f)
    (hv : Tendsto (fun n => variance n f) atTop (𝓝 (dirichlet f))) (t : ℝ) :
    Tendsto (fun n => steinError n f t) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := hv.bddAbove_range
  let b (r : ℝ) := r^2/2 + (r * (1 + 1) + |t| * (r^2/2 + r * (C + 1)))
  have hb : Tendsto b (𝓝[>] 0) (𝓝 0) := by
    simpa [b] using (show Continuous b by unfold b; fun_prop).continuousWithinAt
      (x := 0) (s := Set.Ioi 0) |>.tendsto
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨r, hbε, hr⟩ := ((hb.eventually (gt_mem_nhds hε)).and self_mem_nhdsWithin).exists
  have hr : 0 < r := hr
  have hp : 0 < r^2/2 := by positivity
  filter_upwards [h t _ hp, Metric.tendsto_nhds.mp hv _ hp] with n hY hn
  rw [dist_zero_right]
  rw [Real.dist_eq, abs_sub_comm] at hn
  obtain ⟨Y, hd, he⟩ := hY
  have hd' : (∫ M, (score n f M - Y M)^2 ∂uniform n) ≤ r^2 := by
    linarith [(abs_lt.mp hn).1]
  apply (norm_steinError_le_trial hr hd').trans_lt
  apply lt_of_le_of_lt _ hbε
  have hC' : variance n f ≤ C := hC (Set.mem_range_self n)
  unfold b
  gcongr

theorem global_of_trial
    (hu : ∀ f ε, 0 < ε → ∀ᶠ n in atTop, variance n f ≤ dirichlet f + ε)
    (h : ∀ f, OneSquare f) : GlobalFluctuations :=
  global_of_stein (fun f => (h f).variance_limit (hu f))
    (fun f => (h f).stein_limit ((h f).variance_limit (hu f)))

theorem variance_parallelogram (n : ℕ) (f g : Test) :
    variance n (f + g) + variance n (f - g) = 2 * (variance n f + variance n g) := by
  unfold variance
  rw [← integral_add Integrable.of_finite Integrable.of_finite,
    ← integral_add Integrable.of_finite Integrable.of_finite, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with M
  have hp : score n (f+g) M = score n f M + score n g M := map_add (statistic M) _ _
  have hm : score n (f-g) M = score n f M - score n g M := map_sub (statistic M) _ _
  rw [hp, hm]
  ring

/-- It suffices to bound variances from above on a family whose differences
approximate arbitrary continuous tests in the finite-board variances. -/
theorem global_of_cutoff
    (hu : ∀ f ε, 0 < ε → ∃ g k, ∀ᶠ n in atTop,
      variance n g ≤ dirichlet g + ε ∧ variance n k ≤ dirichlet k + ε ∧
      variance n (f - (g - k)) ≤ ε)
    (h : ∀ f, OneSquare f) : GlobalFluctuations := by
  refine global_of_trial ?_ h
  intro f ε hε
  have hp : 0 < ε / 13 := by positivity
  obtain ⟨g, k, hg⟩ := hu f _ hp
  let d := f - (g - k)
  filter_upwards [hg, (h (g + k)).variance_lower hp,
    (h (g - k - d)).variance_lower hp] with n ⟨h₁, h₂, h₃⟩ h₄ h₅
  have e : g - k + d = f := add_sub_cancel _ _
  have hv := variance_parallelogram n (g - k) d
  have hq := parallelogram (g - k) d
  rw [e] at hv hq
  change variance n d ≤ _ at h₃
  linarith only [h₁, h₂, h₃, h₄, h₅, hv, hq, variance_parallelogram n g k,
    parallelogram g k, dirichlet_nonneg d]

end AlternatingHeight.Heat

end

noncomputable section
/-! A finite error bound for integration by parts with a smoothed mark field. -/

open Filter Finset MeasureTheory Complex
open scoped Topology Classical

namespace AlternatingHeight.Heat

private theorem wave_remainder (x : ℝ) :
    ‖exp (I * x) - 1 - I * x‖ ≤ x^2 / 2 := by
  let F (u : ℝ) := exp (I * (↑(u*x) : ℂ)) - 1 - I * (↑(u*x) : ℂ)
  let D (u : ℝ) := (exp (I * (↑(u*x) : ℂ)) - 1) * (I * x)
  have hd (u) : HasDerivAt F (D u) u := by
    have h := ((hasDerivAt_id' u).mul_const x).ofReal_comp.const_mul I
    have h₁ := (h.cexp.sub_const 1).sub h
    simp only [one_mul] at h₁
    unfold D
    rw [sub_mul, one_mul]
    exact h₁
  have he : (∫ u in (0:ℝ)..1, D u) = exp (I * x) - 1 - I * x := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u)
      ((show Continuous D by unfold D; fun_prop).intervalIntegrable ..)]
    simp [F]
  have ha : (∫ u in (0:ℝ)..1, u * x^2) = x^2 / 2 := by
    rw [intervalIntegral.integral_mul_const, integral_id]
    ring
  rw [← he, ← ha]
  apply intervalIntegral.norm_integral_le_of_norm_le zero_le_one _
    ((show Continuous (fun u : ℝ => u*x^2) by fun_prop).intervalIntegrable ..)
  filter_upwards with u
  intro hu
  unfold D
  rw [norm_mul]
  apply (mul_le_mul_of_nonneg_right Real.norm_exp_I_mul_ofReal_sub_one_le (norm_nonneg _)).trans
  rw [norm_mul, norm_mul, norm_I, one_mul, norm_real, Real.norm_eq_abs,
    abs_of_pos hu.1, mul_assoc, ← sq, Real.norm_eq_abs, sq_abs]

theorem wave_taylor (s x y : ℝ) :
    ‖wave s y - wave s x - I * s * (↑(y-x) : ℂ) * wave s x‖ ≤ s^2 * (y-x)^2 / 2 := by
  have h : wave s y = exp (I * (↑(s*(y-x)) : ℂ)) * wave s x := by
    unfold wave
    rw [← exp_add]
    congr 1
    push_cast
    ring
  rw [h, mul_assoc I, ← ofReal_mul, ← sub_one_mul, ← sub_mul,
    norm_mul, norm_wave, mul_one, ← mul_pow]
  exact wave_remainder _

namespace Network

variable {V E : Type} [Fintype V] [Fintype E] (G : Network V E)

/-- Pairing on marks with diffusive factor b and uniform board expectation. -/
def nu (b : ℝ) (v q : E → ℝ) := pair G.mass v q / (b * Fintype.card V)

def edgeCov (X : V → ℝ) (v : E → ℝ) (e : E) :=
  G.mult e * (X (G.dst e) - X (G.src e)) * v e

/-- Local contribution of all outgoing marks to the covariance. -/
def profile (X : V → ℝ) (v : E → ℝ) (x : V) :=
  ∑ e, if G.src e = x then G.edgeCov X v e else 0

def deviation (X : V → ℝ) (v : E → ℝ) (a : ℝ) :=
  (∑ x, |G.profile X v x - a|) / Fintype.card V

def cost (b : ℝ) (X : V → ℝ) (q : E → ℝ) :=
  Real.sqrt (G.nu b (G.D b X) (G.D b X) * G.nu b q q)

omit [Fintype V] [Fintype E] in
theorem edgeCov_eq (X : V → ℝ) (v : E → ℝ) (e : E) :
    G.edgeCov X v e = G.mass e * G.d X e * v e := by
  unfold edgeCov mass d
  have := G.len_pos e
  field_simp

theorem sum_edgeCov (X : V → ℝ) (q : E → ℝ) :
    ∑ e, G.edgeCov X q e = ∑ x, X x * G.div q x := by
  simp only [G.edgeCov_eq, G.adjoint]

theorem nu_D {b : ℝ} (hb : 0 < b) (X : V → ℝ) (q : E → ℝ) :
    G.nu b (G.D b X) q = (∑ x, X x * G.div q x) / Fintype.card V := by
  rw [nu, G.D_adjoint]
  simp only [pair, one_mul]
  exact mul_div_mul_left _ _ hb.ne'

omit [Fintype V] in
theorem profile_eq {b : ℝ} (hb : 0 < b) (X : V → ℝ) (v : E → ℝ) (x : V) :
    G.profile X v x =
      (∑ e, if G.src e = x then G.mass e * (G.D b X e * v e) else 0) / b := by
  rw [profile, Finset.sum_div]
  refine sum_congr rfl fun e _ => ?_
  split
  · rw [edgeCov_eq, D_apply]
    field_simp
  · simp

theorem profile_average {b : ℝ} (hb : 0 < b) (X : V → ℝ) (v : E → ℝ) :
    (∑ x, G.profile X v x) / Fintype.card V = G.nu b (G.D b X) v := by
  rw [G.nu_D hb, ← G.sum_edgeCov]
  unfold profile
  rw [sum_comm]
  simp

theorem cost_bound {b : ℝ} (hb : 0 < b) (X : V → ℝ) (q : E → ℝ) :
    (∑ e, |G.edgeCov X q e|) / Fintype.card V ≤ G.cost b X q := by
  let p := G.D b X
  have he : (∑ e, |G.edgeCov X q e|) / Fintype.card V =
      pair G.mass (fun e => |p e|) (fun e => |q e|) / (b * Fintype.card V) := by
    rw [← mul_div_mul_left _ _ hb.ne', pair, mul_sum]
    congr 1
    apply sum_congr rfl
    intro e _
    simp only [edgeCov_eq, p, D_apply, abs_mul, abs_of_pos hb, abs_of_pos (G.mass_pos e)]
    ring
  have h := pair_sq_le (fun e => (G.mass_pos e).le) (fun e => |p e|) (fun e => |q e|)
  rw [he, cost, nu, nu]
  apply Real.le_sqrt_of_sq_le
  rw [div_pow, div_mul_div_comm, sq (b * _)]
  apply div_le_div_of_nonneg_right _ (mul_self_nonneg _)
  simpa only [pair, ← sq, sq_abs, p] using h

theorem sum_div_complex (F : V → ℂ) (q : E → ℝ) :
    ∑ x, (G.div q x : ℂ) * F x =
      ∑ e, (↑(G.mult e * q e) : ℂ) * (F (G.dst e) - F (G.src e)) := by
  simp only [div, ofReal_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  simp [inc, apply_ite ((↑) : ℝ → ℂ), sub_mul, sum_sub_distrib, ite_mul, mul_sub]

theorem sum_profile (X : V → ℝ) (v : E → ℝ) (F : V → ℂ) :
    ∑ x, (G.profile X v x : ℂ) * F x = ∑ e, (G.edgeCov X v e : ℂ) * F (G.src e) := by
  simp only [profile, ofReal_sum, sum_mul]
  rw [sum_comm]
  simp [apply_ite ((↑) : ℝ → ℂ), ite_mul]

theorem taylor_sum_bound (s : ℝ) (X : V → ℝ) (q : E → ℝ) {L : ℝ}
    (hL : ∀ e, |X (G.dst e) - X (G.src e)| ≤ L) :
    ‖(∑ x, (G.div q x : ℂ) * wave s (X x)) -
      I * s * ∑ e, (G.edgeCov X q e : ℂ) * wave s (X (G.src e))‖ ≤
      s^2 / 2 * L * ∑ e, |G.edgeCov X q e| := by
  rw [G.sum_div_complex, mul_sum, ← sum_sub_distrib, mul_sum]
  apply (norm_sum_le ..).trans
  refine sum_le_sum fun e _ => ?_
  let x := X (G.src e)
  let y := X (G.dst e)
  have he : (↑(G.mult e * q e) : ℂ) * (wave s y - wave s x) -
      I * s * ((G.edgeCov X q e : ℂ) * wave s x) =
      (↑(G.mult e * q e) : ℂ) *
        (wave s y - wave s x - I * s * (↑(y-x) : ℂ) * wave s x) := by
    unfold edgeCov x y
    push_cast
    ring
  rw [he, norm_mul, norm_real, Real.norm_eq_abs]
  apply (mul_le_mul_of_nonneg_left (wave_taylor s x y) (abs_nonneg _)).trans
  calc
    _ = s^2 / 2 * |y - x| * |G.edgeCov X q e| := by
      unfold edgeCov
      change _ = s^2 / 2 * |y - x| * |G.mult e * (y - x) * q e|
      rw [abs_mul, abs_mul, abs_mul, ← sq_abs (y-x)]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hL e) (by positivity)) (abs_nonneg _)

private theorem split_profile (X : V → ℝ) (q v : E → ℝ) (W : V → ℂ) (c : ℂ) (a : ℝ)
    (hc : ∑ x, (W x - c) = 0) :
    (∑ e, (G.edgeCov X q e : ℂ) * W (G.src e)) - (↑(∑ x, X x * G.div q x) : ℂ) * c =
      (∑ e, (G.edgeCov X (q - v) e : ℂ) * (W (G.src e) - c)) +
      (∑ x, (↑(G.profile X v x - a) : ℂ) * (W x - c)) := by
  have h : (∑ x, (↑(G.profile X v x - a) : ℂ) * (W x - c)) =
      ∑ e, (G.edgeCov X v e : ℂ) * (W (G.src e) - c) := by
    simp only [ofReal_sub, sub_mul, sum_sub_distrib, ← mul_sum, hc, mul_zero, sub_zero]
    exact G.sum_profile X v (fun x => W x - c)
  rw [h, ← G.sum_edgeCov, ofReal_sum, sum_mul, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun e _ => ?_
  simp only [edgeCov, Pi.sub_apply, ofReal_mul, ofReal_sub]
  ring

private theorem centered_sum_bound {A : Type} [Fintype A] (W : A → ℂ)
    (U : A → ℝ) (hw : ∀ x, ‖W x‖ ≤ 1) {c : ℂ} (hc : ‖c‖ ≤ 1) :
    ‖∑ x, (U x : ℂ) * (W x - c)‖ ≤ 2 * ∑ x, |U x| := by
  rw [mul_sum]
  apply (norm_sum_le ..).trans
  refine sum_le_sum fun x _ => ?_
  rw [norm_mul, norm_real, Real.norm_eq_abs, mul_comm]
  exact mul_le_mul_of_nonneg_right ((norm_sub_le ..).trans (by linarith [hw x])) (abs_nonneg _)

theorem stein_sum_bound (s : ℝ) (X : V → ℝ) (q v : E → ℝ) (a : ℝ)
    {c : ℂ} (hc : ‖c‖ ≤ 1) (hz : ∑ x, (wave s (X x) - c) = 0)
    {L : ℝ} (hL : ∀ e, |X (G.dst e) - X (G.src e)| ≤ L) :
    ‖(∑ x, (G.div q x : ℂ) * wave s (X x)) -
      I * s * (↑(∑ x, X x * G.div q x) : ℂ) * c‖ ≤
      s^2 / 2 * L * (∑ e, |G.edgeCov X q e|) +
      2 * |s| * ((∑ e, |G.edgeCov X (q-v) e|) + ∑ x, |G.profile X v x - a|) := by
  apply (norm_sub_le_norm_sub_add_norm_sub _
    (I * s * ∑ e, (G.edgeCov X q e : ℂ) * wave s (X (G.src e))) _).trans
  refine add_le_add (G.taylor_sum_bound s X q hL) ?_
  rw [mul_assoc (I * s) _ c, ← mul_sub,
    G.split_profile X q v (fun x => wave s (X x)) c a hz, norm_mul, norm_mul,
    norm_I, one_mul, norm_real, Real.norm_eq_abs, mul_comm 2, mul_assoc, mul_add 2]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  exact (norm_add_le ..).trans (add_le_add
    (centered_sum_bound _ _ (fun _ => (norm_wave ..).le) hc)
    (centered_sum_bound _ _ (fun _ => (norm_wave ..).le) hc))

theorem abs_nu_D {b : ℝ} (hb : 0 < b) (X : V → ℝ) (q : E → ℝ) :
    |G.nu b (G.D b X) q| ≤ G.cost b X q := by
  rw [nu_D _ hb, ← G.sum_edgeCov, abs_div, Nat.abs_cast]
  exact (div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (by positivity)).trans
    (G.cost_bound hb X q)

theorem square_bound {b : ℝ} (hb : 0 < b) (X : V → ℝ) (q v : E → ℝ) :
    (∑ x, (X x - G.div q x)^2) / Fintype.card V ≤
      (∑ x, X x^2) / Fintype.card V - 2 * G.nu b (G.D b X) v +
      (∑ x, G.div q x^2) / Fintype.card V + 2 * G.cost b X (q-v) := by
  have h := (abs_le.mp (G.abs_nu_D hb X (q-v))).1
  rw [nu, pair_sub, sub_div] at h
  change _ ≤ G.nu b (G.D b X) q - G.nu b (G.D b X) v at h
  rw [G.nu_D hb] at h
  simp only [sub_sq, mul_assoc, sum_add_distrib, sum_sub_distrib, ← mul_sum, add_div, sub_div,
    mul_div_assoc]
  linarith

private theorem uniform_complex {n : ℕ} (F : ASM n → ℂ) :
    (∫ M, F M ∂uniform n) = (∑ M, F M) / Fintype.card (ASM n) := by
  rw [integral_fintype Integrable.of_finite]
  simp [Measure.real, uniform, div_eq_inv_mul, Finset.mul_sum, real_smul]

theorem trial_bound {n : ℕ} (H : Network (ASM n) E) {b : ℝ} (hb : 0 < b)
    (f : Test) (s : ℝ) (q v : E → ℝ) (a : ℝ) {L : ℝ} (hL : 0 ≤ L)
    (hj : ∀ e, |score n f (H.dst e) - score n f (H.src e)| ≤ L) :
    ‖trialError n f s (H.div q)‖ ≤
      s^2 / 2 * L * H.cost b (score n f) q +
      2 * |s| * (H.cost b (score n f) (q-v) + H.deviation (score n f) v a) := by
  let X := score n f
  have hc : ‖characteristic n f s‖ ≤ 1 :=
    (norm_integral_le_integral_norm _).trans (by simp)
  have hz : ∑ x, (wave s (X x) - characteristic n f s) = 0 := by
    rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, characteristic, uniform_complex]
    exact sub_eq_zero.mpr (mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)).symm
  have he : trialError n f s (H.div q) =
      ((∑ x, (H.div q x : ℂ) * wave s (X x)) -
        I * s * (↑(∑ x, X x * H.div q x) : ℂ) * characteristic n f s) /
        Fintype.card (ASM n) := by
    rw [trialError, uniform_complex, uniformIntegral, ofReal_div, ofReal_natCast]
    unfold X
    ring
  rw [he, norm_div, Complex.norm_natCast]
  apply (div_le_div_of_nonneg_right (H.stein_sum_bound s X q v a hc hz hj)
    (by positivity)).trans
  rw [add_div, mul_div_assoc, mul_div_assoc (2 * |s|), add_div]
  exact add_le_add (mul_le_mul_of_nonneg_left (H.cost_bound hb X q) (by positivity))
    (mul_le_mul_of_nonneg_left (add_le_add (H.cost_bound hb X (q-v)) le_rfl) (by positivity))

theorem div_res_cost {K : Module.End ℝ (E → ℝ)} (hK : Reversible G.mass K)
    {b t : ℝ} (hb : 0 < b) (ht : 0 ≤ t)
    (hdiv : ∀ q, b * ∑ x, G.div q x ^ 2 ≤ pair G.mass q (K q)) (v : E → ℝ) :
    let q := res K t v
    (∑ x, G.div q x ^ 2) / Fintype.card V ≤ G.nu b (K q) v ∧
      G.nu b (q - v) (q - v) ≤ t * G.nu b (K q) v := by
  let q := res K t v
  have h : pair G.mass (K q) v = pair G.mass q (K q) + t * pair G.mass (K q) (K q) := by
    rw [hK.weak ht v (K q), pair_comm G.mass (K q) (res K t v)]
  constructor
  · rw [nu, ← mul_div_mul_left (∑ x, G.div (res K t v) x ^ 2) _ hb.ne']
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact (hdiv q).trans (h.ge.trans' (le_add_of_nonneg_right
      (mul_nonneg ht (hK.sq_nonneg _))))
  · have hq : pair G.mass (q - v) (q - v) = t * (t * pair G.mass (K q) (K q)) := by
      rw [← pair_smul, pair_comm G.mass (K q) (t • _), ← pair_smul, ← hK.diff_eq ht v]
      simp only [pair_sub, pair_sub_left]
      ring
    rw [nu, nu, ← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [hq, h]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (hK.psd _)) ht

theorem nu_nonneg {b : ℝ} (hb : 0 < b) (v : E → ℝ) : 0 ≤ G.nu b v v :=
  div_nonneg (pair_nonneg (fun e => (G.mass_pos e).le) _) (by positivity)

theorem res_cost {K : Module.End ℝ (E → ℝ)} (hK : Reversible G.mass K)
    {b t r C : ℝ} (hb : 0 < b) (ht : 0 ≤ t) (hr : 0 ≤ r) (htr : t ≤ r^2)
    (hdiv : ∀ q, b * ∑ x, G.div q x ^ 2 ≤ pair G.mass q (K q))
    (v : E → ℝ) (X : V → ℝ)
    (hx : G.nu b (G.D b X) (G.D b X) ≤ C) (hv : G.nu b v v ≤ C)
    (he : G.nu b (K (res K t v)) v ≤ C) :
    G.cost b X (res K t v) ≤ C ∧ G.cost b X (res K t v - v) ≤ r * C := by
  have hC := (G.nu_nonneg hb v).trans hv
  constructor
  · have hq : G.nu b (res K t v) (res K t v) ≤ C :=
      (div_le_div_of_nonneg_right (hK.res_l2 ht v) (by positivity)).trans hv
    apply Real.sqrt_le_iff.mpr
    rw [sq]
    exact ⟨hC, mul_le_mul hx hq (G.nu_nonneg hb _) hC⟩
  · have hq := (G.div_res_cost hK hb ht hdiv v).2.trans
      (mul_le_mul_of_nonneg_left he ht)
    apply Real.sqrt_le_iff.mpr
    refine ⟨mul_nonneg hr hC, ?_⟩
    calc
      _ ≤ C * (r^2 * C) :=
        mul_le_mul hx (hq.trans (mul_le_mul_of_nonneg_right htr hC)) (G.nu_nonneg hb _) hC
      _ = _ := by ring

end Network

/-- The trial field may depend on ε. Its bounds C need only be uniform for
the subsequent small resolvent and large board limits. -/
def MarkTrial (n : ℕ) (f : Test) (ε C r : ℝ) : Prop :=
  ∃ (E : Type) (_ : Fintype E) (G : Network (ASM n) E)
    (K : Module.End ℝ (E → ℝ)) (v : E → ℝ) (b t a : ℝ),
    let X := score n f
    let q := res K t v
    0 < b ∧ 0 ≤ t ∧ t ≤ r^2 ∧ Reversible G.mass K ∧
    (∀ w, b * ∑ x, G.div w x ^ 2 ≤ pair G.mass w (K w)) ∧
    (∀ e, |X (G.dst e) - X (G.src e)| ≤ r) ∧
    G.nu b (G.D b X) (G.D b X) ≤ C ∧ G.nu b v v ≤ C ∧ G.nu b (K q) v ≤ C ∧
    dirichlet f ≤ 2 * G.nu b (G.D b X) v - G.nu b (K q) v + ε ∧
    G.deviation X v a ≤ r

theorem MarkTrial.bounds {n : ℕ} {f : Test} {ε C r : ℝ}
    (h : MarkTrial n f ε C r) (hr : 0 ≤ r) (s : ℝ) :
    ∃ Y : ASM n → ℝ,
      (∫ M, (score n f M - Y M)^2 ∂uniform n) ≤ variance n f - dirichlet f + ε + 2*(r*C) ∧
      ‖trialError n f s Y‖ ≤ s^2/2 * r * C + 2 * |s| * (r * C + r) := by
  obtain ⟨E, hE, G, K, v, b, t, a, hb, ht, htr, hK, hdiv, hj, hx, hv, he, hu, hd⟩ := h
  let q := res K t v
  obtain ⟨h₁, h₂⟩ := G.res_cost hK hb ht hr htr hdiv v (score n f) hx hv he
  refine ⟨G.div q, ?_, ?_⟩
  · rw [uniformIntegral, variance, uniformIntegral]
    apply (G.square_bound hb (score n f) q v).trans
    have h₃ := (G.div_res_cost hK hb ht hdiv v).1
    unfold q
    linarith only [h₂, h₃, hu]
  · apply (G.trial_bound hb f s q v a hr hj).trans
    exact add_le_add (mul_le_mul_of_nonneg_left h₁ (by positivity))
      (mul_le_mul_of_nonneg_left (add_le_add h₂ hd) (by positivity))

end AlternatingHeight.Heat

end

noncomputable section
/-! The finite near-pair identities. Only the weight inside the divergence
must be transported across distant moves. The multiplier is unrestricted. -/

open Finset
open scoped Classical

namespace AlternatingHeight.Heat.Network

variable {V E : Type} [Fintype V] [Fintype E] (G : Network V E)
    (far : E → E → Prop) (b : E → ℝ)

def jump (F : V → ℝ) (e : E) := F (G.dst e) - F (G.src e)

def meanEnds (F : V → ℝ) (e : E) := (F (G.dst e) + F (G.src e))/2

def touch (x : V) (e : E) :=
  (if G.dst e = x then G.mult e else 0) + (if G.src e = x then G.mult e else 0)

def along (b : E → ℝ) (F : V → ℝ) (x : V) :=
  ∑ e, G.touch x e * b e * G.jump F e / 2

omit [Fintype E] in
theorem sum_touch (F : V → ℝ) (e : E) :
    ∑ x, G.touch x e * F x = G.mult e * (F (G.dst e) + F (G.src e)) := by
  simp [touch,add_mul,ite_mul,sum_add_distrib,mul_add]

theorem sum_along (F H : V → ℝ) :
    ∑ x, H x * G.along b F x =
      ∑ e, G.edgeCov F b e * G.meanEnds H e := by
  simp only [along,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  calc
    _ = (∑ x, G.touch x e * H x) * b e * G.jump F e / 2 := by
      simp only [sum_mul,Finset.sum_div]
      exact sum_congr rfl fun _ _ => by ring
    _ = _ := by rw [G.sum_touch]; unfold edgeCov meanEnds jump; ring

/-- The exact finite product rule of heatlocal (5). -/
theorem product_along (F H : V → ℝ) :
    ∑ e, G.edgeCov F b e * G.meanEnds H e =
      ∑ x, H x * F x * G.div b x - ∑ x, F x * G.along b H x := by
  rw [G.sum_along,← G.sum_edgeCov (fun x => H x * F x),← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by unfold edgeCov meanEnds; ring

def unitJump (e : E) := G.jump (G.div (fun _ => 1)) e

def nearInc (x : V) (e f : E) := if far e f then 0 else G.inc x f

def nearWeight (x : V) (e f : E) := G.inc x e * G.nearInc far x e f

/-- At the two endpoints the distant marks have identical weighted sums. -/
structure FarCancel : Prop where
  symm : ∀ e f, far e f → far f e
  cancel : ∀ e, (∑ f, if far e f then G.inc (G.dst e) f * (b f - b e) else 0) =
    ∑ f, if far e f then G.inc (G.src e) f * (b f - b e) else 0

variable {G far b}

namespace FarCancel

variable (h : G.FarCancel far b)
include h

omit [Fintype V] in
theorem jump_div (e : E) :
    G.jump (G.div b) e = G.unitJump e * b e +
      ∑ f, (G.nearInc far (G.dst e) e f - G.nearInc far (G.src e) e f) * (b f - b e) := by
  have split (x : V) : G.div b x =
      G.div (fun _ => 1) x * b e +
      (∑ f, G.nearInc far x e f * (b f - b e)) +
      ∑ f, if far e f then G.inc x f * (b f - b e) else 0 := by
    simp only [div,sum_mul,← sum_add_distrib]
    apply sum_congr rfl
    intro f _
    unfold nearInc
    split <;> ring
  simp only [unitJump,jump,split (G.dst e),split (G.src e),h.cancel e,
    sub_mul,sum_sub_distrib]
  ring

omit [Fintype V] in
theorem weight_symm (x : V) (e f : E) :
    G.nearWeight far x e f = G.nearWeight far x f e := by
  have hf : far e f ↔ far f e := ⟨h.symm _ _,h.symm _ _⟩
  simp only [nearWeight,nearInc,hf]
  split <;> ring

private theorem by_edge (g : E → ℝ) (e : E) :
    G.edgeCov (G.div b) g e = G.mult e * G.unitJump e * b e * g e -
      ∑ x, ∑ f, G.nearWeight far x e f * (b e - b f) * g e := by
  have hw (f : E) : ∑ x, G.nearWeight far x e f =
      G.mult e * (G.nearInc far (G.dst e) e f - G.nearInc far (G.src e) e f) := by
    unfold nearWeight
    simp only [show ∀ x, G.inc x e = (if G.dst e = x then G.mult e else 0) -
      (if G.src e = x then G.mult e else 0) from fun _ => rfl]
    simp [sub_mul,ite_mul,sum_sub_distrib,mul_sub]
  change G.mult e * G.jump (G.div b) e * g e = _
  rw [h.jump_div,sum_comm,mul_add,add_mul]
  simp only [← sum_mul,hw]
  simp only [mul_sum,sum_mul]
  conv_rhs => rw [sub_eq_add_neg,← sum_neg_distrib]
  congr 1
  · ring
  exact sum_congr rfl fun _ _ => by ring

omit [Fintype V] in
private theorem symm_sum (g : E → ℝ) (x : V) :
    (∑ e, ∑ f, G.nearWeight far x e f * (b e - b f) * g e) =
      (∑ e, ∑ f, G.nearWeight far x e f * (b e - b f) * (g e - g f))/2 := by
  have hs : (∑ e, ∑ f, G.nearWeight far x e f * (b e - b f) * g f) =
      -(∑ e, ∑ f, G.nearWeight far x e f * (b e - b f) * g e) := by
    rw [sum_comm]
    simp only [← sum_neg_distrib]
    refine sum_congr rfl fun e _ => sum_congr rfl fun f _ => ?_
    rw [h.weight_symm x f e]
    ring
  simp only [mul_sub _ (g _) _,sum_sub_distrib,hs]
  ring

/-- The bilinear near-pair identity, for any multiplier. -/
theorem near_pair (g : E → ℝ) :
    (∑ e, G.edgeCov (G.div b) g e) =
      (∑ e, G.mult e * G.unitJump e * b e * g e) -
      (∑ x, ∑ e, ∑ f, G.nearWeight far x e f * (b e - b f) * (g e - g f))/2 := by
  simp only [h.by_edge g,sum_sub_distrib]
  rw [sum_comm (s := univ (α := E)) (t := univ (α := V))]
  simp only [h.symm_sum,Finset.sum_div]

theorem second_moment :
    ∑ x, (G.div b x)^2 =
      (∑ e, G.mult e * G.unitJump e * (b e)^2) -
      (∑ x, ∑ e, ∑ f, G.nearWeight far x e f * (b e - b f)^2)/2 := by
  have ht := h.near_pair b
  rw [G.sum_edgeCov] at ht
  simpa only [sq,mul_assoc] using ht

end FarCancel

variable (G)

def cubeFactor (F : V → ℝ) (e : E) :=
  F (G.dst e)^2 + F (G.dst e) * F (G.src e) + F (G.src e)^2

def cubic (b : E → ℝ) (e : E) := b e * G.cubeFactor (G.div b) e

theorem cubic_pair (b : E → ℝ) :
    (∑ e, G.edgeCov (G.div b) (G.cubic b) e) = ∑ x, G.div b x ^ 4 := by
  calc
    _ = ∑ e, G.edgeCov (fun x => G.div b x ^ 3) b e := by
      exact sum_congr rfl fun _ _ => by unfold edgeCov cubic cubeFactor; ring
    _ = _ := by
      rw [G.sum_edgeCov]
      exact sum_congr rfl fun _ _ => by ring

variable {G}

theorem FarCancel.fourth_moment (h : G.FarCancel far b) :
    ∑ x, G.div b x ^ 4 =
      (∑ e, G.mult e * G.unitJump e * b e * G.cubic b e) -
      (∑ x, ∑ e, ∑ f, G.nearWeight far x e f * (b e - b f) *
        (G.cubic b e - G.cubic b f))/2 := by
  rw [← G.cubic_pair]
  exact h.near_pair _

end AlternatingHeight.Heat.Network
