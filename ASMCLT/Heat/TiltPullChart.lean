module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Analysis.Calculus.Deriv.Support
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import ASMCLT.Heat.JetModesDecay
public import Mathlib.Analysis.Fourier.AddCircle

@[expose] public section

noncomputable section
/-! Cut a smooth periodic test down to two periods. After folding to
one period the cutoff disappears, even in the second derivative. -/

open Filter Set MeasureTheory
open scoped ContDiff Topology

namespace AlternatingHeight.Heat.Radial.Modes

variable {P : ℝ} {f g w : ℝ → ℝ}

def cut (P : ℝ) (w : ℝ → ℝ) (x : ℝ) :=
  (Real.smoothTransition (x/P) - Real.smoothTransition ((x-P)/P)) * w x

theorem cut_smooth (P : ℝ) (hw : ContDiff ℝ ∞ w) : ContDiff ℝ ∞ (cut P w) :=
  ((Real.smoothTransition.contDiff.comp (contDiff_id.div_const P)).sub
    (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const P))).mul hw

theorem cut_support (hp : 0 < P) (w : ℝ → ℝ) : tsupport (cut P w) ⊆ Icc 0 (P+P) := by
  apply closure_minimal _ isClosed_Icc
  intro x hx
  change cut P w x ≠ 0 at hx
  constructor
  · by_contra! h
    exact hx (by rw [cut,Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      h.le hp.le),Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith : x-P ≤ 0) hp.le),sub_self,zero_mul])
  by_contra! h
  have he : 1 ≤ x/P := (le_div_iff₀ hp).mpr (by linarith)
  have he' : 1 ≤ (x-P)/P := (le_div_iff₀ hp).mpr (by linarith)
  exact hx (by rw [cut,Real.smoothTransition.one_of_one_le he,
    Real.smoothTransition.one_of_one_le he',sub_self,zero_mul])

theorem cut_compact (hp : 0 < P) (w : ℝ → ℝ) : HasCompactSupport (cut P w) :=
  isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (cut_support hp w)

def Folded (P : ℝ) (g w : ℝ → ℝ) := ∀ x ∈ Ioo 0 P, g x + g (x+P) = w x

theorem cut_fold (hp : 0 < P) (hw : Function.Periodic w P) : Folded P (cut P w) w := by
  intro x hx
  have ha : (x-P)/P ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx.2.le) hp.le
  have hb : 1 ≤ (x+P)/P := (le_div_iff₀ hp).mpr (by linarith [hx.1])
  rw [cut,cut,Real.smoothTransition.zero_of_nonpos ha,Real.smoothTransition.one_of_one_le hb,
    add_sub_cancel_right,hw x]
  ring

theorem Folded.diff (h : Folded P g w) (hg : Differentiable ℝ g) :
    Folded P (deriv g) (deriv w) := by
  intro x hx
  have he : (fun t => g t + g (t+P)) =ᶠ[𝓝 x] w :=
    mem_of_superset (isOpen_Ioo.mem_nhds hx) h
  have hh := he.deriv_eq
  have hshift : DifferentiableAt ℝ (fun y => g (y+P)) x := by fun_prop
  rw [deriv_fun_add (hg _) hshift,
    deriv_comp_add_const] at hh
  exact hh

theorem smooth_deriv (hw : ContDiff ℝ ∞ w) : ContDiff ℝ ∞ (deriv w) :=
  ContDiff.deriv' (by simpa using hw : ContDiff ℝ (∞+1) w)

theorem Folded.integral (h : Folded P g w) (hp : 0 < P)
    (hg : Continuous g) (hs : tsupport g ⊆ Icc 0 (P+P))
    (hf : Continuous f) (ht : Function.Periodic f P) :
    (∫ x, g x * f x) = ∫ x in (0:ℝ)..P, w x * f x := by
  let G (x : ℝ) := g x * f x
  have hc : Continuous G := hg.mul hf
  have hc' : Continuous (fun x => G (x+P)) := by fun_prop
  have he : (∫ x in (0:ℝ)..P, G (x+P)) = ∫ x in P..P+P, G x := by
    rw [intervalIntegral.integral_comp_add_right,zero_add]
  have hz (x : ℝ) (hx : x ∉ Icc 0 (P+P)) : G x = 0 :=
    mul_eq_zero_of_left (image_eq_zero_of_notMem_tsupport (fun h => hx (hs h))) _
  change (∫ x, G x) = _
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz,
    integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (add_pos hp hp).le,
    ← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ P)
      (hc.intervalIntegrable P _),← he,← intervalIntegral.integral_add (hc.intervalIntegrable ..)
      (hc'.intervalIntegrable ..),
    intervalIntegral.integral_of_le hp.le,intervalIntegral.integral_of_le hp.le,
    integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
  change g x * f x + g (x+P) * f (x+P) = w x * f x
  rw [ht x,← add_mul,h x hx]

end AlternatingHeight.Heat.Radial.Modes

end

noncomputable section
/-! Evaluate the distributional divergence on a separated test without
assuming a derivative of the original solution. -/

open Filter Set
open MeasureTheory
open scoped ContDiff Topology

namespace AlternatingHeight.Heat.Radial.Modes
open Effective Effective.Rigid Effective.Rigid.Jet

variable {u ρ : Scalar} {φ ψ : ℝ → ℝ}

def axial (ρ : Scalar) (y : ℝ) := ρ (0,y)

theorem axial_analytic (hρ : Conductivity ρ) : AnalyticOnNhd ℝ (axial ρ) (Ioi 0) :=
  fun y hy => (hρ.analytic (0,y) hy).comp (analyticAt_const.prod analyticAt_id)

theorem axial_pos (hρ : Conductivity ρ) (y : ℝ) (hy : 0 < y) : 0 < axial ρ y :=
  hρ.pos (0,y) hy

theorem axial_test (hρ : Conductivity ρ) (hφ : Effective.Test (Ioi 0) φ) :
    Effective.Test (Ioi 0) (axial ρ * φ) := by
  refine ⟨contDiff_iff_contDiffAt.mpr ?_,hφ.2.1.mul_left,tsupport_mul_subset_right.trans hφ.2.2⟩
  intro y
  by_cases hy : y ∈ tsupport φ
  · exact ((axial_analytic hρ y (hφ.2.2 hy)).contDiffAt).mul hφ.1.contDiffAt
  apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
  filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hy] with x hx
  simp [show φ x = 0 from image_eq_zero_of_notMem_tsupport hx]

theorem diff_test (hφ : Effective.Test (Ioi 0) φ) : Effective.Test (Ioi 0) (deriv φ) :=
  ⟨smooth_deriv hφ.1,hφ.2.1.deriv,tsupport_deriv_subset.trans hφ.2.2⟩

def sep (ψ φ : ℝ → ℝ) (z : Point) := ψ z.1 * φ z.2

theorem sep_test (hψ : ContDiff ℝ ∞ ψ) (hk : HasCompactSupport ψ) (hφ : Effective.Test (Ioi 0) φ) :
    Effective.Test cylinder (sep ψ φ) := by
  have hs : tsupport (sep ψ φ) ⊆ tsupport ψ ×ˢ tsupport φ := by
    apply closure_minimal _ ((isClosed_tsupport ψ).prod (isClosed_tsupport φ))
    intro z hz
    change ψ z.1 * φ z.2 ≠ 0 at hz
    exact ⟨subset_tsupport _ (left_ne_zero_of_mul hz),subset_tsupport _ (right_ne_zero_of_mul hz)⟩
  exact ⟨(hψ.comp contDiff_fst).mul (hφ.1.comp contDiff_snd),
    (IsCompact.prod hk hφ.2.1).of_isClosed_subset (isClosed_tsupport _) hs,
    fun z hz => hφ.2.2 (hs hz).2⟩

private theorem dx_sep (hψ : ContDiff ℝ ∞ ψ) (hφ : ContDiff ℝ ∞ φ) :
    dx (sep ψ φ) = sep (deriv ψ) φ := by
  funext ⟨x,y⟩
  have hd : ContDiff ℝ ∞ (sep ψ φ) := (hψ.comp contDiff_fst).mul (hφ.comp contDiff_snd)
  exact (deriv_x (hd.differentiable (by simp) (x,y))).unique
    ((hψ.differentiable (by simp) x).hasDerivAt.mul_const (φ y))

private theorem dy_sep (hψ : ContDiff ℝ ∞ ψ) (hφ : ContDiff ℝ ∞ φ) :
    dy (sep ψ φ) = sep ψ (deriv φ) := by
  funext ⟨x,y⟩
  have hd : ContDiff ℝ ∞ (sep ψ φ) := (hψ.comp contDiff_fst).mul (hφ.comp contDiff_snd)
  have hh : HasDerivAt (fun t => sep ψ φ (x,t)) (dy (sep ψ φ) (x,y)) y :=
    (hd.differentiable (by simp) (x,y)).hasFDerivAt.comp_hasDerivAt y
      ((hasDerivAt_const y x).prodMk (hasDerivAt_id' y))
  exact hh.unique ((hφ.differentiable (by simp) y).hasDerivAt.const_mul (ψ x))

private theorem mul_sep (hρ : Conductivity ρ) (ψ : ℝ → ℝ) (hφ : Effective.Test (Ioi 0) φ) :
    ρ * sep ψ φ = sep ψ (axial ρ * φ) := by
  funext ⟨x,y⟩
  by_cases hy : y ∈ Ioi (0:ℝ)
  · have he : ρ (x,y) = axial ρ y := by simpa [axial] using hρ.radial (0,y) hy x
    simp only [sep,Pi.mul_apply,he,mul_left_comm]
  simp [sep,hφ.out hy]

def Distribution (ρ u : Scalar) := ∀ φ, Effective.Test cylinder φ →
  (∫ z, u z * (dx (ρ * dx φ) z + dy (ρ * dy φ) z)) = 0

theorem separated (hρ : Conductivity ρ) (hu : ContinuousOn u cylinder) (he : Distribution ρ u)
    (hψ : ContDiff ℝ ∞ ψ) (hk : HasCompactSupport ψ) (hφ : Effective.Test (Ioi 0) φ) :
    (∫ y : ℝ, ∫ x : ℝ, u (x,y) *
      (deriv (deriv ψ) x * (axial ρ * φ) y + ψ x * deriv (axial ρ * deriv φ) y)) = 0 := by
  have ht := sep_test hψ hk hφ
  have h := he _ ht
  have h₁ := axial_test hρ hφ
  have h₂ := axial_test hρ (diff_test hφ)
  rw [dx_sep hψ hφ.1,dy_sep hψ hφ.1,mul_sep hρ _ hφ,mul_sep hρ _ (diff_test hφ),
    dx_sep (smooth_deriv hψ) h₁.1,dy_sep hψ h₂.1] at h
  have hl : LocallyIntegrableOn u cylinder := hu.locallyIntegrableOn cylinder_open.measurableSet
  have hi : Integrable (fun z => u z *
      (sep (deriv (deriv ψ)) (axial ρ * φ) z + sep ψ (deriv (axial ρ * deriv φ)) z)) := by
    have hx := integ_test (sep_test (smooth_deriv (smooth_deriv hψ)) hk.deriv.deriv h₁) hl
    have hy := integ_test (sep_test hψ hk (diff_test h₂)) hl
    simp only [mul_comm (u _),add_mul]
    exact hx.add hy
  rw [Measure.volume_eq_prod] at hi h
  rw [integral_prod_symm _ hi] at h
  exact h

end AlternatingHeight.Heat.Radial.Modes

end

noncomputable section
/-! A real Fourier synthesis formula, with both signs of each
frequency retained and no separate convention at zero. -/

open MeasureTheory Set
open scoped Real

namespace AlternatingHeight.Heat.Radial.Modes

def coeff (P : ℝ) (w f : ℝ → ℝ) : ℝ := P⁻¹ * ∫ x in (0:ℝ)..P, w x * f x

def cosine (ω : ℝ) (m : ℤ) (x : ℝ) := Real.cos (m*ω*x)
def sine (ω : ℝ) (m : ℤ) (x : ℝ) := Real.sin (m*ω*x)

variable {P : ℝ} {f : ℝ → ℝ}

private theorem fourier_eval (P : ℝ) (m : ℤ) (x : ℝ) :
    fourier m (x : AddCircle P) =
    (cosine (2*π/P) m x : ℂ) + (sine (2*π/P) m x : ℂ) * Complex.I := by
  rw [fourier_coe_apply,cosine,sine,Complex.ofReal_cos,Complex.ofReal_sin,← Complex.exp_mul_I]
  congr 1
  push_cast
  ring

private theorem coefficient [Fact (0 < P)] (hf : Continuous f)
    (F : C(AddCircle P, ℂ)) (hF : ∀ x : ℝ, F x = f x) (m : ℤ) :
    fourierCoeff F m =
      (coeff P (cosine (2*π/P) m) f : ℂ) - coeff P (sine (2*π/P) m) f * Complex.I := by
  let c := cosine (2*π/P) m
  let s := sine (2*π/P) m
  have he (x : ℝ) : fourier (-m) (x : AddCircle P) • F x =
      (↑(c x * f x) : ℂ) - (↑(s x * f x) : ℂ) * Complex.I := by
    rw [hF,fourier_eval,smul_eq_mul]
    simp only [c,s,cosine,sine,Int.cast_neg,neg_mul,Real.cos_neg,Real.sin_neg,
      Complex.ofReal_mul,Complex.ofReal_neg]
    ring
  have hc : Continuous c := by unfold c cosine; fun_prop
  have hs : Continuous s := by unfold s sine; fun_prop
  have hi : IntervalIntegrable (fun x => (↑(c x * f x) : ℂ)) volume 0 P :=
    (Complex.continuous_ofReal.comp (hc.mul hf)).intervalIntegrable _ _
  have hj : IntervalIntegrable (fun x => (↑(s x * f x) : ℂ) * Complex.I) volume 0 P :=
    ((Complex.continuous_ofReal.comp (hs.mul hf)).mul continuous_const).intervalIntegrable _ _
  rw [fourierCoeff_eq_intervalIntegral F m 0,zero_add]
  simp_rw [he]
  rw [intervalIntegral.integral_sub hi hj,intervalIntegral.integral_mul_const,
    intervalIntegral.integral_ofReal,intervalIntegral.integral_ofReal,Complex.real_smul]
  simp only [coeff,Complex.ofReal_mul,Complex.ofReal_inv,one_div,c,s]
  ring

theorem synthesize (hp : 0 < P) (hf : Continuous f) (hper : Function.Periodic f P)
    (hc : Summable (fun m => coeff P (cosine (2*π/P) m) f))
    (hs : Summable (fun m => coeff P (sine (2*π/P) m) f)) (x : ℝ) :
    f x = ∑' m : ℤ, (cosine (2*π/P) m x * coeff P (cosine (2*π/P) m) f +
      sine (2*π/P) m x * coeff P (sine (2*π/P) m) f) := by
  let : Fact (0 < P) := ⟨hp⟩
  have h : Function.Periodic (fun t => (f t : ℂ)) P := fun t => congrArg _ (hper t)
  let F : C(AddCircle P, ℂ) := ⟨h.lift, continuous_coinduced_dom.mpr (Complex.continuous_ofReal.comp hf)⟩
  have hF (x : ℝ) : F x = f x := h.lift_coe x
  have hS : Summable (fourierCoeff F) := by
    simp_rw [funext (coefficient hf F hF)]
    exact (Complex.summable_ofReal.mpr hc).sub
      ((Complex.summable_ofReal.mpr hs).mul_right Complex.I)
  have hsum := Complex.hasSum_re (has_pointwise_sum_fourier_series_of_summable hS (x : AddCircle P))
  rw [hF,Complex.ofReal_re] at hsum
  apply hsum.tsum_eq.symm.trans
  apply tsum_congr
  intro m
  rw [coefficient hf F hF m,fourier_eval,smul_eq_mul]
  simp only [Complex.mul_re,Complex.sub_re,Complex.ofReal_re,Complex.ofReal_im,
    Complex.I_re,Complex.I_im,Complex.mul_im,Complex.sub_im,Complex.add_re,Complex.add_im]
  ring

end AlternatingHeight.Heat.Radial.Modes

end

noncomputable section
/-! Angular eigenfunctions with both signs of a frequency retained. -/

open scoped ContDiff Real

namespace AlternatingHeight.Heat.Radial.Modes

structure Angular (P r : ℝ) (w : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ w
  per : Function.Periodic w P
  bound : ∀ x, |w x| ≤ 1
  eigen : ∀ x, deriv (deriv w) x = -(r^2) * w x

variable {P : ℝ}

private theorem period_add (hp : 0 < P) (i : ℤ) (x : ℝ) :
    i * (2*π/P) * (x + P) = i * (2*π/P) * x + i * (2*π) := by
  field_simp

private theorem freq_sq (τ : ℝ) (i : ℤ) : freq τ i ^ 2 = ((i:ℝ) * τ)^2 := by
  rw [freq,Nat.cast_natAbs,Int.cast_abs,mul_pow,sq_abs,mul_comm,mul_pow]

private theorem phase (a x : ℝ) : HasDerivAt (fun t => a*t) a x := by
  simpa using (hasDerivAt_id' x).const_mul a

theorem cosine_angular (hp : 0 < P) (i : ℤ) :
    Angular P (freq (2*π/P) i) (cosine (2*π/P) i) := by
  refine ⟨by unfold cosine; fun_prop,?_,fun _ => Real.abs_cos_le_one _,?_⟩
  · intro x
    rw [cosine,cosine,period_add hp,Real.cos_add_int_mul_two_pi]
  · intro x
    let a := (i:ℝ) * (2*π/P)
    have hd : deriv (cosine (2*π/P) i) = fun t => -Real.sin (a*t) * a :=
      funext fun t => (phase a t).cos.deriv
    rw [hd,freq_sq,cosine]
    apply ((phase a x).sin.neg.mul_const a).deriv.trans
    unfold a
    ring

theorem sine_angular (hp : 0 < P) (i : ℤ) :
    Angular P (freq (2*π/P) i) (sine (2*π/P) i) := by
  refine ⟨by unfold sine; fun_prop,?_,fun _ => Real.abs_sin_le_one _,?_⟩
  · intro x
    rw [sine,sine,period_add hp,Real.sin_add_int_mul_two_pi]
  · intro x
    let a := (i:ℝ) * (2*π/P)
    have hd : deriv (sine (2*π/P) i) = fun t => Real.cos (a*t) * a :=
      funext fun t => (phase a t).sin.deriv
    rw [hd,((phase a x).cos.mul_const a).deriv,freq_sq,sine]
    unfold a
    ring

end AlternatingHeight.Heat.Radial.Modes

end

noncomputable section
/-! Continuity and local boundedness of all angular Fourier coefficients. -/

open Filter Set
open MeasureTheory
open scoped Topology

namespace AlternatingHeight.Heat.Radial.Modes
open Effective.Rigid Effective.Rigid.Jet

variable {u : Scalar} {P r y : ℝ} {w : ℝ → ℝ}

def moment (u : Scalar) (P : ℝ) (w : ℝ → ℝ) (y : ℝ) :=
  coeff P w (fun x => u (x,y))

theorem slice_cont (hu : ContinuousOn u cylinder) (hy : 0 < y) :
    Continuous fun x => u (x,y) :=
  continuous_iff_continuousAt.mpr fun x =>
    (hu.continuousAt (cylinder_open.mem_nhds (show (x,y) ∈ cylinder from hy))).comp_of_eq
      (continuousAt_id.prodMk continuousAt_const) rfl

theorem slice_period (h : Period u P) (hy : 0 < y) :
    Function.Periodic (fun x => u (x,y)) P := by
  intro x
  simpa using h (x,y) hy

private theorem rectangle (hu : ContinuousOn u cylinder) {a : ℝ} (ha : 0 < a) (b P : ℝ) :
    ∃ C : ℝ, ∀ t ∈ Icc a b, ∀ x ∈ Ioc 0 P, |u (x,t)| ≤ C := by
  have hh : Icc 0 P ×ˢ Icc a b ⊆ cylinder := fun _ hz => ha.trans_le hz.2.1
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn (hu.mono hh)
  exact ⟨C,fun t ht x hx => by simpa using hC (x,t) ⟨Ioc_subset_Icc_self hx,ht⟩⟩

theorem moment_bound (hu : ContinuousOn u cylinder) (hp : 0 < P)
    {a : ℝ} (ha : 0 < a) (b : ℝ) :
    ∃ C : ℝ, ∀ t ∈ Icc a b, ∀ {r : ℝ} {w : ℝ → ℝ}, Angular P r w → |moment u P w t| ≤ C := by
  obtain ⟨C,hC⟩ := rectangle hu ha b P
  refine ⟨C,?_⟩
  intro t ht r w hw
  have hc : ‖∫ x in (0:ℝ)..P, w x * u (x,t)‖ ≤ C * |P-0| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    rw [uIoc_of_le hp.le]
    intro x hx
    rw [Real.norm_eq_abs,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hw.bound x)).trans (hC t ht x hx)
  rw [sub_zero,abs_of_pos hp,Real.norm_eq_abs] at hc
  rw [moment,coeff,abs_mul,abs_of_pos (inv_pos.mpr hp)]
  simpa [mul_left_comm,mul_assoc,hp.ne'] using mul_le_mul_of_nonneg_left hc (inv_pos.mpr hp).le

theorem moment_cont (hu : ContinuousOn u cylinder) (hp : 0 < P) (hw : Angular P r w) :
    ContinuousOn (moment u P w) (Ioi 0) := by
  intro y hy
  change 0 < y at hy
  apply ContinuousAt.continuousWithinAt
  obtain ⟨C,hC⟩ := rectangle hu (half_pos hy) (y+1) P
  have ht : ∀ᶠ t in 𝓝 y, t ∈ Icc (y/2) (y+1) := Icc_mem_nhds (half_lt_self hy) (by linarith)
  unfold ContinuousAt moment coeff
  simp only [intervalIntegral.integral_of_le hp.le]
  apply Tendsto.const_mul
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => C) ?_ ?_
    (integrableOn_const (measure_Ioc_lt_top.ne)) ?_
  · exact ht.mono fun t h => (hw.smooth.continuous.mul
      (slice_cont hu ((half_pos hy).trans_le h.1))).aestronglyMeasurable
  · refine ht.mono fun t h => (ae_restrict_mem measurableSet_Ioc).mono fun x hx => ?_
    rw [Real.norm_eq_abs,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hw.bound x)).trans (hC t h x hx)
  refine Eventually.of_forall fun x => ?_
  apply Tendsto.const_mul
  exact (hu.continuousAt (cylinder_open.mem_nhds (show (x,y) ∈ cylinder from hy))).comp_of_eq
    (continuousAt_const.prodMk continuousAt_id) rfl

end AlternatingHeight.Heat.Radial.Modes

end

noncomputable section
/-! The angular coefficient of a continuous distributional solution
satisfies the corresponding one-dimensional equation. -/

open Filter Set
open MeasureTheory

namespace AlternatingHeight.Heat.Radial.Modes
open Effective.Rigid Effective.Rigid.Jet

variable {u ρ : Scalar} {P r : ℝ} {w f : ℝ → ℝ}

private theorem fold_angular (hp : 0 < P) (hw : Angular P r w)
    (hf : Continuous f) (ht : Function.Periodic f P) (A B : ℝ) :
    (∫ x, f x * (deriv (deriv (cut P w)) x * A + cut P w x * B)) =
    (∫ x in (0:ℝ)..P, w x * f x) * (B - r^2 * A) := by
  have hg := cut_smooth P hw.smooth
  have hg' := smooth_deriv hg
  have hg'' := smooth_deriv hg'
  have hk := cut_compact hp w
  have hs := cut_support hp w
  have h := cut_fold hp hw.per
  have h' := h.diff (hg.differentiable (by simp))
  have h'' := h'.diff (hg'.differentiable (by simp))
  have e := h.integral hp hg.continuous hs hf ht
  have e' := h''.integral hp hg''.continuous
    (tsupport_deriv_subset.trans (tsupport_deriv_subset.trans hs)) hf ht
  have ha : Integrable (fun x => deriv (deriv (cut P w)) x * f x) := (hg''.continuous.mul hf).integrable_of_hasCompactSupport (hk.deriv.deriv.mul_right)
    (μ := volume)
  have hb : Integrable (fun x => cut P w x * f x) := (hg.continuous.mul hf).integrable_of_hasCompactSupport hk.mul_right (μ := volume)
  have eh (x : ℝ) : f x * (deriv (deriv (cut P w)) x * A + cut P w x * B) =
      deriv (deriv (cut P w)) x * f x * A + cut P w x * f x * B := by ring
  simp_rw [eh]
  rw [integral_add (ha.mul_const A) (hb.mul_const B),integral_mul_const,integral_mul_const,e,e']
  simp_rw [hw.eigen,mul_assoc (-(r^2))]
  rw [intervalIntegral.integral_const_mul]
  ring

theorem angular_weak (hρ : Conductivity ρ) (hu : ContinuousOn u cylinder)
    (hp : 0 < P) (hper : Period u P) (he : Distribution ρ u)
    (hw : Angular P r w) (φ : ℝ → ℝ) (hφ : Effective.Test (Ioi 0) φ) :
    (∫ y, moment u P w y *
      (deriv (axial ρ * deriv φ) y - r^2 * axial ρ y * φ y)) = 0 := by
  have h := separated hρ hu he (cut_smooth P hw.smooth) (cut_compact hp w) hφ
  have h' : P⁻¹ * (∫ y : ℝ, ∫ x : ℝ, u (x,y) *
      (deriv (deriv (cut P w)) x * (axial ρ * φ) y + cut P w x * deriv (axial ρ * deriv φ) y)) =
      P⁻¹ * 0 := congrArg (fun t => P⁻¹ * t) h
  rw [← integral_const_mul,mul_zero] at h'
  apply Eq.trans _ h'
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only
  by_cases hy : 0 < y
  · rw [fold_angular hp hw (slice_cont hu hy) (slice_period hper hy),moment,coeff,Pi.mul_apply]
    ring
  have hz : y ∉ Ioi (0:ℝ) := hy
  simp [hφ.out hz,(diff_test (axial_test hρ (diff_test hφ))).out hz]

end AlternatingHeight.Heat.Radial.Modes

end

noncomputable section
/-! Two mean-value estimates on one wavelength bound the normalized
flux using only local uniform bounds for the angular moments. -/

open Filter Set
open scoped Topology

namespace AlternatingHeight.Heat.Radial.Modes

private theorem flux_bound {σ Z W : ℝ → ℝ} {t r l C : ℝ}
    (ht : 0 < t) (hr : 0 < r) (hl : 0 ≤ l) (hlr : l ≤ r)
    (hp : ∀ y > 0, 0 < σ y)
    (hZ : ∀ y > 0, HasDerivAt Z (r * ((σ y)⁻¹ * W y)) y)
    (hW : ∀ y > 0, HasDerivAt W (l * (σ y * Z y)) y)
    (hC : ∀ s ∈ Icc t (t+1/r), |σ s| ≤ C ∧ |Z s| ≤ C) :
    |W t| ≤ 3 * C^2 := by
  let b := t + 1/r
  have htb : t < b := lt_add_of_pos_right _ (by positivity)
  have ht' (x : ℝ) (hx : x ∈ Icc t b) : 0 < x := ht.trans_le hx.1
  obtain ⟨c,hc,e⟩ := exists_hasDerivAt_eq_slope Z (fun s => r * ((σ s)⁻¹ * W s)) htb
    (fun x hx => (hZ x (ht' x hx)).continuousAt.continuousWithinAt)
    (fun x hx => hZ x (ht' x (Ioo_subset_Icc_self hx)))
  have hc' := Ioo_subset_Icc_self hc
  have hσ := hp c (ht' c hc')
  have he : W c = σ c * (Z b - Z t) := by
    have hh : b - t = 1/r := add_sub_cancel_left t _
    rw [hh] at e
    field_simp at e
    linarith
  have h₀ := (hC t (left_mem_Icc.mpr htb.le)).2
  have h₁ := (hC b (right_mem_Icc.mpr htb.le)).2
  have h₂ := (hC c hc').1
  have hwc : |W c| ≤ C * (C+C) := by
    rw [he,abs_mul]
    exact mul_le_mul h₂ ((abs_sub _ _).trans (add_le_add h₁ h₀))
      (abs_nonneg _) ((abs_nonneg _).trans h₂)
  obtain ⟨d,hd,e'⟩ := exists_hasDerivAt_eq_slope W (fun s => l * (σ s * Z s)) hc.1
    (fun x hx => (hW x (ht.trans_le hx.1)).continuousAt.continuousWithinAt)
    (fun x hx => hW x (ht.trans hx.1))
  have hd' := hC d ⟨hd.1.le,(hd.2.trans hc.2).le⟩
  have hct := sub_pos.mpr hc.1
  have hf : W c - W t = (l * (c-t)) * (σ d * Z d) := by
    rw [(eq_div_iff hct.ne').mp e' |>.symm]
    ring
  have hlt : l * (c-t) ≤ 1 :=
    calc
      _ ≤ r * (1/r) := mul_le_mul hlr (by unfold b at hc; linarith [hc.2]) hct.le hr.le
      _ = 1 := by field_simp
  have hwct : |W c - W t| ≤ C * C := by
    rw [hf,abs_mul,abs_of_nonneg (mul_nonneg hl hct.le),abs_mul]
    exact (mul_le_of_le_one_left (by positivity : 0 ≤ |σ d| * |Z d|) hlt).trans
      (mul_le_mul hd'.1 hd'.2 (abs_nonneg _) ((abs_nonneg _).trans hd'.1))
  have h := abs_sub (W c) (W c - W t)
  rw [sub_sub_cancel] at h
  nlinarith

variable {σ : ℝ → ℝ} {ω : ℝ} {Z W : ℤ → ℝ → ℝ}

private theorem rates (hω : 0 < ω) (i : ℤ) :
    min 1 ω ≤ rate ω i ∧ 0 ≤ freq ω i ∧ freq ω i ≤ rate ω i := by
  by_cases hi : i = 0
  · subst i
    simp [freq,rate]
  have hn : (1:ℝ) ≤ i.natAbs := by exact_mod_cast Int.natAbs_pos.mpr hi
  rw [rate,ite_eq_right hi,freq]
  exact ⟨(min_le_right _ _).trans (le_mul_of_one_le_right hω.le hn),by positivity,le_rfl⟩

theorem pair_bounded (hω : 0 < ω) (hσ : ContinuousOn σ (Ioi 0)) (hp : ∀ y > 0, 0 < σ y)
    (hZ : ∀ y > 0, ∀ i, HasDerivAt (Z i) (rate ω i * ((σ y)⁻¹ * W i y)) y)
    (hW : ∀ y > 0, ∀ i, HasDerivAt (W i) (freq ω i * (σ y * Z i y)) y)
    (hB : ∀ a > 0, ∀ b, ∃ C : ℝ, ∀ t ∈ Icc a b, ∀ i, |Z i t| ≤ C) :
    Pair σ ω Z W := by
  refine ⟨hZ,hW,?_⟩
  intro y hy
  let d := min 1 ω
  have hd : 0 < d := lt_min zero_lt_one hω
  let b := y + 1 + 1/d
  have hi : Icc (y/2) b ⊆ Ioi 0 := fun _ ht => (half_pos hy).trans_le ht.1
  obtain ⟨L,hL⟩ := isCompact_Icc.exists_bound_of_continuousOn (hσ.mono hi)
  obtain ⟨M,hM⟩ := hB _ (half_pos hy) b
  let C := max L M
  refine ⟨max 1 (max M (3*C^2)), lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  filter_upwards [Icc_mem_nhds (half_lt_self hy) (show y < y+1 by linarith)] with t ht i
  have ht' : t ∈ Icc (y/2) b :=
    ⟨ht.1,ht.2.trans (le_add_of_nonneg_right (by positivity))⟩
  refine ⟨(hM t ht' i).trans (le_max_of_le_right (le_max_left _ _)), ?_⟩
  obtain ⟨hr,hl,hlr⟩ := rates hω i
  apply le_max_of_le_right
  apply le_max_of_le_right
  refine flux_bound (hi ht') (hd.trans_le hr) hl hlr hp (fun x hx => hZ x hx i)
    (fun x hx => hW x hx i) ?_
  intro s hs
  have hs' : s ∈ Icc (y/2) b :=
    ⟨ht.1.trans hs.1,hs.2.trans (add_le_add ht.2 (one_div_le_one_div_of_le hd hr))⟩
  exact ⟨le_max_of_le_left (by simpa using hL s hs'), le_max_of_le_right (hM s hs' i)⟩

theorem normalize (hω : 0 < ω) (hσ : ContinuousOn σ (Ioi 0)) (hp : ∀ y > 0, 0 < σ y)
    (h : ∀ i, ∀ y > 0,
      HasDerivAt (Z i) ((σ y)⁻¹ * W i y) y ∧
      HasDerivAt (W i) (freq ω i ^ 2 * σ y * Z i y) y)
    (hB : ∀ a > 0, ∀ b, ∃ C : ℝ, ∀ t ∈ Icc a b, ∀ i, |Z i t| ≤ C) :
    Pair σ ω Z (fun i t => W i t / rate ω i) := by
  have hr (i : ℤ) : 0 < rate ω i := (lt_min zero_lt_one hω).trans_le (rates hω i).1
  refine pair_bounded hω hσ hp ?_ ?_ hB
  · intro y hy i
    have h' := hr i
    convert (h i y hy).1 using 1
    field_simp
  intro y hy i
  convert (h i y hy).2.div_const (rate ω i) using 1
  by_cases hi : i = 0
  · simp [hi,freq]
  have h' := hr i
  rw [rate,ite_eq_right hi] at h' ⊢
  field_simp

end AlternatingHeight.Heat.Radial.Modes

end

noncomputable section
/-! Locality of the weak equation on the cylinder. -/

open Filter Set
open MeasureTheory
open scoped Topology ContDiff Classical

namespace AlternatingHeight.Heat.Radial.Pull
open Effective Effective.Rigid Effective.Rigid.Jet

variable {ρ u φ ψ : Scalar} {U V : Set Plane}

def Law (ρ u : Scalar) (U : Set Plane) :=
  ∀ φ, Effective.Test U φ → (∫ x, u x * op ρ φ x) = 0

private def dir (a : Plane) (φ : Scalar) (q : Plane) := fderiv ℝ φ q a

private theorem dir_test (hφ : Effective.Test U φ) (a : Plane) : Effective.Test U (dir a φ) := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ φ) := hφ.1.fderiv_right (by simp)
  exact ⟨hd.clm_apply contDiff_const,hφ.2.1.fderiv_apply ℝ a,
    (tsupport_fderiv_apply_subset ℝ a).trans hφ.2.2⟩

private theorem prod_test (hρ : AnalyticOnNhd ℝ ρ U)
    (hφ : Effective.Test U φ) (a : Plane) : Effective.Test U (ρ * dir a φ) := by
  rw [mul_comm]
  exact test_mul (dir_test hφ a) hρ

theorem op_test (hρ : AnalyticOnNhd ℝ ρ U) (hφ : Effective.Test U φ) : Effective.Test U (op ρ φ) :=
  (dir_test (prod_test hρ hφ (1,0)) (1,0)).add (dir_test (prod_test hρ hφ (0,1)) (0,1))

private theorem op_integrable (hρ : Conductivity ρ) (hu : ContinuousOn u cylinder)
    (hφ : Effective.Test cylinder φ) : Integrable (fun x => u x * op ρ φ x) := by
  simp_rw [mul_comm (u _)]
  exact integ_test (op_test hρ.analytic hφ) (hu.locallyIntegrableOn cylinder_open.measurableSet)

private theorem dir_add (hφ : Effective.Test U φ) (hψ : Effective.Test U ψ) (a : Plane) :
    dir a (φ+ψ) = dir a φ + dir a ψ := by
  funext z
  rw [dir, fderiv_add (hφ.1.differentiable (by simp) _) (hψ.1.differentiable (by simp) _)]
  rfl

private theorem op_add (hρ : AnalyticOnNhd ℝ ρ U) (hφ : Effective.Test U φ) (hψ : Effective.Test U ψ) :
    op ρ (φ+ψ) = op ρ φ + op ρ ψ := by
  have he (a : Plane) : dir a (ρ * dir a (φ+ψ)) =
      dir a (ρ * dir a φ) + dir a (ρ * dir a ψ) := by
    rw [dir_add hφ hψ,mul_add]
    exact dir_add (prod_test hρ hφ a) (prod_test hρ hψ a) _
  change dir (1,0) (ρ * dir (1,0) (φ+ψ)) + dir (0,1) (ρ * dir (0,1) (φ+ψ)) = _
  rw [he,he,add_add_add_comm]
  rfl

private theorem split (ho : IsOpen U) (ho' : IsOpen V) (hφ : Effective.Test (U ∪ V) φ) :
    ∃ f g, Effective.Test U f ∧ Effective.Test V g ∧ φ = f+g := by
  let K := tsupport φ \ V
  have hk : IsCompact K := IsCompact.diff hφ.2.1 ho'
  have hu : K ⊆ U := fun _ h => (hφ.2.2 h.1).resolve_right h.2
  obtain ⟨W,hw,hkw,hwu,hc⟩ := exists_open_between_and_isCompact_closure hk ho hu
  obtain ⟨χ,hχ,h1,-⟩ := Effective.cutoff ho hc hwu
  have hs : tsupport (φ - χ*φ) ⊆ tsupport φ ∩ Wᶜ := by
    apply closure_minimal _ ((isClosed_tsupport φ).inter hw.isClosed_compl)
    intro x hx
    change φ x - χ x * φ x ≠ 0 at hx
    exact ⟨subset_tsupport φ (fun hz => hx (by simp [hz])),
      fun hz => hx (by simp [h1 x (subset_closure hz)])⟩
  refine ⟨χ*φ, φ - χ*φ, hχ.mul hφ.1,
    ⟨hφ.1.sub (hχ.1.mul hφ.1),hφ.2.1.sub hφ.2.1.mul_left,?_⟩, by abel⟩
  intro x hx
  by_contra hn
  exact (hs hx).2 (hkw ⟨(hs hx).1,hn⟩)

private theorem union (hρ : Conductivity ρ) (hu : ContinuousOn u cylinder)
    (ho : IsOpen U) (ho' : IsOpen V) (hs : U ⊆ cylinder) (hs' : V ⊆ cylinder)
    (h : Law ρ u U) (h' : Law ρ u V) : Law ρ u (U ∪ V) := by
  intro φ hφ
  obtain ⟨f,g,hf,hg,rfl⟩ := split ho ho' hφ
  have hF := hf.mono hs
  have hG := hg.mono hs'
  rw [op_add hρ.analytic hF hG]
  simp only [Pi.add_apply,mul_add]
  rw [integral_add (op_integrable hρ hu hF) (op_integrable hρ hu hG),h f hf,h' g hg,add_zero]

theorem local_to_global (hρ : Conductivity ρ) (hu : ContinuousOn u cylinder)
    (h : ∀ x ∈ cylinder, ∃ U : Set Plane, x ∈ U ∧ IsOpen U ∧ U ⊆ cylinder ∧ Law ρ u U) :
    Modes.Distribution ρ u := by
  intro φ hφ
  choose V hV using fun x : cylinder => h x.val x.property
  have ho (i : cylinder) := (hV i).2.1
  have hs (s : Finset cylinder) : (⋃ i ∈ s, V i) ⊆ cylinder := by
    exact iUnion₂_subset fun i _ => (hV i).2.2.1
  obtain ⟨s,hc⟩ := IsCompact.elim_finite_subcover hφ.2.1 V ho
    (fun t ht => mem_iUnion.mpr ⟨⟨t,hφ.2.2 ht⟩,(hV _).1⟩)
  suffices he : Law ρ u (⋃ i ∈ s, V i) from he φ ⟨hφ.1,hφ.2.1,hc⟩
  clear hc
  induction s using Finset.induction_on with
  | empty =>
    rw [show (⋃ i ∈ (∅ : Finset cylinder), V i) = ∅ by simp]
    intro ψ hψ
    have ht := op_test (hρ.analytic.mono (empty_subset _)) hψ
    simp [fun x => ht.out (notMem_empty x)]
  | @insert i s _ ih =>
    rw [Finset.set_biUnion_insert]
    exact union hρ hu (ho i) (isOpen_biUnion fun j _ => ho j)
      (hV i).2.2.1 (hs s) (hV i).2.2.2 ih

end AlternatingHeight.Heat.Radial.Pull

end

noncomputable section
/-! A change of coordinates for the slope equation, using one local inverse
on each patch of the cylinder. -/

open Filter Set
open MeasureTheory
open scoped Topology ContDiff

namespace AlternatingHeight.Heat.Radial.Pull
open Effective Effective.Rigid Effective.Rigid.Jet

variable {ρ m v : Scalar} {σ : Plane → Plane} {B : Plane → Form} {D : Set Plane}
    {f : OpenPartialHomeomorph Plane Plane}

private theorem push_test₂ (h : ∀ z ∈ f.target, ContDiffAt ℝ 2 f.symm z) (hv : Effective.Test f.source v) :
    ∃ u, ContDiff ℝ 2 u ∧ HasCompactSupport u ∧ tsupport u ⊆ f.target ∧
      ∀ q ∈ f.source, u ∘ f =ᶠ[𝓝 q] v := by
  let u := f.target.indicator (v ∘ f.symm)
  have hk : IsCompact (f '' tsupport v) :=
    hv.2.1.image_of_continuousOn (f.continuousOn.mono hv.2.2)
  have he : tsupport u ⊆ f '' tsupport v := by
    refine closure_minimal ?_ hk.isClosed
    intro x hx
    have ht : x ∈ f.target := by
      by_contra ha
      exact hx (indicator_of_notMem ha _)
    refine ⟨f.symm x,subset_tsupport v ?_,f.right_inv ht⟩
    exact fun h₀ => hx ((indicator_of_mem ht _).trans h₀)
  refine ⟨u,contDiff_iff_contDiffAt.mpr ?_,hk.of_isClosed_subset (isClosed_tsupport _) he,
    he.trans (image_subset_iff.mpr fun _ hz => f.map_source (hv.2.2 hz)),?_⟩
  · intro x
    by_cases ht : x ∈ f.target
    · apply ((hv.1.of_le (show 2 ≤ (∞ : WithTop ℕ∞) by simp)).contDiffAt.comp x (h _ ht)).congr_of_eventuallyEq
      filter_upwards [f.open_target.mem_nhds ht] with z hz
      exact indicator_of_mem hz _
    have hx : x ∉ tsupport u := by
      intro hx
      obtain ⟨y,hy,rfl⟩ := he hx
      exact ht (f.map_source (hv.2.2 hy))
    apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [(isClosed_tsupport u).isOpen_compl.mem_nhds hx] with z hz
    exact image_eq_zero_of_notMem_tsupport hz
  intro q hq
  filter_upwards [f.open_source.mem_nhds hq] with x hx
  simp [u,f.map_source hx,f.left_inv hx]

def Equation (m : Scalar) (B : Plane → Form) (D : Set Plane) :=
  ∀ ψ : Scalar, ContDiff ℝ 2 ψ → HasCompactSupport ψ → tsupport ψ ⊆ D →
    (∫ p, m p * cof (B p) (fderiv ℝ (fderiv ℝ ψ) p)) = 0

private theorem local_law (hρ : Conductivity ρ) (he : Equation m B D)
    (hs : ∀ q ∈ cylinder, ContDiffAt ℝ 2 σ q)
    (hd : ∀ q ∈ cylinder, (fderiv ℝ σ q).det < 0)
    (hm : ∀ q ∈ cylinder, ∀ u w, B (σ q) (fderiv ℝ σ q u) (J w) =
      ρ q * pair (fderiv ℝ σ q (J u)) w)
    (hh : ∀ q ∈ cylinder, ∀ i : Fin 2, op ρ (fun t => pair (σ t) (axes i)) q = 0)
    (ht : MapsTo σ cylinder D)
    (hi : f.source ⊆ cylinder) (hf : EqOn f σ f.source)
    (hg : ∀ p ∈ f.target, ContDiffAt ℝ 2 f.symm p) :
    Law ρ (m ∘ σ) f.source := by
  intro φ hφ
  obtain ⟨ψ,hψ,hk,hψs,hψe⟩ := push_test₂ hg hφ
  have hj : f.target ⊆ D := by
    intro y hy
    have hx := f.map_target hy
    have h := ht (hi hx)
    rwa [← hf hx,f.right_inv hy] at h
  have heq (q) (hq : q ∈ f.source) : f =ᶠ[𝓝 q] σ :=
    mem_of_superset (f.open_source.mem_nhds hq) fun _ hp => hf hp
  have hF (q) (hq : q ∈ f.source) : HasFDerivAt f (fderiv ℝ σ q) q :=
    ((hs q (hi hq)).differentiableAt (by decide)).hasFDerivAt.congr_of_eventuallyEq (heq q hq)

  have h_out (p) (hp : p ∉ f.target) :
      m p * cof (B p) (fderiv ℝ (fderiv ℝ ψ) p) = 0 := by
    have h0 : fderiv ℝ (fderiv ℝ ψ) p = 0 :=
      image_eq_zero_of_notMem_tsupport fun hx =>
        hp (hψs (tsupport_fderiv_subset ℝ (tsupport_fderiv_subset ℝ hx)))
    simp [h0,cof]
  have h_out' (q) (hq : q ∉ f.source) : (m ∘ σ) q * op ρ φ q = 0 := by
    rw [(op_test (hρ.analytic.mono hi) hφ).out hq,mul_zero]
  rw [← he ψ hψ hk (hψs.trans hj),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero h_out,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero h_out',
    integral_target_eq_integral_abs_det_fderiv_smul volume hF]
  refine setIntegral_congr_fun f.open_source.measurableSet ?_
  intro q hq
  have hx := hi hq
  have hv : ψ ∘ σ =ᶠ[𝓝 q] φ := by
    filter_upwards [hψe q hq,heq q hq] with p h₁ h₂
    simpa [Function.comp_def,h₂] using h₁
  dsimp only
  rw [hf hq,chain (hρ.analytic q hx).differentiableAt (hs q hx) (hd q hx)
    (hm q hx) (hh q hx) hψ hv,smul_eq_mul,Function.comp_apply]
  ring

theorem distribution (hρ : Conductivity ρ) (he : Equation m B D)
    (hc : ContinuousOn m D)
    (hs : ∀ q ∈ cylinder, ContDiffAt ℝ 2 σ q)
    (hd : ∀ q ∈ cylinder, (fderiv ℝ σ q).det < 0)
    (hm : ∀ q ∈ cylinder, ∀ u w, B (σ q) (fderiv ℝ σ q u) (J w) =
      ρ q * pair (fderiv ℝ σ q (J u)) w)
    (hh : ∀ q ∈ cylinder, ∀ i : Fin 2, op ρ (fun t => pair (σ t) (axes i)) q = 0)
    (ht : MapsTo σ cylinder D)
    (hl : ∀ q ∈ cylinder, ∃ f : OpenPartialHomeomorph Plane Plane,
      q ∈ f.source ∧ f.source ⊆ cylinder ∧ EqOn f σ f.source ∧
        ∀ p ∈ f.target, ContDiffAt ℝ 2 f.symm p) :
    Modes.Distribution ρ (m ∘ σ) := by
  refine local_to_global hρ (hc.comp (fun q hq => (hs q hq).continuousAt.continuousWithinAt) ht) ?_
  intro q hq
  obtain ⟨f,hf,hi,hσ,hg⟩ := hl q hq
  exact ⟨_,hf,f.open_source,hi,local_law hρ he hs hd hm hh ht hi hσ hg⟩

end AlternatingHeight.Heat.Radial.Pull
