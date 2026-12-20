module

public import ASMCLT.Width
public import ASMLimitShape.ConjugateSlopes
public import ASMLimitShape.QuadrantMaps
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.Probability.Moments.MGFAnalytic
public import ASMLimitShape.VariationalLaw
public import ASMLimitShape.ProfileMaximum
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.Probability.Moments.ComplexMGF

@[expose] public section

noncomputable section
/-! Exact formula for the negative entropy Hessian in stationary coordinates. -/

open ASM.Paper ASM.Paper.Stationary ASM.Paper.Surface ASM.Paper.Resolvent
open ASM.Paper.Bethe ASM.Paper.Calibration Filter Set Real MeasureTheory
open scoped Topology

namespace AlternatingHeight

local notation "a₀" => ASM.Paper.alpha

def Controlled (p : Plane) (K : ℝ) : Prop :=
  ∃ R : ℝ, 0 < R ∧ |dB slopeX p| ≤ R ∧ |dB slopeY p| ≤ R ∧
    |dTheta slopeX p| ≤ R ∧ |dTheta slopeY p| ≤ R ∧ R^2 ≤ K * slopeDet p

theorem uniform_control {b : ℝ} (hb : 0 < b) :
    ∃ K : ℝ, 0 < K ∧ ∀ p : Plane, parameterStrip p → b ≤ p.1 → Controlled p K := by
  obtain ⟨A,hA,h⟩ := uniform_projections hb
  refine ⟨A^4, by positivity, fun p hp hB => ?_⟩
  let B := p.1
  let x := endpoint B (a₀-p.2)
  let y := endpoint B (a₀+p.2)
  obtain ⟨hx,hy⟩ := angles hp
  obtain ⟨xr,xi,xl,xh⟩ := h B hB _ hx
  obtain ⟨yr,yi,yl,yh⟩ := h B hB _ hy
  have hc : 0 < 2 * charge B := mul_pos (by norm_num) (charge_pos hp.1.le)
  have hr := sea_pos B
  have he : (realSea B)^2 ≤ A^2 * (x.re*y.im + y.re*x.im) := by
    have hu : 0 ≤ x.re*y.im := mul_nonneg (real_compare hp.1.le hx).1.le
      (imag_compare hp.1.le hy).1
    have hv : 0 ≤ y.re*x.im := mul_nonneg (real_compare hp.1.le hy).1.le
      (imag_compare hp.1.le hx).1
    rw [sq, mul_add]
    rcases le_total 0 p.2 with ht|ht
    · have h₁ : realSea B ≤ A*x.re := xl (by linarith)
      have h₂ : realSea B ≤ A*y.im := yh (by linarith)
      exact le_add_of_le_of_nonneg ((mul_le_mul h₁ h₂ hr.le (hr.le.trans h₁)).trans_eq
        (by ring)) (mul_nonneg (sq_nonneg _) hv)
    · have h₁ : realSea B ≤ A*y.re := yl (by linarith)
      have h₂ : realSea B ≤ A*x.im := xh (by linarith)
      apply le_add_of_nonneg_of_le (mul_nonneg (sq_nonneg _) hu)
      exact (mul_le_mul h₁ h₂ hr.le (hr.le.trans h₁)).trans_eq (by ring)
  obtain ⟨a,c,d,e⟩ := slope_rows hp
  refine ⟨2 * charge B * (A * realSea B), by positivity, ?_⟩
  simp only [slopeDet, a,c,d,e, abs_neg, abs_mul (2 * charge p.1), abs_of_pos (show 0 < 2 * charge p.1 from hc)]
  refine ⟨mul_le_mul_of_nonneg_left xr hc.le, mul_le_mul_of_nonneg_left yr hc.le,
    mul_le_mul_of_nonneg_left xi hc.le, mul_le_mul_of_nonneg_left yi hc.le, ?_⟩
  change _ ≤ A^4 * ((2*charge B*x.re)*(2*charge B*y.im) - (2*charge B*y.re)* -(2*charge B*x.im))
  linarith only [mul_le_mul_of_nonneg_left he (sq_nonneg (2*charge B*A))]

theorem det_pos {p : Plane} (hp : parameterStrip p) : 0 < slopeDet p := by
  obtain ⟨K,hK,h⟩ := uniform_control hp.1
  obtain ⟨R,hR,_,_,_,_,hd⟩ := h p hp le_rfl
  exact pos_of_mul_pos_right ((sq_pos_of_pos hR).trans_le hd) hK.le

def energyAt (s v : Plane) := -(fderiv ℝ (fderiv ℝ entropy) s v v)

theorem hessian_chain {p : Plane} (hp : parameterStrip p) (u v : Plane) :
    fderiv ℝ (fderiv ℝ entropy) (slopes p) (fderiv ℝ slopes p u) v =
      conjugateForm slopeY p u * v.1 - conjugateForm slopeX p u * v.2 := by
  let E := ContinuousLinearMap.apply ℝ ℝ v
  have hh := (entropy_at_slopes hp (det_pos hp).ne').2.1
  have h₁ := (E.hasFDerivAt.comp (slopes p)
    ((hh.fderiv_right (m := 1) (by decide)).differentiableAt_one.hasFDerivAt)).comp p
    (slopes_analytic (abs_lt.mpr hp.2)).differentiableAt.hasFDerivAt
  obtain ⟨hx,hy⟩ := dual_derivatives (p := p) ⟨hp.1.le,abs_lt.mpr hp.2⟩
  have h₂ := (hy.mul_const v.1).sub (hx.mul_const v.2)
  have he : (E ∘ fderiv ℝ entropy) ∘ slopes =ᶠ[𝓝 p]
      (fun q => dualY q * v.1) - (fun q => dualX q * v.2) := by
    filter_upwards [isOpen_parameter.mem_nhds hp] with q hq
    change fderiv ℝ entropy (slopes q) v = dualY q * v.1 - dualX q * v.2
    rw [(entropy_at_slopes hq (det_pos hq).ne').2.2, dotCL_apply]
    simp [linearValue,flux,dualY,dualX,shiftedDual,sub_eq_add_neg]
  have h := DFunLike.congr_fun (h₁.unique (h₂.congr_of_eventuallyEq he)) u
  rw [mul_comm _ v.1, mul_comm _ v.2]
  exact h

theorem metric_formula {p : Plane} (hp : parameterStrip p) (v : Plane) :
    slopeDet p * energyAt (slopes p) v = weight p.1 *
      ((dTheta slopeY p * v.1 - dTheta slopeX p * v.2)^2 +
        (dB slopeX p * v.2 - dB slopeY p * v.1)^2) := by
  let u : Plane := (dTheta slopeY p * v.1 - dTheta slopeX p * v.2,
    dB slopeX p * v.2 - dB slopeY p * v.1)
  have he : fderiv ℝ slopes p u = slopeDet p • v := by
    obtain ⟨hx,hy⟩ := slope_analytic (abs_lt.mpr hp.2)
    rw [show fderiv ℝ slopes p = _ from
      (hx.differentiableAt.hasFDerivAt.prodMk hy.differentiableAt.hasFDerivAt).fderiv]
    change (fderiv ℝ slopeX p u, fderiv ℝ slopeY p u) = _
    rw [expand (fderiv ℝ slopeX p), expand (fderiv ℝ slopeY p),
      ← dB_eq_fderiv hx.differentiableAt, ← dTheta_eq_fderiv hx.differentiableAt,
      ← dB_eq_fderiv hy.differentiableAt, ← dTheta_eq_fderiv hy.differentiableAt]
    ext <;> simp only [u, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, slopeDet] <;> ring
  have h := hessian_chain hp u v
  rw [he, map_smul, smul_apply, smul_eq_mul] at h
  rw [energyAt, mul_neg, h]
  simp only [conjugateForm, form_apply, u]
  ring

theorem weight_bounds {B : ℝ} (hb : 0 ≤ B) : 0 ≤ weight B ∧ weight B ≤ π := by
  have hl : 0 ≤ 2*B := by linarith
  have h := DFunLike.congr_fun (sub_scaled_inverse (2*B) 1) atZero
  have h₁ : 0 ≤ scaledOperator (2*B) (inverse (2*B) 1) atZero := by
    rw [scaledOperator_apply]
    exact mul_nonneg hl (intervalIntegral.integral_nonneg zero_le_one fun _ _ =>
      mul_nonneg (real_kernel_nonneg _) (inverse_nonneg hl (fun _ => zero_le_one) _))
  change charge B - scaledOperator (2*B) (inverse (2*B) 1) atZero = 1 at h
  rw [weight]
  exact ⟨by positivity, div_le_self pi_pos.le (one_le_pow₀ (by linarith))⟩

theorem metric_bounds {p : Plane} (hp : parameterStrip p) {K : ℝ}
    (hK : Controlled p K) (v : Plane) :
    0 ≤ energyAt (slopes p) v ∧ energyAt (slopes p) v ≤ 8 * π * K * ‖v‖^2 := by
  obtain ⟨R,hR,ha,hb,hc,hd,he⟩ := hK
  obtain ⟨hw,hw'⟩ := weight_bounds hp.1.le
  have h {a b s t : ℝ} (aa : |a| ≤ R) (bb : |b| ≤ R)
      (hs : |s| ≤ ‖v‖) (ht : |t| ≤ ‖v‖) : (a*s - b*t)^2 ≤ (2*R*‖v‖)^2 := by
    rw [← sq_abs]
    apply pow_le_pow_left₀ (abs_nonneg _)
    apply (abs_sub _ _).trans
    rw [abs_mul, abs_mul, mul_assoc, two_mul]
    gcongr
  have hx : |v.1| ≤ ‖v‖ := norm_fst_le v
  have hy : |v.2| ≤ ‖v‖ := norm_snd_le v
  constructor
  · apply nonneg_of_mul_nonneg_right _ (det_pos hp)
    rw [metric_formula hp]
    positivity
  · apply le_of_mul_le_mul_left _ (det_pos hp)
    rw [metric_formula hp]
    apply (mul_le_mul hw' (add_le_add (h hd hc hx hy) (h ha hb hy hx))
      (by positivity) pi_pos.le).trans
    linarith only [mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ π * ‖v‖^2)]

end AlternatingHeight

end

noncomputable section
/-! Regularity is a local property. Transfer it by the two exact reflections. -/

open ASM.Paper ASM.Paper.Surface ASM.Paper.Stationary
open MeasureTheory Set Filter
open scoped Topology

namespace AlternatingHeight

theorem flip_open (v : Bool) {p : Plane} (hp : p ∈ openSquare) : flipPoint v p ∈ openSquare := by
  obtain ⟨⟨a,b⟩,c,d⟩ := hp
  cases v <;> simp only [openSquare, flipPoint, Bool.false_eq_true, ite_false, ite_true,
    mem_prod, mem_Ioo] <;> exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

private theorem flip_smooth (v : Bool) (x : Plane) :
    ContDiffAt ℝ 2 (flipPoint v) x := by
  unfold flipPoint; cases v <;> simp <;> fun_prop

theorem square_nhds {p : Plane} (hp : p ∈ openSquare) : ASM.Paper.square ∈ 𝓝 p :=
  mem_interior_iff_mem_nhds.mp (interior_square.symm ▸ hp)

theorem entropy_reflect (v : Bool) {p : Plane} (hp : p ∈ openSquare)
    (he : ContDiffAt ℝ 2 entropy (flipPoint v p)) : ContDiffAt ℝ 2 entropy p := by
  apply (he.comp p (flip_smooth v p)).congr_of_eventuallyEq
  filter_upwards [square_nhds hp] with x hx
  cases v
  · exact (entropy_mirror_first hx).symm
  · exact (entropy_mirror hx).symm

theorem energy_reflect (i : Bool) {p : Plane} (hp : p ∈ openSquare)
    (he : ContDiffAt ℝ 2 entropy (flipPoint i p)) (v : Plane) :
    ∃ w : Plane, ‖w‖ = ‖v‖ ∧ energyAt p v = energyAt (flipPoint i p) w := by
  obtain ⟨L,hL,hN⟩ : ∃ L : Plane →L[ℝ] Plane, (∀ x, HasFDerivAt (flipPoint i) L x) ∧
      ‖L v‖ = ‖v‖ := by
    cases i
    · refine ⟨_, fun x => ((hasFDerivAt_fst (𝕜 := ℝ) (p := x)).const_sub 1).prodMk
        (hasFDerivAt_snd (𝕜 := ℝ) (p := x)), ?_⟩
      change ‖(-v.1,v.2)‖ = ‖v‖
      simp [Prod.norm_def]
    · refine ⟨_, fun x => (hasFDerivAt_fst (𝕜 := ℝ) (p := x)).prodMk
        ((hasFDerivAt_snd (𝕜 := ℝ) (p := x)).const_sub 1), ?_⟩
      change ‖(v.1,-v.2)‖ = ‖v‖
      simp [Prod.norm_def]
  refine ⟨L v,hN,?_⟩
  let eval (w : Plane) := ContinuousLinearMap.apply ℝ ℝ w
  have hh : (eval v) ∘ fderiv ℝ entropy =ᶠ[𝓝 p]
      ((eval (L v)) ∘ fderiv ℝ entropy) ∘ flipPoint i := by
    filter_upwards [(eventually_mem_set.mpr (square_nhds hp)).eventually_nhds,
      (flip_cont i).continuousAt.eventually (he.eventually (by simp))] with x hx hd
    have e : entropy =ᶠ[𝓝 x] entropy ∘ flipPoint i := by
      filter_upwards [hx] with y hy
      cases i
      · exact (entropy_mirror_first hy).symm
      · exact (entropy_mirror hy).symm
    change fderiv ℝ entropy x v = fderiv ℝ entropy (flipPoint i x) (L v)
    rw [e.fderiv_eq, ((hd.differentiableAt (by decide)).hasFDerivAt.comp x (hL x)).fderiv]
    rfl
  have hd {x : Plane} (h : ContDiffAt ℝ 2 entropy x) (w : Plane) :=
    (eval w).hasFDerivAt.comp x
      (h.fderiv_right (m := 1) (by decide)).differentiableAt_one.hasFDerivAt
  have d := DFunLike.congr_fun ((hd (entropy_reflect i hp he) v).unique
    (((hd he (L v)).comp p (hL p)).congr_of_eventuallyEq hh)) v
  exact congrArg Neg.neg d

def regular (z : Plane) : Prop :=
  DifferentiableAt ℝ candidate z ∧ grad candidate z ∈ openSquare ∧
    ContDiffAt ℝ 2 entropy (grad candidate z) ∧ quarterLiquid (fold z) ∧
    fold (grad candidate z) = slopes (liquidParameter (fold z)) ∧
    ∀ v, ∃ w : Plane, ‖w‖ = ‖v‖ ∧ energyAt (grad candidate z) v =
      energyAt (slopes (liquidParameter (fold z))) w

theorem regular_reflect (v : Bool) {p : Plane} (hp : p ∈ openSquare)
    (h : regular (flipPoint v p)) : regular p := by
  have he : candidate =ᶠ[𝓝 p] mirrorHeight v candidate := by
    filter_upwards [square_nhds hp] with z hz
    have hx : z.1 ∈ Icc (0 : ℝ) 1 := ⟨hz.1.1,hz.2.1⟩
    have hy : z.2 ∈ Icc (0 : ℝ) 1 := ⟨hz.1.2,hz.2.2⟩
    cases v
    · change candidate (z.1,z.2) = z.2 - candidate (1-z.1,z.2)
      rw [candidate_extension.2.2.2.1 _ hx _ hy, sub_sub_cancel]
    · change candidate (z.1,z.2) = z.1 - candidate (z.1,1-z.2)
      rw [candidate_extension.2.2.2.2 _ hx _ hy, sub_sub_cancel]
  have hg : grad candidate p = flipPoint (!v) (grad candidate (flipPoint v p)) := by
    change gradientOf candidate p = flipPoint (!v) (gradientOf candidate (flipPoint v p))
    rw [← mirror_gradient v h.1]
    simp only [gradientOf, he.fderiv_eq]
  have hd : DifferentiableAt ℝ candidate p := by
    rw [he.differentiableAt_iff]
    have hc := h.1.comp p ((flip_smooth v p).differentiableAt (by decide))
    cases v
    · exact differentiableAt_snd.sub hc
    · exact differentiableAt_fst.sub hc
  refine ⟨hd, ?_⟩
  rw [hg]
  have hq := flip_open (!v) h.2.1
  have hh : ContDiffAt ℝ 2 entropy (flipPoint (!v) (flipPoint (!v) (grad candidate (flipPoint v p)))) := by
    rw [flip_involution]
    exact h.2.2.1
  have hf : fold (flipPoint v p) = fold p := by
    cases v <;> simp [fold, flipPoint, min_comm]
  refine ⟨hq, entropy_reflect (!v) hq hh, hf ▸ h.2.2.2.1, ?_, fun u => ?_⟩
  · rw [← hf, ← h.2.2.2.2.1]
    cases v <;> simp [fold,flipPoint,min_comm]
  obtain ⟨w, hw, e⟩ := energy_reflect (!v) hq hh u
  rw [flip_involution] at e
  obtain ⟨t, ht, et⟩ := h.2.2.2.2.2 w
  rw [hf] at et
  exact ⟨t, ht.trans hw, e.trans et⟩

theorem regular_quarter : ∀ᵐ z : Plane, quarterLiquid z → regular z := by
  filter_upwards with z hz
  obtain ⟨h, he, _⟩ := entropy_at_slopes (liquid_spec hz).1 (det_pos (liquid_spec hz).1).ne'
  refine ⟨(candidate_analytic hz).differentiableAt, ?_⟩
  have e : grad candidate z = slopes (liquidParameter z) := by
    simp [grad, candidate_gradient hz, slopes]
  have hf : fold z = z := by
    rw [fold, min_eq_left (by linarith [hz.2.1]), min_eq_left (by linarith [hz.2.2.2.1])]
  rw [e, hf]
  refine ⟨h,he,hz,?_,fun v => ⟨v,rfl,rfl⟩⟩
  obtain ⟨hx,hy⟩ := slopes_bound (liquid_spec hz).1
  dsimp only [fold,slopes]
  rw [min_eq_left (by linarith [hx.2]),min_eq_left (by linarith [hy.2])]

theorem regular_liquid : ∀ᵐ z ∂volume.restrict liquid, regular z := by
  have h := regular_quarter
  have hx := (flip_measure false).quasiMeasurePreserving.ae h
  have hy := (flip_measure true).quasiMeasurePreserving.ae h
  have hxy := (flip_measure false).quasiMeasurePreserving.ae hy
  rw [ae_restrict_iff' (show MeasurableSet liquid by
    have hc : Continuous (fun z => arctic (fold z)) := by unfold arctic fold; fun_prop
    exact (isOpen_Ioo.prod isOpen_Ioo).measurableSet.inter
      (isOpen_lt hc continuous_const).measurableSet)]
  filter_upwards [h, hx, hy, hxy, coordinate_ne (1/2)] with p h₀ h₁ h₂ h₃ hm hp
  have a := hp.1
  have b := hp.2
  obtain ⟨⟨ax,bx⟩,ay,by'⟩ := a
  unfold fold at b
  rcases hm.1.lt_or_gt with x|x <;> rcases hm.2.lt_or_gt with y|y
  · rw [min_eq_left (by linarith), min_eq_left (by linarith)] at b
    exact h₀ ⟨ax, x, ay, y, b⟩
  · rw [min_eq_left (by linarith), min_eq_right (by linarith)] at b
    exact regular_reflect true hp.1 (h₂ ⟨ax, x, sub_pos.mpr by', by change 1-p.2 < _; linarith, b⟩)
  · rw [min_eq_right (by linarith), min_eq_left (by linarith)] at b
    exact regular_reflect false hp.1 (h₁ ⟨sub_pos.mpr bx, by change 1-p.1 < _; linarith, ay, y, b⟩)
  · rw [min_eq_right (by linarith), min_eq_right (by linarith)] at b
    exact regular_reflect false hp.1 (regular_reflect true (flip_open false hp.1)
      (h₃ ⟨sub_pos.mpr bx, by change 1-p.1 < _; linarith, sub_pos.mpr by',
        by change 1-p.2 < _; linarith, b⟩))

theorem hasStiffness_ae :
    ∀ᵐ z ∂volume.restrict liquid, HasStiffness (surface quarterValue) entropy z := by
  rw [surface_eq]
  filter_upwards [regular_liquid] with z hz
  obtain ⟨hc, hp, he, _⟩ := hz
  exact ⟨hc, hp, (he.eventually (by simp)).mono fun _ h => h.differentiableAt (by decide),
    (he.fderiv_right (m := 1) (by decide)).differentiableAt_one⟩

end AlternatingHeight

end

noncomputable section
/-! Cancellation of the two singular denominators at a small width. -/

open ASM.Paper ASM.Paper.Bethe ASM.Paper.Resolvent
open Filter Set Real

namespace AlternatingHeight.Boundary

local notation "a₀" => ASM.Paper.alpha
local notation "k₀" => (3 / (8 * π) : ℝ)
local notation "ch" => Complex.cosh

def scale (s v : ℝ) := ‖ch (3*complexShift s (-v)/4)‖

theorem scale_pos (B : ℝ) {v : ℝ} (hv : v ∈ Ico 0 (2*a₀)) : 0 < scale B v :=
  norm_pos_iff.mpr (sea_den (by rw [complexShift_im,abs_neg,abs_of_nonneg hv.1]; exact hv.2))

theorem scale_mono {B s u v : ℝ} (hB : 0 < B) (hs : B ≤ |s|)
    (hu : 0 ≤ u) (hv : v < 2*a₀) (huv : u ≤ v) : scale B v ≤ scale s u := by
  have hc : cosh (3*B/4) ≤ cosh (3*s/4) := by
    apply cosh_le_cosh.mpr
    rw [abs_div,abs_div,abs_mul,abs_mul,abs_of_pos hB]
    gcongr
  have ht : sin (3*u/4) ≤ sin (3*v/4) :=
    sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos])
      (by unfold ASM.Paper.alpha at hv; linarith) (by linarith)
  apply le_of_sq_le_sq _ (by unfold scale; positivity)
  simp only [scale,norm_cosh_sq,complexShift,Complex.div_ofNat_re,Complex.div_ofNat_im,
    Complex.mul_re,Complex.mul_im]
  norm_num [neg_div]
  have h₁ := pow_le_pow_left₀ (cosh_pos _).le hc 2
  have h₂ := pow_le_pow_left₀ (sin_nonneg_of_nonneg_of_le_pi (by linarith)
    (by unfold ASM.Paper.alpha at hv; linarith [pi_pos])) ht 2
  linarith

theorem projection_small {B u v : ℝ} (hB : 0 < B)
    (hu : u ∈ Ico 0 (2*a₀)) (hv : v ∈ Ico 0 (2*a₀)) (huv : u ≤ v) :
    |(endpoint B u).re| ≤ 2*k₀ / scale B v ∧ |(endpoint B u).im| ≤ 2*k₀ / scale B v := by
  have hd := scale_pos B hv
  have h (P : ℂ →L[ℝ] ℝ) (hp : ∀ z, |P z| ≤ ‖z‖) :
      |P (endpoint B u)| ≤ 2*k₀ / scale B v := by
    have he (s : ℝ) (hs : B ≤ |s|) : |P (sea (complexShift s (-u)))| ≤ k₀ / scale B v := by
      apply (hp _).trans
      change ‖(k₀:ℂ) / _‖ ≤ _
      rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < k₀)]
      exact div_le_div_of_nonneg_left (by positivity) hd (scale_mono hB hs hu.1 hv.2 huv)
    have hw : |-u| < 2*a₀ := by rw [abs_neg,abs_of_nonneg hu.1]; exact hu.2
    have hh := abs_le.mp (projected_bound P hw hB.le (by positivity) he)
    have hl := abs_le.mp (he B (le_abs_self _))
    unfold endpoint
    rw [abs_le,mul_div_assoc]
    constructor <;> linarith
  exact ⟨h Complex.reCLM Complex.abs_re_le_norm,h Complex.imCLM Complex.abs_im_le_norm⟩

theorem factor (z : ℂ) :
    kernelD z * ch (z/4) = ch (3*z/4) * (2*ch (z/2)+1) := by
  have h (x y : ℂ) : 2*ch x * ch y = ch (x+y) + ch (x-y) := by
    rw [Complex.cosh_add,Complex.cosh_sub]; ring
  rw [kernelD,add_mul,h,mul_add,mul_one,
    show ch (3*z/4) * (2*ch (z/2)) = 2*ch (3*z/4)*ch (z/2) by ring,h]
  ring_nf

theorem high_bound :
    ∃ c : ℝ, 0 < c ∧ ∀ B ∈ Ioc (0:ℝ) 1, ∀ v ∈ Ico a₀ (2*a₀),
      c * B ≤ (realSea B/3) * (endpoint B v).im * scale B v ^ 2 := by
  let T := Icc (0:ℝ) 1 ×ˢ Icc a₀ (2*a₀)
  let w (p : Plane) := complexShift p.1 (-p.2)
  let a (p : Plane) := ‖ch (w p/4)‖^2
  let b (p : Plane) := ‖2*ch (w p/2)+1‖^2
  let g (p : Plane) := (realSea p.1/3) * (kernelFactor * (2*sin p.2)) * a p / (b p + 1)
  have ha : 0 < a₀ := by unfold ASM.Paper.alpha; positivity
  have hbp (p : Plane) : 0 < b p + 1 := by unfold b; positivity
  have hs (p : Plane) (hp : p ∈ T) : 0 < sin p.2 :=
    sin_pos_of_pos_of_lt_pi (ha.trans_le hp.2.1)
      (hp.2.2.trans_lt (by unfold ASM.Paper.alpha; linarith [pi_pos]))
  have hap (p : Plane) (hp : p ∈ T) : 0 < a p := by
    have hh : 0 < (ch (w p/4)).re := by
      rw [cosh_re_formula,Complex.div_ofNat_im]
      refine mul_pos (cosh_pos _) (cos_pos_of_mem_Ioo ?_)
      simp only [w,complexShift_im]
      obtain ⟨hl,hr⟩ := hp.2
      unfold ASM.Paper.alpha at hl hr
      constructor <;> linarith [pi_pos]
    exact sq_pos_of_pos (norm_pos_iff.mpr fun e => hh.ne' (by rw [e]; rfl))
  have hc : Continuous g := by
    have h₀ : Continuous realSea := Continuous.div continuous_const (by fun_prop)
      fun _ => (cosh_pos _).ne'
    unfold g
    apply Continuous.div _ _ (fun p => (hbp p).ne')
    all_goals simp only [a,b,w,complexShift]; fun_prop
  obtain ⟨p,hp,hmin⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMinOn
    (show T.Nonempty from ⟨(0,a₀),left_mem_Icc.mpr zero_le_one,left_mem_Icc.mpr (by linarith)⟩)
    hc.continuousOn
  have hpos : 0 < g p := div_pos (mul_pos (mul_pos (div_pos (sea_pos _) (by norm_num))
    (mul_pos kernelFactor_pos (mul_pos (by norm_num) (hs p hp)))) (hap p hp)) (hbp p)
  refine ⟨g p,hpos,fun B hB v hv => ?_⟩
  let q := (B,v)
  have hq : q ∈ T := ⟨⟨hB.1.le,hB.2⟩,hv.1,hv.2.le⟩
  have he := congrArg (fun z : ℂ => ‖z‖^2) (factor (w q))
  simp only [norm_mul,mul_pow] at he
  change ‖kernelD (w q)‖^2 * a q = scale B v ^ 2 * b q at he
  have hr : 0 < realSea B / 3 := div_pos (sea_pos _) (by norm_num)
  obtain ⟨hi,hu⟩ := imag_compare hB.1.le (v := v) ⟨ha.le.trans hv.1,hv.2⟩
  have hk : kernelFactor * (2*sin v) * B ≤ (endpoint B v).im * ‖kernelD (w q)‖^2 := by
    have hn : kernelD (w q) ≠ 0 := by
      have hd : (kernelD (complexShift B (-v))).im < 0 := by
        rw [denom_im]
        exact neg_neg_of_pos (mul_pos (by norm_num)
          (mul_pos (sinh_pos_iff.mpr hB.1) (hs q hq)))
      exact fun e => hd.ne (congrArg Complex.im e)
    rw [← Complex.normSq_eq_norm_sq,← div_le_iff₀ (Complex.normSq_pos.mpr hn)]
    apply le_trans _ hu
    change _ ≤ ((kernelFactor : ℂ) / kernelD (complexShift B (-v))).im
    rw [Complex.div_im,Complex.ofReal_im,Complex.ofReal_re,zero_mul,zero_div,zero_sub,
      denom_im,mul_neg,neg_div,neg_neg]
    apply div_le_div_of_nonneg_right _ (Complex.normSq_nonneg _)
    have hsin : 0 < sin v := hs q hq
    nlinarith only [mul_le_mul_of_nonneg_left (self_le_sinh_iff.mpr hB.1.le)
      (mul_pos kernelFactor_pos hsin).le]
  have hu' := (le_div_iff₀ (hbp q)).mp (show g p ≤ g q from hmin hq)
  apply le_of_mul_le_mul_right _ (hbp q)
  calc
    _ = g p * (b q + 1) * B := by ring
    _ ≤ (realSea B/3) * (kernelFactor * (2*sin v)) * a q * B :=
      mul_le_mul_of_nonneg_right hu' hB.1.le
    _ ≤ (realSea B/3) * (endpoint B v).im * (‖kernelD (w q)‖^2 * a q) := by
      nlinarith only [mul_le_mul_of_nonneg_left hk (mul_pos hr (hap q hq)).le]
    _ ≤ _ := by
      rw [he]
      nlinarith only [mul_nonneg (mul_nonneg hr.le hi) (sq_nonneg (scale B v))]

end AlternatingHeight.Boundary

end

noncomputable section
/-! The exact finite probability space and linearity in the area test. -/

open MeasureTheory Set
open scoped Classical

namespace AlternatingHeight

variable {n : ℕ}

def diagEntry (i j : Fin n) : Entry :=
  ⟨if i = j then 1 else 0, by split <;> simp⟩

private theorem diagLine (i : Fin n) : legalLine (diagEntry i) := by
  have h (t : ℕ) : lineSum (diagEntry i) t = if i.val < t then 1 else 0 := by
    unfold lineSum
    rw [Finset.sum_eq_single i]
    · simp [diagEntry]
    · intro j _ hj
      simp [diagEntry, Ne.symm hj]
    · simp
  exact ⟨fun t _ => by rw [h]; split <;> simp, by simp [h, i.isLt]⟩

instance asmNonempty (n : ℕ) : Nonempty (ASM n) := by
  refine ⟨⟨diagEntry, diagLine, fun j => ?_⟩⟩
  have h : (fun i => diagEntry i j) = diagEntry j := by
    funext i
    simp [diagEntry, eq_comm]
  exact h.symm ▸ diagLine j

instance uniformProbability (n : ℕ) : IsProbabilityMeasure (uniform n) := by
  constructor
  have h : Fintype.card (ASM n) ≠ 0 := Fintype.card_ne_zero
  rw [uniform, Measure.uniformOfFinset_apply]
  simp [ENNReal.div_self, h]

theorem uniformIntegral (g : ASM n → ℝ) :
    (∫ M, g M ∂uniform n) = (∑ M, g M) / Fintype.card (ASM n) := by
  rw [integral_fintype Integrable.of_finite]
  simp [Measure.real, uniform, div_eq_inv_mul, Finset.mul_sum]

theorem continuousHeight (M : ASM n) : Continuous (height M) := by
  unfold height hat
  fun_prop

theorem continuousCentered (M : ASM n) : Continuous (centered M) := by
  unfold centered
  simp only [uniformIntegral]
  exact (continuousHeight M).sub
    ((continuous_finsetSum _ fun B _ => continuousHeight B).div_const _)

theorem continuousOnExtend (f : Test) : ContinuousOn (extend f) square := by
  rw [continuousOn_iff_continuous_domRestrict]
  have h : square.domRestrict (extend f) = f := by
    funext z
    simp [extend]
  rw [h]
  exact f.continuous

theorem testIntegrable (M : ASM n) (f : Test) :
    IntegrableOn (fun z => extend f z * centered M z) square :=
  ((continuousOnExtend f).mul (continuousCentered M).continuousOn).integrableOn_compact
    (isCompact_Icc.prod isCompact_Icc)

def statistic (M : ASM n) : Test →ₗ[ℝ] ℝ where
  toFun := fluctuation M
  map_add' f g := by
    have e : extend (f + g) = fun z => extend f z + extend g z := by
      funext z
      by_cases h : z ∈ square <;> simp [extend, h]
    simp only [fluctuation, e, add_mul]
    exact integral_add (testIntegrable M f) (testIntegrable M g)
  map_smul' a f := by
    have e : extend (a • f) = fun z => a * extend f z := by
      funext z
      by_cases h : z ∈ square <;> simp [extend, h]
    simp only [fluctuation, e, mul_assoc, integral_const_mul, RingHom.id_apply, smul_eq_mul]

theorem meanZero (n : ℕ) (f : Test) :
    (∫ M, fluctuation M f ∂uniform n) = 0 := by
  rw [uniformIntegral]
  suffices (∑ M : ASM n, fluctuation M f) = 0 by rw [this, zero_div]
  unfold fluctuation
  rw [← integral_finsetSum _ fun M _ => testIntegrable M f]
  have h (z : Plane) : ∑ M : ASM n, extend f z * centered M z = 0 := by
    rw [← Finset.mul_sum]
    simp only [centered, uniformIntegral, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    rw [mul_div_cancel₀ _ (by exact_mod_cast Fintype.card_ne_zero (α := ASM n))]
    ring
  simp_rw [h]
  exact integral_zero _ _

end AlternatingHeight

end

noncomputable section
/-! A common exponential tilt of the two matrices leaves every conditional
contrast law unchanged. Only the distribution of the disagreement mask changes. -/

open MeasureTheory ProbabilityTheory Set Real
open scoped Classical

namespace AlternatingHeight

def score (n : ℕ) (f : Test) (M : ASM n) := fluctuation M f

def variance (n : ℕ) (f : Test) := ∫ M, (score n f M)^2 ∂uniform n

namespace Switch

variable {n : ℕ}

end Switch
end AlternatingHeight

end

noncomputable section
/-! Identification of the finite statistics with tests on the compact profile space. -/

open ASM.Paper ASM.Paper.Surface MeasureTheory Set Real Filter
open scoped Topology Classical

namespace AlternatingHeight

variable {n : ℕ}

def encode : Entry ≃ Fin 3 where
  toFun x := ⟨(x.val+1).toNat, by obtain ⟨a,b⟩ := x.property; omega⟩
  invFun x := ⟨integerEntry x, by unfold integerEntry; constructor <;> omega⟩
  left_inv x := by
    obtain ⟨a,b⟩ := x.property
    apply Subtype.ext
    dsimp [integerEntry]
    omega
  right_inv x := by apply Fin.ext; dsimp [integerEntry]; omega

def code (M : ASM n) : ASMCoding n := fun i j => encode (M.val i j)

theorem code_line (l : Fin n → Entry) (t : ℕ) :
    ASM.Paper.lineSum (fun i => encode (l i)) t = lineSum l t := by
  have he (x : Entry) : integerEntry (encode x) = x.val :=
    congrArg Subtype.val (encode.left_inv x)
  simp [ASM.Paper.lineSum, lineSum, he]

theorem valid (M : ASM n) : IsASM (code M) := by
  unfold IsASM code
  simp only [code_line]
  exact ⟨fun i => (M.property.1 i).2, fun j => (M.property.2 j).2,
    fun i k => (M.property.1 i).1 _ (by omega), fun j k => (M.property.2 j).1 _ (by omega)⟩

theorem code_inj : Function.Injective (code (n := n)) := by
  intro M N e
  exact Subtype.ext (funext fun i => funext fun j => encode.injective (congrFun (congrFun e i) j))

def decode (A : ASMCoding n) (ha : IsASM A) : ASM n := by
  let M := fun i j => encode.symm (A i j)
  refine ⟨M, fun i => ⟨fun t ht => ?_, ha.1 i⟩, fun j => ⟨fun t ht => ?_, ha.2.1 j⟩⟩
  · exact ha.2.2.1 i ⟨t,by omega⟩
  · exact ha.2.2.2 j ⟨t,by omega⟩

theorem code_decode (A : ASMCoding n) (ha : IsASM A) : code (decode A ha) = A :=
  funext fun i => funext fun j => encode.apply_symm_apply (A i j)

def profile (M : ASM n) := asmProfile (code M)

theorem profile_mem (hn : 0 < n) (M : ASM n) : profile M ∈ domainProfiles :=
  asm_domain hn (valid M)

end AlternatingHeight

end

noncomputable section
/-! Compactness of the joint laws from bounds on the marginal second moments. -/

open Set Filter MeasureTheory ProbabilityTheory Real
open scoped Topology BoundedContinuousFunction ENNReal Classical

namespace AlternatingHeight

variable {k : ℕ}

def vector (fs : Fin k → Test) {n : ℕ} (M : ASM n) (i : Fin k) := score n (fs i) M

def law (fs : Fin k → Test) (n : ℕ) : ProbabilityMeasure (Fin k → ℝ) :=
  ⟨(uniform n).map (vector fs),
    (Measure.isProbabilityMeasure_map_iff (measurable_of_finite _).aemeasurable).mpr inferInstance⟩

theorem law_integral (fs : Fin k → Test) (n : ℕ) {g : (Fin k → ℝ) → ℝ} (hg : Continuous g) :
    (∫ x, g x ∂(law fs n)) = ∫ M, g (vector fs M) ∂uniform n :=
  integral_map (measurable_of_finite _).aemeasurable hg.aestronglyMeasurable

theorem law_integrable (fs : Fin k → Test) (n : ℕ) {g : (Fin k → ℝ) → ℝ} (hg : Continuous g) :
    Integrable g (law fs n) :=
  (integrable_map_measure hg.aestronglyMeasurable (measurable_of_finite _).aemeasurable).mpr
    Integrable.of_finite

theorem tight {V : Test → ℝ} (hv : ∀ f, Tendsto (fun n => variance n f) atTop (𝓝 (V f)))
    (fs : Fin k → Test) : IsCompact (closure (range (law fs))) := by
  let q (x : Fin k → ℝ) := ∑ i, x i ^ 2
  have hq (x) : 0 ≤ q x := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hc : Continuous q := by unfold q; fun_prop
  have he (n : ℕ) : (∫ x, q x ∂(law fs n)) = ∑ i, variance n (fs i) := by
    rw [law_integral fs n hc]
    exact integral_finsetSum _ fun _ _ => Integrable.of_finite
  obtain ⟨C,hC⟩ := (tendsto_finsetSum Finset.univ fun i _ => hv (fs i)).bddAbove_range
  apply isCompact_closure_of_isTightMeasureSet
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  by_cases h : ε = ⊤
  · exact ⟨∅,isCompact_empty,fun _ _ => h.symm ▸ le_top⟩
  have hp := ENNReal.toReal_pos hε.ne' h
  let R := max 1 (C / ε.toReal)
  have hR : 1 ≤ R := le_max_left ..
  have hR' : 0 < R := zero_lt_one.trans_le hR
  refine ⟨Metric.closedBall 0 R, isCompact_closedBall _ _, ?_⟩
  rintro _ ⟨_,⟨n,rfl⟩,rfl⟩
  let ν : Measure (Fin k → ℝ) := law fs n
  have hs : (Metric.closedBall 0 R)ᶜ ⊆ {x | R ≤ q x} := by
    intro x hx
    change R ≤ q x
    apply le_of_not_gt
    intro hlt
    apply hx
    rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg hR'.le]
    intro i
    have hi : x i ^ 2 ≤ q x := Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    rw [Real.norm_eq_abs,abs_le]
    constructor <;> nlinarith
  apply (ENNReal.toReal_le_toReal (measure_ne_top ν _) h).mp
  apply (measureReal_mono hs (measure_ne_top ν _)).trans
  apply le_of_mul_le_mul_left _ hR'
  apply (mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall hq)
    (law_integrable fs n hc) R).trans
  rw [he]
  exact (show (∑ i, variance n (fs i)) ≤ C from hC (⟨n,rfl⟩)).trans
    ((div_le_iff₀ hp).mp (le_max_right _ _))

theorem project (fs : Fin k → Test) (L : (Fin k → ℝ) →L[ℝ] ℝ) :
    ∃ f : Test, ∀ n (M : ASM n), L (vector fs M) = score n f M := by
  let e (i : Fin k) : Fin k → ℝ := Pi.single i 1
  refine ⟨∑ i, L (e i) • fs i, fun n M => ?_⟩
  have he (x : Fin k → ℝ) : x = ∑ i, x i • e i := by
    ext j
    simp [Finset.sum_apply, e, Pi.single_apply]
  change L (vector fs M) = statistic M _
  rw [he (vector fs M),map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm]
  rfl

end AlternatingHeight
