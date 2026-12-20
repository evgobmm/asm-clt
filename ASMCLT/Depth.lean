module

public import ASMCLT.Tight

@[expose] public section

noncomputable section
/-! An identity for the unintegrated right hand side of the stationary equation. -/

open ASM.Paper ASM.Paper.Stationary ASM.Paper.Resolvent
open ASM.Paper.Bethe
open Filter Set Real
open scoped Topology

namespace AlternatingHeight.Boundary

local notation "a₀" => ASM.Paper.alpha
local notation "I" => Complex.I

def raw (z : Plane) (w : ℂ) : ℂ :=
  combine z (ell (w - (2*a₀ : ℝ)*I)) (ell (w + (2*a₀ : ℝ)*I)) (ell w)

theorem source_raw (P : ℂ →L[ℝ] ℝ) (z : Plane) {t : ℝ} (ht : |t| < a₀) (s : ℝ) :
    source P z ht s = P (raw z (complexShift s t)) := by
  have e₁ : complexShift s t - (2*a₀ : ℝ)*I = complexShift s (t-2*a₀) := by
    simp [complexShift]; ring
  have e₂ : complexShift s t + (2*a₀ : ℝ)*I = complexShift s (t+2*a₀) := by
    simp [complexShift]; ring
  simp only [source,raw,e₁,e₂,combine,shiftedPart,map_add,map_smul]; rfl

theorem raw_zero (z : Plane) {t : ℝ} (ht : |t| < a₀) :
    raw z (t*I) = ↑(3/(4*π)*(1-X z*cos (t/2)-Y z*sin (t/2))/cos (3*t/2) : ℝ) := by
  have h (P : ℂ →L[ℝ] ℝ) : Stationary.response P z 0 ht = P (raw z (t*I)) := by
    simpa [Stationary.response,inverse_at_zero,grid,complexShift] using source_raw P z ht 0
  have hr := phase_dB z (B := 0) ht
  have hi := phase_dTheta z (B := 0) ht
  have hw : boundaryWeight (2*0) = 1 := charge_zero
  have hi₀ : -dTheta (smoothPhase z) (0,t) = 0 := initial_im z t
  rw [smooth_initial z ht,hw,h] at hr
  rw [hw,h,neg_eq_zero.mp hi₀] at hi
  apply Complex.ext
  · rw [Complex.ofReal_re]
    rw [Complex.reCLM_apply] at hr
    linear_combination -hr/2
  · rw [Complex.ofReal_im]
    rw [Complex.imCLM_apply] at hi
    linarith

theorem analytic_ell {w : ℂ} (h : |w.im| < π) : AnalyticAt ℂ ell w := by
  have hne := ell_denominator_ne_zero w.re w.im h
  rw [Complex.re_add_im] at hne
  have hc : AnalyticAt ℂ (fun z : ℂ => Complex.cosh (z/2)) w :=
    Complex.analyticAt_cosh.comp  (f := fun z : ℂ => z/2) analyticAt_id.div_const
  exact analyticAt_const.div ((analyticAt_const.mul hc).mul
    ((analyticAt_const.mul hc).add analyticAt_const)) hne

theorem analytic_raw (z : Plane) {w : ℂ} (hw : |w.im| < a₀) :
    AnalyticAt ℂ (raw z) w := by
  obtain ⟨ha,hb,hc⟩ := ASM.Paper.shift_bounds hw
  have h₁ : |(w - (2*a₀ : ℝ)*I).im| < π := by simpa using ha
  have h₂ : |(w + (2*a₀ : ℝ)*I).im| < π := by simpa using hb
  exact ((analyticAt_const.smul ((analytic_ell h₁).comp (f := fun y : ℂ => y - (2*a₀ : ℝ)*I) (analyticAt_id.sub analyticAt_const))).add
    (analyticAt_const.smul ((analytic_ell h₂).comp (f := fun y : ℂ => y + (2*a₀ : ℝ)*I) (analyticAt_id.add analyticAt_const)))).add
    (analyticAt_const.smul (analytic_ell hc))

def numerator (z : Plane) (w : ℂ) : ℂ :=
  (3 / (4*π) : ℝ) * (1 - X z * Complex.cosh (w/2) + Y z * I * Complex.sinh (w/2))

def denominator (w : ℂ) : ℂ := Complex.cosh (3*w/2)

theorem raw_identity (z : Plane) {w : ℂ} (hw : |w.im| < a₀) :
    raw z w * denominator w = numerator z w := by
  let U := {w : ℂ | |w.im| < a₀}
  have hc : IsPreconnected U := by
    dsimp only [U]; simp_rw [abs_lt]
    exact ((convex_halfSpace_im_gt _).inter (convex_halfSpace_im_lt _)).isPreconnected
  have h₁ : AnalyticOnNhd ℂ (fun v => raw z v * denominator v) U := by
    intro v hv
    exact (analytic_raw z hv).mul (Complex.analyticAt_cosh.comp
      (f := fun y : ℂ => 3*y/2) (analyticAt_const.mul analyticAt_id).div_const)
  have h₂ : AnalyticOnNhd ℂ (numerator z) U := by
    intro v _
    have h : AnalyticAt ℂ (fun y : ℂ => y/2) v := analyticAt_id.div_const
    exact analyticAt_const.mul ((analyticAt_const.sub
      (analyticAt_const.mul (Complex.analyticAt_cosh.comp h))).add
      (analyticAt_const.mul (Complex.analyticAt_sinh.comp h)))
  have ha : 0 < a₀ := by unfold ASM.Paper.alpha; positivity
  refine h₁.eqOn_of_preconnected_of_frequently_eq h₂ hc
    (show (0:ℂ) ∈ U by simpa [U] using ha) ?_ hw
  have ht : Tendsto (fun t : ℝ => (t : ℂ)*I) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using ((Complex.continuous_ofReal.mul continuous_const).tendsto
        (0:ℝ) (f := fun t : ℝ => (t : ℂ)*I)).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact mul_ne_zero (Complex.ofReal_ne_zero.mpr ht) Complex.I_ne_zero
  apply ht.frequently
  apply Eventually.frequently
  filter_upwards [show ∀ᶠ t : ℝ in 𝓝[≠] 0, |t| < a₀ from
    ((continuous_abs.tendsto (0:ℝ)).eventually
      (gt_mem_nhds (by simpa using ha : |(0:ℝ)| < a₀))).filter_mono nhdsWithin_le_nhds] with t ht
  have hc' : cos (3*t/2) ≠ 0 := by
    obtain ⟨h,h'⟩ := abs_lt.mp ht
    unfold ASM.Paper.alpha at h h'
    exact (Real.cos_pos_of_mem_Ioo ⟨by linarith,by linarith⟩).ne'
  rw [raw_zero z ht,denominator,numerator,show 3*((t:ℂ)*I)/2 = ↑(3*t/2:ℝ)*I by push_cast; ring,
    show (t:ℂ)*I/2 = ↑(t/2:ℝ)*I by push_cast; ring,
    Complex.cosh_mul_I,Complex.cosh_mul_I,Complex.sinh_mul_I,← Complex.ofReal_cos,
    ← Complex.ofReal_cos,← Complex.ofReal_sin,← Complex.ofReal_mul,div_mul_cancel₀ _ hc']
  push_cast
  linear_combination -(3/(4*(π:ℂ))) * (Y z:ℂ) * Complex.sin (t/2) * Complex.I_sq

end AlternatingHeight.Boundary

end

noncomputable section
/-! A quantitative lower bound for the stationary width. -/

open ASM.Paper ASM.Paper.Stationary ASM.Paper.Resolvent ASM.Paper.Bethe
open Filter Set Real MeasureTheory
open scoped Topology ComplexConjugate

namespace AlternatingHeight.Boundary

local notation "a₀" => ASM.Paper.alpha

def longitudinal (z : Plane) (t : ℝ) := X z*cos (t/2) + Y z*sin (t/2)
def transverse (z : Plane) (t : ℝ) := Y z*cos (t/2) - X z*sin (t/2)

theorem numerators (z : Plane) (s t : ℝ) :
    (numerator z (complexShift s t)).re =
      3/(4*π) * (1 - longitudinal z t * cosh (s/2)) ∧
    (numerator z (complexShift s t)).im =
      3/(4*π) * transverse z t * sinh (s/2) := by
  have h : complexShift s t / 2 = ↑(s/2 : ℝ) + ↑(t/2 : ℝ)*Complex.I := by
    unfold complexShift; push_cast; ring
  simp only [numerator,h,Complex.cosh_add,Complex.sinh_add,Complex.cosh_mul_I,
    Complex.sinh_mul_I,←Complex.ofReal_cos,←Complex.ofReal_sin,←Complex.ofReal_sinh,
    ←Complex.ofReal_cosh,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,
    Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,Complex.one_re,
    Complex.one_im,Complex.I_re,Complex.I_im,longitudinal,transverse]
  constructor <;> ring

theorem denominators (s t : ℝ) :
    (denominator (complexShift s t)).re = cosh (3*s/2)*cos (3*t/2) ∧
    (denominator (complexShift s t)).im = sinh (3*s/2)*sin (3*t/2) := by
  have h : 3*complexShift s t / 2 = complexShift (3*s/2) (3*t/2) := by
    unfold complexShift; push_cast; ring
  rw [denominator,h,cosh_re_formula,cosh_im_formula]
  simp [complexShift]

theorem raw_signs (z : Plane) {s t : ℝ} (ht : |t| < a₀)
    (h : longitudinal z t * cosh (s/2) < 1) :
    (0 ≤ transverse z t * sin (3*t/2) → 0 < (raw z (complexShift s t)).re) ∧
    (transverse z t * sin (3*t/2) < 0 → 0 < s →
      0 < transverse z t * (raw z (complexShift s t)).im) := by
  have hc : 0 < cos (3*t/2) := by
    obtain ⟨h₁,h₂⟩ := abs_lt.mp ht
    unfold ASM.Paper.alpha at h₁ h₂
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith,by linarith⟩
  let w := complexShift s t
  have hd : 0 < (denominator w).re :=
    (denominators s t).1.symm ▸ mul_pos (cosh_pos _) hc
  have hn : 0 < (numerator z w).re := by
    rw [show w = complexShift s t from rfl,(numerators z s t).1]
    exact mul_pos (by positivity) (sub_pos.mpr h)
  have hne : denominator w ≠ 0 := fun e => by simp [e] at hd
  have hp := Complex.normSq_pos.mpr hne
  have e := raw_identity z (w := w) (by simpa [w,complexShift_im] using ht)
  rw [(eq_div_iff hne).mpr e,Complex.div_re,Complex.div_im]
  constructor
  · intro ha
    apply add_pos_of_pos_of_nonneg (div_pos (mul_pos hn hd) hp)
    apply div_nonneg _ hp.le
    rw [(numerators z s t).2,(denominators s t).2]
    have hb : 0 ≤ sinh (s/2)*sinh (3*s/2) := by
      rcases le_total 0 s with hs|hs
      · exact mul_nonneg (sinh_nonneg_iff.mpr (by linarith)) (sinh_nonneg_iff.mpr (by linarith))
      · exact mul_nonneg_of_nonpos_of_nonpos (sinh_nonpos_iff.mpr (by linarith))
          (sinh_nonpos_iff.mpr (by linarith))
    convert mul_nonneg (by positivity : 0 ≤ 3/(4*π)) (mul_nonneg ha hb) using 1
    ring
  · intro ha hs
    rw [mul_sub,mul_div_assoc',mul_div_assoc']
    apply sub_pos.mpr
    apply lt_of_lt_of_le _ (div_nonneg _ hp.le)
    · apply div_neg_of_neg_of_pos _ hp
      rw [(denominators s t).2]
      convert mul_neg_of_pos_of_neg (mul_pos hn (sinh_pos_iff.mpr (by linarith : 0 < 3*s/2))) ha using 1
      ring
    · rw [(numerators z s t).2]
      convert mul_nonneg (sq_nonneg (transverse z t))
        (mul_nonneg (by positivity : 0 ≤ 3/(4*π)) (mul_nonneg
          (sinh_nonneg_iff.mpr (by linarith : 0 ≤ s/2)) hd.le)) using 1
      ring

theorem raw_mirror (z : Plane) (s t : ℝ) :
    raw z (complexShift (-s) t) = conj (raw z (complexShift s t)) := by
  have he (v : ℝ) : ell (complexShift (-s) v) = conj (ell (complexShift s v)) := by
    rw [show complexShift (-s) v = -conj (complexShift s v) by simp [complexShift]; ring]
    simp [ell,←Complex.cosh_conj,neg_div,map_ofNat]
  have e (r : ℝ) : raw z (complexShift r t) =
      combine z (ell (complexShift r (t-2*a₀))) (ell (complexShift r (t+2*a₀)))
        (ell (complexShift r t)) := by
    unfold raw
    rw [show complexShift r t - (2*a₀ : ℝ)*Complex.I = complexShift r (t-2*a₀) by
          simp [complexShift]; ring,
        show complexShift r t + (2*a₀ : ℝ)*Complex.I = complexShift r (t+2*a₀) by
          simp [complexShift]; ring]
  rw [e,e,he,he,he]
  simp [combine]

theorem response_signs {z : Plane} {B t : ℝ} (hB : 0 < B) (ht : |t| < a₀)
    (h : ∀ s : ℝ, |s| ≤ B → longitudinal z t * cosh (s/2) < 1) :
    0 < Stationary.response Complex.reCLM z B ht ∨
      0 < transverse z t * Stationary.response Complex.imCLM z B ht := by
  let F (P : ℂ →L[ℝ] ℝ) := (source P z ht).comp (grid (-B) (2*B))
  have hf (P : ℂ →L[ℝ] ℝ) (u : Domain) :
      F P u = P (raw z (complexShift (parameterX B u) t)) := source_raw _ _ ht _
  have hL : 0 ≤ 2*B := by positivity
  have hb (u : Domain) : |parameterX B u| ≤ B := by
    change |-B+2*B*u.val| ≤ B
    exact abs_le.mpr ⟨by nlinarith [u.property.1],by nlinarith [u.property.2]⟩
  have step (g : Fields) (hg : 0 < g atOne)
      (hk : 0 ≤ scaledOperator (2*B) (inverse (2*B) g) atOne) : 0 < inverse (2*B) g atOne := by
    have e := DFunLike.congr_fun (sub_scaled_inverse (2*B) g) atOne
    rw [ContinuousMap.sub_apply] at e
    linarith
  rcases le_or_gt 0 (transverse z t * sin (3*t/2)) with ha|ha
  · left
    have hr (u : Domain) : 0 < F Complex.reCLM u := by
      rw [hf]
      exact (raw_signs z ht (h _ (hb u))).1 ha
    apply step _ (hr atOne)
    rw [scaledOperator_apply]
    exact mul_nonneg hL (intervalIntegral.integral_nonneg zero_le_one fun _ _ =>
      mul_nonneg (real_kernel_nonneg _) (inverse_nonneg hL (fun u => (hr u).le) _))
  · right
    let g := transverse z t • F Complex.imCLM
    have he (u : Domain) : g u =
        transverse z t * (raw z (complexShift (parameterX B u) t)).im := by
      simp only [g,ContinuousMap.smul_apply,hf]; rfl
    have ho (u : Domain) : g (unitInterval.symm u) = -g u := by
      rw [he,he,parameterX_symm,raw_mirror,Complex.conj_im,mul_neg]
    have hi (u : Domain) (hu : 0 < parameterX B u) : 0 < g u := by
      rw [he]
      exact (raw_signs z ht (h _ (hb u))).2 ha hu
    have hp : rightPositive g := by
      refine ⟨ContinuousMap.ext ho, fun u hu => ?_⟩
      have h₀ : 0 ≤ parameterX B u := by
        change 0 ≤ -B+2*B*u.val
        nlinarith
      rcases h₀.eq_or_lt with e|e
      · have hh := ho u
        rw [he,he,parameterX_symm,← e,neg_zero] at hh
        rw [he,← e]
        linarith
      · exact (hi u e).le
    have hg := step g (hi atOne (by rwa [right_end]))
      ((scaled_rightPositive hL (inverse_rightPositive hL hp)).2 atOne (by norm_num [atOne]))
    rw [show g = transverse z t • F Complex.imCLM from rfl,map_smul] at hg
    exact hg

theorem stationary_contact {z : Plane} (hz : quarterLiquid z) :
    ∃ s : ℝ, |s| ≤ (liquidParameter z).1 ∧
      1 ≤ longitudinal z (liquidParameter z).2 * cosh (s/2) := by
  by_contra! h
  obtain ⟨⟨hb,ha⟩,hg⟩ := liquid_spec hz
  have ht := abs_lt.mpr ha
  have hr := congrArg Complex.re hg
  have hi := congrArg Complex.im hg
  let B := (liquidParameter z).1
  let t := (liquidParameter z).2
  change dB (smoothPhase z) (B,t) = 0 at hr
  change -dTheta (smoothPhase z) (B,t) = 0 at hi
  rw [phase_dB z ht] at hr
  rw [phase_dTheta z ht,neg_neg] at hi
  have hw : 0 < 2*boundaryWeight (2*B) :=
    mul_pos (by norm_num) (boundaryWeight_pos (mul_nonneg (by norm_num) hb.le))
  have hs := response_signs hb ht h
  rw [(mul_eq_zero.mp hr).resolve_left hw.ne',(mul_eq_zero.mp hi).resolve_left hw.ne',
    mul_zero] at hs
  simp at hs

theorem sinh_bound {x : ℝ} (hx : 0 ≤ x) : sinh x ≤ x*cosh x := by
  rcases hx.eq_or_lt with e|h
  · simp [←e]
  obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope sinh cosh h continuous_sinh.continuousOn
    (fun y _ => hasDerivAt_sinh y)
  rw [sinh_zero,sub_zero,sub_zero,eq_div_iff h.ne'] at he
  rw [← he,mul_comm x]
  apply mul_le_mul_of_nonneg_right _ hx
  exact cosh_le_cosh.mpr (by rw [abs_of_pos hc.1,abs_of_pos h]; exact hc.2.le)

theorem radial_bound {z : Plane} (hz : quarterLiquid z) :
    -arcticPolynomial z ≤ 3/16 * (liquidParameter z).1 ^ 2 := by
  obtain ⟨s,hs,he⟩ := stationary_contact hz
  let t := (liquidParameter z).2
  have hh : longitudinal z t ^ 2 ≤ X z ^ 2 + Y z ^ 2 := by
    have heq : longitudinal z t ^ 2 + transverse z t ^ 2 = X z ^ 2 + Y z ^ 2 := by
      unfold longitudinal transverse
      linear_combination (X z ^ 2 + Y z ^ 2) * (sin_sq_add_cos_sq (t/2))
    linarith [sq_nonneg (transverse z t)]
  let x := |s| / 2
  have he' : 1 ≤ longitudinal z t * cosh x := by
    have ha : x = |s/2| := by simp [x,abs_div]
    rw [ha,cosh_abs]
    exact he
  have hx : 0 ≤ x := by unfold x; positivity
  have hu := pow_le_pow_left₀ (sinh_nonneg_iff.mpr hx) (sinh_bound hx) 2
  have hd := pow_le_pow_left₀ zero_le_one he' 2
  have hr : 1 - longitudinal z t ^ 2 ≤ x^2 := by
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos (cosh_pos x))
    nlinarith only [hu,hd,cosh_sq_sub_sinh_sq x]
  have hx' := pow_le_pow_left₀ (abs_nonneg s) hs 2
  unfold x at hr
  rw [arcticPolynomial_coordinates]
  nlinarith

end AlternatingHeight.Boundary

namespace AlternatingHeight

theorem compact_width {K : Set Plane} (hk : IsCompact K) (hl : K ⊆ liquid) :
    ∃ b : ℝ, 0 < b ∧ ∀ x ∈ K, quarterLiquid (fold x) → b ≤ (liquidParameter (fold x)).1 := by
  rcases K.eq_empty_or_nonempty with rfl|hne
  · exact ⟨1,one_pos,by simp⟩
  have hc : Continuous (fun z => -arcticPolynomial (fold z)) :=
    (arctic_cont.comp (show Continuous fold by unfold fold; fun_prop)).neg
  obtain ⟨z,hz,hm⟩ := hk.exists_isMinOn hne hc.continuousOn
  refine ⟨_,sqrt_pos_of_pos (show 0 < -arcticPolynomial (fold z) from neg_pos.mpr (hl hz).2),
    fun x hx hq => ?_⟩
  apply sqrt_le_iff.mpr
  refine ⟨(liquid_spec hq).1.1.le,(hm hx).trans ?_⟩
  linarith [Boundary.radial_bound hq,sq_nonneg (liquidParameter (fold x)).1]

end AlternatingHeight

end

noncomputable section
/-! A lower bound for the energy in all quarters. -/

open ASM.Paper ASM.Paper.Bethe ASM.Paper.Resolvent ASM.Paper.Surface
open ASM.Paper.Stationary ASM.Paper.Calibration
open Set Real

namespace AlternatingHeight

open Boundary

local notation "a₀" => ASM.Paper.alpha
local notation "k₀" => (3 / (8 * π) : ℝ)

theorem narrow_control :
    ∃ K : ℝ, 0 < K ∧ ∀ p : Plane, parameterStrip p → p.1 ≤ 1 → Controlled p (K/p.1) := by
  obtain ⟨c,hc,h⟩ := high_bound
  refine ⟨(2*k₀)^2/c,by positivity,fun p hp hB => ?_⟩
  let B := p.1
  let u := a₀-p.2
  let v := a₀+p.2
  let m := max u v
  obtain ⟨hu,hv⟩ := angles hp
  have hm : m ∈ Ico 0 (2*a₀) :=
    ⟨hu.1.trans (le_max_left ..),max_lt hu.2 hv.2⟩
  have hd := scale_pos B hm
  have hz : 0 < 2*charge B := mul_pos (by norm_num) (charge_pos hp.1.le)
  have hb : 0 < B := hp.1
  let x := endpoint B u
  let y := endpoint B v
  have he : c*B ≤ (x.re*y.im + y.re*x.im)*scale B m ^ 2 := by
    have hi := (imag_compare hb.le hu).1
    have hj := (imag_compare hb.le hv).1
    have hx := real_compare hb.le hu
    have hy := real_compare hb.le hv
    apply (h B ⟨hb,hB⟩ m ⟨?_,hm.2⟩).trans
    · apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      rcases le_total 0 p.2 with ht|ht
      · rw [show m = v from max_eq_right (by unfold u v; linarith)]
        exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right (hx.2 (by linarith)) hj)
          (mul_nonneg hy.1.le hi)
      · rw [show m = u from max_eq_left (by unfold u v; linarith)]
        exact le_add_of_nonneg_of_le (mul_nonneg hx.1.le hj)
          (mul_le_mul_of_nonneg_right (hy.2 (by linarith)) hi)
    · unfold m u v
      exact le_max_iff.mpr (by rcases le_total 0 p.2 with ht|ht <;> [right; left] <;> linarith)
  obtain ⟨xr,xi⟩ := projection_small hb hu hm (le_max_left ..)
  obtain ⟨yr,yi⟩ := projection_small hb hv hm (le_max_right ..)
  obtain ⟨a,b,d,e⟩ := slope_rows hp
  refine ⟨2 * charge B * (2*k₀ / scale B m), by positivity, ?_⟩
  simp only [slopeDet,a,b,d,e,abs_neg,abs_mul (2*charge p.1),
    abs_of_pos (show 0 < 2 * charge p.1 from hz)]
  refine ⟨mul_le_mul_of_nonneg_left xr hz.le, mul_le_mul_of_nonneg_left yr hz.le,
    mul_le_mul_of_nonneg_left xi hz.le, mul_le_mul_of_nonneg_left yi hz.le, ?_⟩
  change _ ≤ _ / B * ((2*charge B*x.re)*(2*charge B*y.im) - (2*charge B*y.re)* -(2*charge B*x.im))
  field_simp
  nlinarith only [he]

theorem charge_bound {B : ℝ} (hb : 0 ≤ B) : charge B ≤ 8 := by
  let K := scaledOperator (2*B)
  let f : Fields := inverse (2*B) 1
  have hK : ‖K‖ ≤ 7/8 := (scaledOperator_norm (by linarith : 0 ≤ 2*B)).trans (by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)])
  have he : f - K f = 1 := sub_scaled_inverse _ _
  have h₁ : ‖f‖ - ‖K f‖ ≤ 1 :=
    (norm_sub_norm_le f (K f)).trans (by rw [he]; simp)
  have h₂ := (K.le_opNorm f).trans (mul_le_mul_of_nonneg_right hK (norm_nonneg _))
  change f atZero ≤ _
  exact (le_abs_self _).trans ((f.norm_coe_le_norm atZero).trans (by linarith))

theorem metric_lower {p : Plane} (hp : parameterStrip p) {K : ℝ}
    (hk : 0 < K) (hK : Controlled p K) (v : Plane) :
    ‖v‖^2 ≤ 128 * K * energyAt (slopes p) v := by
  obtain ⟨R,hR,ha,hb,hc,hd,hr⟩ := hK
  let s := dTheta slopeY p * v.1 - dTheta slopeX p * v.2
  let t := dB slopeX p * v.2 - dB slopeY p * v.1
  have h {a b x : ℝ} (h₁ : |a| ≤ R) (h₂ : |b| ≤ R)
      (he : slopeDet p * x = a*s+b*t) : slopeDet p * |x| ≤ R*(|s|+|t|) := by
    rw [← abs_of_pos (det_pos hp),← abs_mul,he,mul_add]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul]
    gcongr
  have hu : slopeDet p * ‖v‖ ≤ R*(|s|+|t|) := by
    rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,
      mul_max_of_nonneg _ _ (det_pos hp).le]
    exact max_le (h ha hc (by unfold slopeDet s t; ring))
      (h hb hd (by unfold slopeDet s t; ring))
  have hw : 1 ≤ 64 * weight p.1 := by
    rw [weight,← mul_div_assoc,le_div_iff₀ (sq_pos_of_pos (charge_pos hp.1.le))]
    nlinarith [charge_bound hp.1.le,charge_pos hp.1.le,pi_gt_three]
  have hst : (|s| + |t|)^2 ≤ 2 * (s^2+t^2) := by
    nlinarith [sq_nonneg (|s|-|t|),sq_abs s,sq_abs t]
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos (det_pos hp))
  calc
    _ = (slopeDet p * ‖v‖)^2 := (mul_pow ..).symm
    _ ≤ (R*(|s|+|t|))^2 := pow_le_pow_left₀ (mul_nonneg (det_pos hp).le (norm_nonneg _)) hu 2
    _ ≤ (K*slopeDet p) * (2 * (s^2+t^2)) := by
      rw [mul_pow]
      exact mul_le_mul hr hst (sq_nonneg _) (mul_nonneg hk.le (det_pos hp).le)
    _ ≤ (K*slopeDet p) * (2 * (s^2+t^2)) * (64 * weight p.1) :=
      le_mul_of_one_le_right (by have := det_pos hp; positivity) hw
    _ = _ := by
      have he : slopeDet p * energyAt (slopes p) v = weight p.1 * (s^2+t^2) :=
        metric_formula hp v
      linear_combination -128*K*slopeDet p * he

def margin (z : Plane) := √(-arctic (fold z))

theorem energy_lower :
    ∃ C : ℝ, 0 < C ∧ ∀ z : Plane, quarterLiquid z → ∀ v : Plane,
      √(-arctic z) * ‖v‖^2 ≤ C * energyAt (slopes (liquidParameter z)) v := by
  obtain ⟨A,hA,ha⟩ := narrow_control
  obtain ⟨B,hB,hb⟩ := uniform_control one_pos
  refine ⟨128*(A+B),by positivity,fun z hz v => ?_⟩
  let p := liquidParameter z
  have hp : parameterStrip p := (liquid_spec hz).1
  obtain ⟨K,_,hK⟩ := uniform_control hp.1
  have h₀ := (metric_bounds hp (hK p hp le_rfl) v).1
  rcases le_total p.1 1 with h|h
  · have hw : √(-arctic z) ≤ p.1 := sqrt_le_iff.mpr ⟨hp.1.le,by
      change -arcticPolynomial z ≤ (liquidParameter z).1 ^ 2
      linarith [radial_bound hz,sq_nonneg (liquidParameter z).1]⟩
    have hu := metric_lower hp (div_pos hA hp.1) (ha p hp h) v
    rw [← mul_div_assoc,div_mul_eq_mul_div,le_div_iff₀ hp.1] at hu
    exact (mul_le_mul_of_nonneg_right hw (sq_nonneg _)).trans
      (by change _ ≤ 128*(A+B)*energyAt (slopes p) v; nlinarith [mul_nonneg hB.le h₀])
  · have hw : √(-arctic z) ≤ 1 := sqrt_le_iff.mpr ⟨zero_le_one,by
      change -arcticPolynomial z ≤ _
      rw [arcticPolynomial_coordinates]
      nlinarith [sq_nonneg (X z),sq_nonneg (Y z)]⟩
    have hu := metric_lower hp hB (hb p hp h) v
    exact (mul_le_mul_of_nonneg_right hw (sq_nonneg _)).trans
      (by change _ ≤ 128*(A+B)*energyAt (slopes p) v; nlinarith [mul_nonneg hA.le h₀])

end AlternatingHeight

end

noncomputable section
open ASM.Paper ASM.Paper.Bethe ASM.Paper.Surface ASM.Paper.Stationary ASM.Paper.Resolvent
open Set Real Filter
open scoped Topology
namespace AlternatingHeight

section
/-! The slope chart covers the open lower quarter. -/

local notation "a₀" => ASM.Paper.alpha

theorem fill_increasing {B : ℝ} (hb : 0 ≤ B) :
    MonotoneOn (fun v => filling B (-v)) (Ico 0 (2*a₀)) := by
  have hd (v : ℝ) (hv : v ∈ Ico 0 (2*a₀)) :
      HasDerivAt (fun t => filling B (-t)) (2*charge B*(endpoint B v).im) v := by
    have ha : |-v| < 2*a₀ := by rw [abs_neg,abs_of_nonneg hv.1]; exact hv.2
    simpa [Function.comp_def,endpoint] using ((filling_dv ha B).comp v (hasDerivAt_id v).neg)
  apply monotoneOn_of_deriv_nonneg (convex_Ico ..)
    (fun v hv => (hd v hv).continuousAt.continuousWithinAt)
    (fun v hv => (hd v (interior_subset hv)).differentiableAt.differentiableWithinAt)
  intro v hv
  rw [(hd v (interior_subset hv)).deriv]
  exact mul_nonneg (mul_pos (by norm_num) (charge_pos hb)).le
    (imag_compare hb (interior_subset hv)).1

theorem fill_width_increasing {v : ℝ} (hv : v ∈ Ico 0 (2*a₀)) :
    StrictMonoOn (fun B => filling B (-v)) (Ici 0) := by
  have ha : |-v| < 2*a₀ := by rw [abs_neg,abs_of_nonneg hv.1]; exact hv.2
  apply strictMonoOn_of_deriv_pos (convex_Ici _)
    (fun B _ => (filling_dB ha B).continuousAt.continuousWithinAt)
  intro B hb
  rw [(filling_dB ha B).deriv]
  have hB : 0 ≤ B := interior_subset hb
  exact mul_pos (mul_pos (by norm_num) (charge_pos hB)) (real_compare hB hv).1

theorem terminal_sea {l : ℝ} (hl : 0 < l) :
    Tendsto (fun v : ℝ => (sea (complexShift l (-v))).re) (𝓝 (2*a₀)) (𝓝 0) := by
  let d (v : ℝ) := Complex.cosh (3 * complexShift l (-v) / 4)
  have h : (d (2*a₀)).re = 0 ∧ (d (2*a₀)).im < 0 := by
    have hπ : -(3*(2*a₀))/4 = -(π/2) := by unfold ASM.Paper.alpha; ring
    simp only [d,cosh_re_formula,cosh_im_formula,Complex.div_ofNat_im]
    norm_num [Complex.mul_im,complexShift,hπ]
    exact hl
  have he : d (2*a₀) ≠ 0 := fun e => h.2.ne (congrArg Complex.im e)
  let k := (↑(3/(8*π) : ℝ) : ℂ)
  have hd : Continuous d := by unfold d complexShift; fun_prop
  have ht := (Complex.continuous_re.tendsto _).comp
    ((tendsto_const_nhds (x := k)).div (hd.tendsto _) he)
  have hz : (k / d (2*a₀)).re = 0 := by rw [Complex.div_re,h.1,show k.im = 0 from rfl]; simp
  rw [hz] at ht
  exact ht

theorem terminal_fill {l r : ℝ} (hl : 0 < l) (hr : r < 1/2) :
    ∀ᶠ v in 𝓝[<] (2*a₀), r < filling l (-v) := by
  obtain ⟨B,hB,ht⟩ := ((eventually_gt_atTop l).and ((filling_limit (v := 0)
    (by rw [abs_zero]; unfold ASM.Paper.alpha; positivity)).eventually (lt_mem_nhds hr))).exists
  have ha : 0 < 2*a₀ := by unfold ASM.Paper.alpha; positivity
  have hd := (terminal_sea hl).const_mul (32*(B-l))
  rw [mul_zero] at hd
  filter_upwards [Ioo_mem_nhdsLT ha,mem_nhdsWithin_of_mem_nhds (hd.eventually (gt_mem_nhds (sub_pos.mpr ht)))] with v hv he
  have hv' : v ∈ Ico 0 (2*a₀) := ⟨hv.1.le,hv.2⟩
  have hm := fill_increasing (hl.trans hB).le (left_mem_Ico.mpr ha) hv' hv.1.le
  simp only [neg_zero] at hm
  have hw : |-v| < 2*a₀ := by rw [abs_neg,abs_of_pos hv.1]; exact hv.2
  obtain ⟨b,hb,e⟩ := exists_hasDerivAt_eq_slope _ _ hB
    (fun s _ => (filling_dB hw s).continuousAt.continuousWithinAt)
    (fun s _ => filling_dB hw s)
  have hu := mul_le_mul (mul_le_mul_of_nonneg_left (charge_bound (hl.trans hb.1).le)
    (by norm_num : (0:ℝ) ≤ 2)) (endpoint_bound hl.le hb.1.le hv')
    (real_compare (hl.trans hb.1).le hv').1.le (by norm_num)
  rw [eq_div_iff (sub_pos.mpr hB).ne'] at e
  unfold endpoint at hu
  linarith only [hm,he,e,mul_le_mul_of_nonneg_right hu (sub_pos.mpr hB).le]

theorem ordered_chart {s r : ℝ} (hs : 0 < s) (hsr : s ≤ r) (hr : r < 1/2) :
    ∃ p : Plane, parameterStrip p ∧ slopes p = (s,r) := by
  have hs' := hsr.trans_lt hr
  have ha : 0 < a₀ := by unfold ASM.Paper.alpha; positivity
  obtain ⟨l,R,hl,hb⟩ := width_bounds hs le_rfl hs'
  let g (v : ℝ) := filling (width s v) (v+2*a₀)
  have hx (v : ℝ) (hv : v ∈ Icc (-a₀) 0) := width_spec hs hs' (field_band hv)
  have hc : ContinuousOn g (Ico (-a₀) 0) := by
    intro v hv
    have hi : v ∈ Icc (-a₀) 0 := Ico_subset_Icc_self hv
    have hw := (width_local (band_strip (field_band hi)) (hx _ hi).1 (hx _ hi).2).1
    have ht : |v+2*a₀| < 2*a₀ := abs_lt.mpr ⟨by linarith [hv.1],by linarith [hv.2]⟩
    have h₁ : ContinuousAt (width s) v :=
      hw.continuousAt.comp (f := fun t => (s,t)) (continuousAt_const.prodMk_nhds continuousAt_id)
    exact ((analytic_filling (p := (width s v,v+2*a₀)) ht).continuousAt.comp
      (f := fun t => (width s t,t+2*a₀))
      (h₁.prodMk_nhds (continuousAt_id.add continuousAt_const))).continuousWithinAt
  obtain ⟨w,hw,he⟩ := ((eventually_mem_set.mpr
    (Ioo_mem_nhdsLT (show a₀ < 2*a₀ by linarith))).and (terminal_fill hl hr)).exists
  let v := w-2*a₀
  have hv : v ∈ Ioo (-a₀) 0 := ⟨by unfold v; linarith [hw.1],by unfold v; linarith [hw.2]⟩
  have hw' : w ∈ Ico 0 (2*a₀) := ⟨(ha.trans hw.1).le,hw.2⟩
  have h₀ : g (-a₀) = s := by
    dsimp only [g]
    rw [show -a₀+2*a₀ = a₀ by ring,← filling_even _ (v := a₀)
      (by rw [abs_of_pos ha]; linarith)]
    exact (hx _ (left_mem_Icc.mpr (neg_nonpos.mpr ha.le))).2
  have h₁ : r ≤ g v := by
    have hu := (hb s (left_mem_Icc.mpr le_rfl) v (Ioo_subset_Icc_self hv)).1
    have h := (fill_width_increasing hw').monotoneOn (mem_Ici.mpr hl.le)
      (mem_Ici.mpr (hl.le.trans hu)) hu
    dsimp only [g]
    rw [show v+2*a₀ = w by unfold v; ring,← filling_even _ (v := w)
      (by rw [abs_of_pos (ha.trans hw.1)]; exact hw.2)]
    exact he.le.trans h
  have hi : Icc (-a₀) v ⊆ Ico (-a₀) 0 :=
    fun _ hu => ⟨hu.1,hu.2.trans_lt hv.2⟩
  obtain ⟨u,hu,eu⟩ := intermediate_value_Icc hv.1.le (hc.mono hi)
    (show r ∈ Icc (g (-a₀)) (g v) from ⟨h₀.trans_le hsr,h₁⟩)
  obtain ⟨hp,ep⟩ := hx u (Ico_subset_Icc_self (hi hu))
  refine ⟨(width s u,u+a₀),⟨hp,by dsimp; linarith [hu.1],by dsimp; linarith [hu.2,hv.2]⟩,?_⟩
  change (filling (width s u) (u+a₀-a₀),filling (width s u) (u+a₀+a₀)) = _
  rw [add_sub_cancel_right,ep,show u+a₀+a₀ = u+2*a₀ by ring]
  exact Prod.ext rfl eu

theorem slopes_onto {q : Plane} (hq : q ∈ quarter) :
    ∃ p : Plane, parameterStrip p ∧ slopes p = q := by
  rcases le_total q.1 q.2 with h|h
  · exact ordered_chart hq.1.1 h hq.2.2
  obtain ⟨p,hp,e⟩ := ordered_chart hq.2.1 h hq.1.2
  refine ⟨(p.1,-p.2),⟨hp.1,by dsimp; linarith [hp.2.2],by dsimp; linarith [hp.2.1]⟩,?_⟩
  rw [(reflect_slopes (B := p.1) (abs_lt.mpr hp.2)).1,e]
  rfl
end

section
/-! Distance to the sides of the slope square. -/

local notation "a₀" => ASM.Paper.alpha

def depth (q : Plane) := min (fold q).1 (fold q).2

theorem depth_filling {p : Plane} (hp : parameterStrip p) :
    ∃ v ∈ Icc (-a₀) 0, depth (slopes p) = filling p.1 v := by
  obtain ⟨h₁,h₂⟩ := slopes_bound hp
  have hd : depth (slopes p) = min (slopeX p) (slopeY p) := by
    dsimp only [depth,fold,slopes]
    rw [min_eq_left (show slopeX p ≤ 1-slopeX p by linarith [h₁.2]),
      min_eq_left (show slopeY p ≤ 1-slopeY p by linarith [h₂.2])]
  obtain ⟨hu,hv⟩ := angles hp
  have he : slopeY p = filling p.1 (-(a₀+p.2)) := by
    rw [filling_even _ (v := a₀+p.2) (by rw [abs_of_nonneg hv.1]; exact hv.2)]
    rw [add_comm]; rfl
  have hh : slopeX p = filling p.1 (-(a₀-p.2)) := by rw [neg_sub]; rfl
  rw [hd,hh,he]
  rcases le_total 0 p.2 with ht|ht
  · exact ⟨_,⟨by linarith,by linarith [hp.2.2]⟩,
      min_eq_left (fill_increasing hp.1.le hu hv (by linarith))⟩
  · exact ⟨_,⟨by linarith,by linarith [hp.2.1]⟩,
      min_eq_right (fill_increasing hp.1.le hv hu (by linarith))⟩

theorem depth_comparison :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ p : Plane, parameterStrip p →
      c * min p.1 1 ≤ depth (slopes p) ∧ depth (slopes p) ≤ C * min p.1 1 := by
  let T := Icc (0:ℝ) 1 ×ˢ Icc (-a₀) 0
  let D := dB (fun p : Plane => filling p.1 p.2)
  have ha : 0 < a₀ := by unfold ASM.Paper.alpha; positivity
  have ht {v : ℝ} (hv : v ∈ Icc (-a₀) 0) : |v| < 2*a₀ :=
    lt_of_le_of_lt (field_band hv) (by linarith)
  have hc : ContinuousOn D T := fun p hp =>
    (analyticAt_dB (analytic_filling (p := p) (ht hp.2))).continuousAt.continuousWithinAt
  have hn : T.Nonempty :=
    ⟨(0,0),left_mem_Icc.mpr zero_le_one,right_mem_Icc.mpr (neg_nonpos.mpr ha.le)⟩
  obtain ⟨x,hx,hmin⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMinOn hn hc
  obtain ⟨y,hy,hmax⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn hn hc
  have hpos : 0 < D x := by
    change 0 < deriv (fun b => filling b x.2) x.1
    rw [(filling_dB (ht hx.2) _).deriv]
    exact mul_pos (mul_pos (by norm_num) (charge_pos hx.1.1))
      (rapid_re_pos_of_lt hx.1.1 (band_strip (field_band hx.2)) _)
  have h (v : ℝ) (hv : v ∈ Icc (-a₀) 0) (B : ℝ) (hb : B ∈ Ioc 0 1) :
      D x * B ≤ filling B v ∧ filling B v ≤ D y * B := by
    obtain ⟨b,hb',e⟩ := exists_hasDerivAt_eq_slope (fun b => filling b v)
      (fun b => D (b,v)) hb.1
      (fun s _ => (filling_dB (ht hv) s).continuousAt.continuousWithinAt)
      (fun s _ => (filling_dB (ht hv) s).differentiableAt.hasDerivAt)
    rw [filling_zero,sub_zero,sub_zero] at e
    have hm : (b,v) ∈ T := ⟨⟨hb'.1.le,hb'.2.le.trans hb.2⟩,hv⟩
    exact ⟨(le_div_iff₀ hb.1).mp ((hmin hm).trans_eq e),
      (div_le_iff₀ hb.1).mp (e.symm.trans_le (hmax hm))⟩
  refine ⟨D x,max 1 (D y),hpos,zero_lt_one.trans_le (le_max_left ..),fun p hp => ?_⟩
  obtain ⟨v,hv,e⟩ := depth_filling hp
  rw [e]
  rcases le_total p.1 1 with hb|hb
  · rw [min_eq_left hb]
    obtain ⟨hl,hu⟩ := h _ hv _ ⟨hp.1,hb⟩
    exact ⟨hl,hu.trans (mul_le_mul_of_nonneg_right (le_max_right ..) hp.1.le)⟩
  · rw [min_eq_right hb]
    have h₁ := (h _ hv 1 ⟨one_pos,le_rfl⟩).1
    have h₂ := (filling_strict (field_band hv)).monotoneOn
      (mem_Ici.mpr zero_le_one) (mem_Ici.mpr hp.1.le) hb
    exact ⟨h₁.trans h₂,by rw [mul_one]; linarith [(filling_interior hp.1
      (field_band hv)).2,le_max_left 1 (D y)]⟩

theorem depth_estimates :
    ∃ A : ℝ, 0 < A ∧ ∀ q ∈ quarter,
      ContDiffAt ℝ 2 entropy q ∧ ∀ v : Plane,
        depth q * ‖v‖^2 ≤ A * energyAt q v ∧ depth q * energyAt q v ≤ A * ‖v‖^2 := by
  obtain ⟨K,hK,h⟩ := narrow_control
  obtain ⟨L,hL,h'⟩ := uniform_control one_pos
  obtain ⟨c,C,hc,hC,hd⟩ := depth_comparison
  let D := C * (K+L)
  refine ⟨max (128*D) (8*π*D),by unfold D; positivity, fun q hq => ?_⟩
  obtain ⟨p,hp,rfl⟩ := slopes_onto hq
  refine ⟨(entropy_at_slopes hp (det_pos hp).ne').2.1,fun v => ?_⟩
  have hd' : 0 ≤ depth (slopes p) := (mul_nonneg hc.le
    (le_min hp.1.le zero_le_one)).trans (hd p hp).1
  have ha : ∃ R : ℝ, 0 < R ∧ Controlled p R ∧ depth (slopes p) * R ≤ D := by
    have hu := (hd p hp).2
    rcases le_total p.1 1 with hw|hw
    · rw [min_eq_left hw] at hu
      refine ⟨K/p.1,div_pos hK hp.1,h p hp hw,?_⟩
      rw [← mul_div_assoc,div_le_iff₀ hp.1]
      unfold D
      nlinarith only [mul_le_mul_of_nonneg_right hu hK.le, mul_pos (mul_pos hC hL) hp.1]
    · rw [min_eq_right hw] at hu
      exact ⟨L,hL,h' p hp hw,by unfold D; nlinarith⟩
  obtain ⟨R,hR,hctrl,hu⟩ := ha
  obtain ⟨he,h₁⟩ := metric_bounds hp hctrl v
  exact ⟨(mul_le_mul_of_nonneg_left (metric_lower hp hR hctrl v) hd').trans
    ((show _ ≤ 128 * D * energyAt (slopes p) v by
      nlinarith only [mul_le_mul_of_nonneg_right hu he]).trans
      (mul_le_mul_of_nonneg_right (le_max_left ..) he)),
    (mul_le_mul_of_nonneg_left h₁ hd').trans
      ((show _ ≤ 8*π*D*‖v‖^2 by
         nlinarith only [mul_le_mul_of_nonneg_right hu
           (mul_nonneg pi_pos.le (sq_nonneg ‖v‖))]).trans
        (mul_le_mul_of_nonneg_right (le_max_right ..) (sq_nonneg _)))⟩
end

end AlternatingHeight
