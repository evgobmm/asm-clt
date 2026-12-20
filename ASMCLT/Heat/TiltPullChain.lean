module

public import ASMCLT.Heat.TensionSeaDerivCompare
public import ASMCLT.Heat.TensionGluing
public import ASMLimitShape.QuarterStream
public import Mathlib.MeasureTheory.Function.Jacobian
public import ASMCLT.Heat.JetCombine

@[expose] public section

noncomputable section
/-! Twice continuous differentiability of the tension on the full open
slope square, including the midlines and their intersection. -/

open ASM.Paper ASM.Paper.Bethe ASM.Paper.Surface ASM.Paper.Stationary
open Real Filter Set
open scoped Topology

namespace AlternatingHeight.Heat.Tension

private theorem join {x : Plane} (hx : x ∈ openSquare) (he : x.1 = 1/2 ∨ x.2 = 1/2)
    {ι : Type*} {l : Filter ι} {p : ι → Plane}
    (hp : ∀ᶠ i in l, parameterStrip (p i))
    (hl : Tendsto (fun i => slopes (p i)) l (𝓝 (fold x))) : Sea.Diagonal l p := by
  have h {y : ℝ} (hy : y ∈ Ioo (0:ℝ) 1) :
      min y (1-y) ∈ Ioo (0:ℝ) (1/2) ∨ min y (1-y) = 1/2 := by
    have h₁ := lt_min hy.1 (sub_pos.mpr hy.2)
    have h₂ : min y (1-y) ≤ 1/2 := by
      linarith only [min_le_left y (1-y),min_le_right y (1-y)]
    exact h₂.lt_or_eq.imp_left (fun ht => ⟨h₁,ht⟩)
  have h₁ : (fold x).1 ∈ Ioo (0:ℝ) (1/2) ∨ (fold x).1 = 1/2 := h hx.1
  have h₂ : (fold x).2 ∈ Ioo (0:ℝ) (1/2) ∨ (fold x).2 = 1/2 := h hx.2
  rcases h₁ with h₁|h₁ <;> rcases h₂ with h₂|h₂
  · rcases he with e|e
    · have := h₁.2
      norm_num [fold,e] at this
    · have := h₂.2
      norm_num [fold,e] at this
  · rw [show fold x = ((fold x).1,1/2) from Prod.ext rfl h₂] at hl
    exact Sea.horizontal hp h₁ hl
  · rw [show fold x = (1/2,(fold x).2) from Prod.ext h₁ rfl] at hl
    exact Sea.vertical hp h₂ hl
  · rw [show fold x = (1/2,1/2) from Prod.ext h₁ h₂] at hl
    exact Sea.center hp hl

variable {p : Plane}

theorem joining_limit (hp : p ∈ openSquare) (he : p.1 = 1/2 ∨ p.2 = 1/2) :
    ∃ A C : ℝ, ∀ v : Plane, Tendsto (fun q => energyAt (fold q) v)
      (𝓝[regularSlopes] p) (𝓝 (A*v.1^2+C*v.2^2)) := by
  classical
  let ξ (q : Plane) := if h : fold q ∈ quarter then (slopes_onto h).choose else 0
  have hξ : ∀ᶠ q in 𝓝[regularSlopes] p, parameterStrip (ξ q) ∧ slopes (ξ q) = fold q := by
    filter_upwards [self_mem_nhdsWithin] with q hq
    change fold q ∈ quarter at hq
    simp only [ξ,dite_eq_left hq]
    exact (slopes_onto hq).choose_spec
  have hf : Continuous fold := by unfold fold; fun_prop
  have hl : Tendsto (fun q => slopes (ξ q)) (𝓝[regularSlopes] p) (𝓝 (fold p)) :=
    ((hf.tendsto p).mono_left nhdsWithin_le_nhds).congr' (hξ.mono fun _ h => h.2.symm)
  obtain ⟨A,C,h⟩ := join hp he (hξ.mono fun _ h => h.1) hl
  refine ⟨A,C,fun v => (h v).congr' ?_⟩
  filter_upwards [hξ] with q hq
  rw [hq.2]

theorem interior_C2 (hp : p ∈ openSquare) : ContDiffAt ℝ 2 tension p :=
  interior_C2_of_limits (all_energy_limit fun _ => joining_limit) hp

theorem strict_gradient (hp : p ∈ openSquare) :
    HasStrictFDerivAt (fderiv ℝ tension) (fderiv ℝ (fderiv ℝ tension) p) p :=
  ((interior_C2 hp).fderiv_right (m := 1) (by decide)).hasStrictFDerivAt (by decide)

theorem continuous_hessian (hp : p ∈ openSquare) :
    ContinuousAt (fderiv ℝ (fderiv ℝ tension)) p :=
  (((interior_C2 hp).fderiv_right (m := 1) (by decide)).fderiv_right
    (m := 0) (by decide)).continuousAt

theorem full_bounds {d : ℝ} (hd : 0 < d) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ p : Plane, d ≤ depth p → Bounds p c C := by
  obtain ⟨c,C,hc,hC,h⟩ := interior_support hd
  refine ⟨c,C,hc,hC,?_⟩
  intro p hm
  have hp := depth_iff.mp (hd.trans_le hm)
  have ht := interior_C2 hp
  exact ⟨ht,(h p hm).2,hessian_bound hp ht (h p hm).2⟩

theorem full_local_bounds (hp : p ∈ openSquare) :
    ∃ r c C : ℝ, 0 < r ∧ 0 < c ∧ 0 < C ∧
      ∀ u : Plane, ‖u-p‖ < r → Bounds u c C := by
  have hd := depth_iff.mpr hp
  obtain ⟨c,C,hc,hC,h⟩ := full_bounds (half_pos hd)
  have he := (continuous_depth.tendsto p).eventually (lt_mem_nhds (half_lt_self hd))
  obtain ⟨r,hr,hu⟩ := Metric.eventually_nhds_iff.mp he
  refine ⟨r,c,C,hr,hc,hC,?_⟩
  intro u hu'
  exact h u (hu (y := u) (by rwa [dist_eq_norm])).le

end AlternatingHeight.Heat.Tension

end

noncomputable section
open ASM.Paper ASM.Paper.Bethe ASM.Paper.Surface ASM.Paper.Stationary
open ASM.Paper.Resolvent ASM.Paper.Calibration Set Filter MeasureTheory Real
open scoped Topology
namespace AlternatingHeight.Heat.LiquidRegular

section
local notation "a₀" => ASM.Paper.alpha

variable {z p q : Plane}

private theorem width_order (hp : parameterStrip p) (hq : parameterStrip q)
    (h : slopes p = slopes q) : q.1 ≤ p.1 := by
  by_contra! hb
  rcases le_total p.2 q.2 with ht|ht
  · have he (w : Plane) (hw : parameterStrip w) :
        (slopes w).2 = filling w.1 (-(a₀+w.2)) := by
      have hv := (angles hw).2
      rw [filling_even _ (v := a₀+w.2) (by rw [abs_of_nonneg hv.1]; exact hv.2)]
      rw [add_comm]
      rfl
    have hlt : (slopes p).2 < (slopes q).2 := by
      rw [he p hp,he q hq]
      exact (fill_increasing hp.1.le (angles hp).2 (angles hq).2 (by gcongr)).trans_lt
        (fill_width_increasing (angles hq).2 hp.1.le hq.1.le hb)
    exact hlt.ne (congrArg Prod.snd h)
  · have he (w : Plane) : (slopes w).1 = filling w.1 (-(a₀-w.2)) := by rw [neg_sub]; rfl
    have hlt : (slopes p).1 < (slopes q).1 := by
      rw [he,he]
      exact (fill_increasing hp.1.le (angles hp).1 (angles hq).1 (by gcongr)).trans_lt
        (fill_width_increasing (angles hq).1 hp.1.le hq.1.le hb)
    exact hlt.ne (congrArg Prod.fst h)

private theorem theta_order {B : ℝ} (hb : 0 < B) :
    StrictMonoOn (fun t => slopeY (B,t) - slopeX (B,t)) (Ioo (-a₀) a₀) := by
  have hd (t : ℝ) (ht : t ∈ Ioo (-a₀) a₀) :
      HasDerivAt (fun v => slopeY (B,v) - slopeX (B,v))
        (dTheta slopeY (B,t) - dTheta slopeX (B,t)) t := by
    obtain ⟨a,b⟩ := slope_analytic (p := (B,t)) (abs_lt.mpr ht)
    have h : DifferentiableAt ℝ (fun v : ℝ => (B,v)) t :=
      by fun_prop
    exact (b.differentiableAt.comp t h).hasDerivAt.sub (a.differentiableAt.comp t h).hasDerivAt
  apply strictMonoOn_of_deriv_pos (convex_Ioo ..)
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
  intro t ht
  rw [(hd t (interior_subset ht)).deriv]
  have hp : parameterStrip (B,t) := ⟨hb,show t ∈ Ioo (-a₀) a₀ from interior_subset ht⟩
  obtain ⟨_,hx,_,hy⟩ := slope_rows hp
  have hc := charge_pos hb.le
  have hx' := (imag_compare hb.le (angles hp).1).1
  have hy' := (imag_compare hb.le (angles hp).2).1
  have a : dTheta slopeX (B,t) ≤ 0 := by rw [hx]; exact neg_nonpos.mpr (by positivity)
  have b : 0 ≤ dTheta slopeY (B,t) := by rw [hy]; positivity
  by_contra! hn
  have h := det_pos hp
  rw [slopeDet,show dTheta slopeY (B,t) = 0 by linarith,
    show dTheta slopeX (B,t) = 0 by linarith] at h
  simp at h

private theorem slopes_inj (hp : parameterStrip p) (hq : parameterStrip q)
    (h : slopes p = slopes q) : p = q := by
  have hw := le_antisymm (width_order hq hp h.symm) (width_order hp hq h)
  rcases p with ⟨b,t⟩
  rcases q with ⟨d,u⟩
  dsimp only at hw
  subst d
  have he := (theta_order hp.1).injOn hp.2 hq.2
    (congrArg (fun w : Plane => w.2 - w.1) h)
  exact Prod.ext rfl he

private theorem critical_zero (hp : parameterStrip p) (hg : gradient z p = 0)
    (w : Plane) : fderiv ℝ (smoothPhase z) p w = 0 := by
  have h := (smoothPhase_analytic z (p := p) (abs_lt.mpr hp.2)).differentiableAt
  have a : dB (smoothPhase z) p = 0 := congrArg Complex.re hg
  have b : -dTheta (smoothPhase z) p = 0 := congrArg Complex.im hg
  rw [expand,← dB_eq_fderiv h,← dTheta_eq_fderiv h,a,neg_eq_zero.mp b]
  simp

private theorem chart_inj (hp : parameterStrip p)
    (hz : gradient z p = 0) (hq : gradient q p = 0) : z = q := by
  have ht := abs_lt.mpr hp.2
  obtain ⟨hx,hy⟩ := slope_analytic (p := p) ht
  have hd := ((smoothPhase_analytic z (p := p) ht).differentiableAt.hasFDerivAt.sub
    (smoothPhase_analytic q (p := p) ht).differentiableAt.hasFDerivAt)
  have he := (hx.differentiableAt.hasFDerivAt.const_mul (z.1-q.1)).add
    (hy.differentiableAt.hasFDerivAt.const_mul (z.2-q.2))
  have h := hd.unique (he.congr_of_eventuallyEq (Eventually.of_forall fun x => by
    change smoothPhase z x - smoothPhase q x = _
    rw [smooth_linear,smooth_linear,Pi.add_apply]
    ring))
  have h₀ (w : Plane) := DFunLike.congr_fun h w
  simp only [sub_apply,critical_zero hp hz,critical_zero hp hq,
    add_apply,smul_apply,smul_eq_mul,sub_zero] at h₀
  have h₁ := h₀ (1,0)
  have h₂ := h₀ (0,1)
  rw [← dB_eq_fderiv hx.differentiableAt,← dB_eq_fderiv hy.differentiableAt] at h₁
  rw [← dTheta_eq_fderiv hx.differentiableAt,← dTheta_eq_fderiv hy.differentiableAt] at h₂
  apply Prod.ext
  · apply mul_left_cancel₀ (det_pos hp).ne'
    rw [slopeDet]
    linear_combination -dTheta slopeY p * h₁ + dB slopeY p * h₂
  · apply mul_left_cancel₀ (det_pos hp).ne'
    rw [slopeDet]
    linear_combination dTheta slopeX p * h₁ - dB slopeX p * h₂

theorem grad_eq (hz : quarterLiquid z) :
    grad candidate z = slopes (liquidParameter z) := by
  simp [grad, candidate_gradient hz, slopes]

theorem grad_inj : InjOn (grad candidate) {z | quarterLiquid z} := by
  intro z hz q hq he
  rw [grad_eq hz, grad_eq hq] at he
  obtain ⟨hp,hg⟩ := liquid_spec hz
  obtain ⟨hp',hg'⟩ := liquid_spec hq
  rw [← slopes_inj hp hp' he] at hg'
  exact chart_inj hp hg hg'

theorem grad_analytic (hz : quarterLiquid z) :
    AnalyticAt ℝ (grad candidate) z := by
  apply ((slopes_analytic (p := liquidParameter z) (abs_lt.mpr (liquid_spec hz).1.2)).comp
    (liquid_analytic hz)).congr
  filter_upwards [isOpen_liquid.mem_nhds hz] with q hq
  exact (grad_eq hq).symm

theorem det_formula (A : Plane →L[ℝ] Plane) :
    A.det = (A (1,0)).1 * (A (0,1)).2 - (A (1,0)).2 * (A (0,1)).1 := by
  change LinearMap.det A.toLinearMap = _
  rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ)]
  rw [Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, mul_comm]
end

section
local notation "e₁" => ((1,0):Plane)
local notation "e₂" => ((0,1):Plane)
local notation "Flux" => (Plane →L[ℝ] ℝ)

variable {z : Plane}

theorem quarter_regular (hz : quarterLiquid z) : regular z := by
  obtain ⟨h, he, _⟩ := entropy_at_slopes (liquid_spec hz).1 (det_pos (liquid_spec hz).1).ne'
  refine ⟨(candidate_analytic hz).differentiableAt, ?_⟩
  have hf : fold z = z := by
    rw [fold, min_eq_left (by linarith [hz.2.1]), min_eq_left (by linarith [hz.2.2.2.1])]
  rw [grad_eq hz, hf]
  refine ⟨h,he,hz,?_,fun v => ⟨v,rfl,rfl⟩⟩
  obtain ⟨hx,hy⟩ := slopes_bound (liquid_spec hz).1
  dsimp only [fold,slopes]
  rw [min_eq_left (by linarith [hx.2]),min_eq_left (by linarith [hy.2])]

private def turn : Plane →L[ℝ] Plane :=
  (-ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)

private theorem stream_deriv (hz : quarterLiquid z) :
    HasFDerivAt stream ((fderiv ℝ tension (grad candidate z)).comp turn) z := by
  have hq : z ∈ quarter := ⟨⟨hz.1,hz.2.1⟩,hz.2.2.1,hz.2.2.2.1⟩
  apply (stream_off hq hz.2.2.2.2.ne).congr_fderiv
  apply ContinuousLinearMap.ext
  intro v
  have hp := (liquid_spec hz).1
  rw [grad_eq hz,tension,fderiv_neg,(entropy_at_slopes hp (det_pos hp).ne').2.2]
  simp [streamGradient,quarterParameter,hz,form_apply,dotCL_apply,linearValue,flux,
    dualY,dualX,shiftedDual,turn,sub_eq_add_neg]

theorem trace_zero (hz : quarterLiquid z) :
    let A := fderiv ℝ (grad candidate) z
    let B := fderiv ℝ (fderiv ℝ tension) (grad candidate z)
    B (A e₁) e₁ + B (A e₂) e₂ = 0 := by
  let P : Flux →L[ℝ] Flux := (ContinuousLinearMap.compL ℝ Plane Plane ℝ).flip turn
  have h := P.hasFDerivAt.comp z
    ((Tension.strict_gradient (quarter_regular hz).2.1).hasFDerivAt.comp z
      (grad_analytic hz).differentiableAt.hasFDerivAt)
  have he := second_derivative_symmetric_of_eventually (f := stream)
    (Filter.eventually_of_mem (isOpen_liquid.mem_nhds hz) fun _ hq => stream_deriv hq) h e₁ e₂
  let A := fderiv ℝ (grad candidate) z
  let B := fderiv ℝ (fderiv ℝ tension) (grad candidate z)
  change B (A e₁) (turn e₂) = B (A e₂) (turn e₁) at he
  rw [show turn e₂ = -e₁ by ext <;> simp [turn],show turn e₁ = e₂ by ext <;> simp [turn],
    map_neg] at he
  exact neg_eq_iff_add_eq_zero.mp he

theorem symmetric (hz : quarterLiquid z) :
    let A := fderiv ℝ (grad candidate) z
    (A e₁).2 = (A e₂).1 := by
  let E : Plane →L[ℝ] Flux :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (ContinuousLinearMap.fst ℝ ℝ ℝ)) +
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ContinuousLinearMap.snd ℝ ℝ ℝ))
  have hd : ∀ᶠ q in 𝓝 z, HasFDerivAt candidate (E (grad candidate q)) q := by
    filter_upwards [isOpen_liquid.mem_nhds hz] with q hq
    apply (candidate_analytic hq).differentiableAt.hasFDerivAt.congr_fderiv
    exact ContinuousLinearMap.ext (expand _)
  have h := second_derivative_symmetric_of_eventually hd
    (E.hasFDerivAt.comp z (grad_analytic hz).differentiableAt.hasFDerivAt) e₁ e₂
  simpa [E] using h

private theorem vec (v : Plane) : v = v.1 • e₁ + v.2 • e₂ := by ext <;> simp

private theorem cofactor {A : Plane →L[ℝ] Plane} {B : Plane →L[ℝ] Flux}
    (hs : (A e₁).2 = (A e₂).1) (ht : B (A e₁) e₁ + B (A e₂) e₂ = 0) :
    B (A e₁) (A e₁) = -A.det * B e₂ e₂ ∧
    B (A e₂) (A e₂) = -A.det * B e₁ e₁ := by
  have h (x y : Plane) :
      B x y = x.1 * (B e₁ e₁*y.1+B e₁ e₂*y.2) + x.2 * (B e₂ e₁*y.1+B e₂ e₂*y.2) := by
    conv_lhs => rw [vec x,map_add,map_smul,map_smul,add_apply,smul_apply,smul_apply,
      smul_eq_mul,smul_eq_mul,expand,expand (B e₂)]
  rw [h (A e₁),h (A e₂),det_formula,hs]
  rw [h (A e₁),h (A e₂),hs] at ht
  simp only [mul_zero,mul_one,zero_add,add_zero] at ht
  constructor
  · linear_combination (A e₁).1*ht
  · linear_combination (A e₂).2*ht

private theorem norm_bound (A : Plane →L[ℝ] Plane) :
    ‖A‖^2 ≤ 2 * (‖A e₁‖^2 + ‖A e₂‖^2) := by
  have h : ‖A‖ ≤ ‖A e₁‖ + ‖A e₂‖ := by
    apply A.opNorm_le_bound (by positivity)
    intro v
    conv_lhs => rw [vec v,map_add,map_smul,map_smul]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_smul,add_mul,mul_comm ‖A e₁‖,mul_comm ‖A e₂‖]
    exact add_le_add (mul_le_mul_of_nonneg_right (norm_fst_le _) (norm_nonneg _))
      (mul_le_mul_of_nonneg_right (norm_snd_le _) (norm_nonneg _))
  nlinarith [sq_nonneg (‖A e₁‖ - ‖A e₂‖), pow_le_pow_left₀ (norm_nonneg _) h 2]

private theorem distortion {c C : ℝ} (hc : 0 < c) (hz : quarterLiquid z)
    (hb : Tension.Bounds (grad candidate z) c C) :
    let A := fderiv ℝ (grad candidate) z
    ‖A‖^2 ≤ (4 * C / c) * |A.det| := by
  let A := fderiv ℝ (grad candidate) z
  let B := fderiv ℝ (fderiv ℝ tension) (grad candidate z)
  have h (u v : Plane) (hv : ‖v‖ = 1) (he : B u u = -A.det * B v v) :
      c * ‖u‖^2 ≤ C * |A.det| := by
    have hb₁ : 2*c*‖u‖^2 ≤ B u u := (hb.2.2 u).1
    have hb₂ : 0 ≤ B v v := le_trans (by positivity) (hb.2.2 v).1
    have hb₃ := (hb.2.2 v).2
    rw [hv,one_pow,mul_one] at hb₃
    rw [he] at hb₁
    linarith [hb₁.trans (mul_le_mul (neg_le_abs _) hb₃ hb₂ (abs_nonneg _))]
  have hw := cofactor (symmetric hz) (trace_zero hz)
  have h₁ := h _ _ (by simp [Prod.norm_def]) hw.1
  have h₂ := h _ _ (by simp [Prod.norm_def]) hw.2
  refine (norm_bound A).trans ?_
  rw [div_mul_eq_mul_div,le_div_iff₀ hc]
  linarith

theorem energy {K : Set Plane} (hk : IsCompact K) (hl : K ⊆ liquid) :
    IntegrableOn (fun z => ‖fderiv ℝ (grad candidate) z‖^2)
      (K ∩ {z | quarterLiquid z}) := by
  let D := K ∩ {z | quarterLiquid z}
  have hm : MeasurableSet D := hk.measurableSet.inter isOpen_liquid.measurableSet
  have hs : grad candidate '' D ⊆ square := by
    rintro _ ⟨z,hz,rfl⟩
    exact Tension.mem_square (quarter_regular hz.2).2.1
  have hd (z) (hz : z ∈ D) : HasFDerivWithinAt (grad candidate)
      (fderiv ℝ (grad candidate) z) D z :=
    (grad_analytic hz.2).differentiableAt.hasFDerivAt.hasFDerivWithinAt
  have hj := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul
    volume hm hd (grad_inj.mono inter_subset_right) (fun _ => (1 : ℝ))).mp
    ((integrableOn_const compact_square.measure_lt_top.ne).mono_set hs)
  simp only [smul_eq_mul,mul_one] at hj
  obtain ⟨d,hd,h⟩ := compact_depth hk hl
  obtain ⟨c,C,hc,_,hB⟩ := Tension.full_bounds hd
  have hg : ContinuousOn (fun z => ‖fderiv ℝ (grad candidate) z‖^2) D := by
    intro z hz
    exact (((grad_analytic hz.2).fderiv.continuousAt.norm).pow 2).continuousWithinAt
  apply ((show Integrable _ (volume.restrict D) from hj).const_mul (4*C/c)).mono'
    (hg.aestronglyMeasurable hm)
  filter_upwards [ae_restrict_mem hm] with z hz
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  exact distortion hc hz.2 (hB _ (h _ hz.1 (quarter_regular hz.2)))

open Metric

/-- On every sufficiently small ball the energy is small, even at seams. -/
theorem energy_small {K : Set Plane} (hk : IsCompact K) (hl : K ⊆ liquid)
    (z : Plane) {δ : ℝ} (hδ : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ ∀ T : Set Plane, T ⊆ K → T ⊆ {y | quarterLiquid y} →
      T ⊆ closedBall z η →
      (∫ y in T, ‖fderiv ℝ (grad candidate) y‖^2) ≤ δ := by
  let D := K ∩ {z | quarterLiquid z}
  let f (y : Plane) := ‖fderiv ℝ (grad candidate) y‖^2
  have hf : Integrable f (volume.restrict D) := energy hk hl
  have hlim : Tendsto (fun η : ℝ => ∫ y in closedBall z η, f y ∂volume.restrict D)
      (𝓝[>] 0) (𝓝 0) := by
    simp_rw [← integral_indicator measurableSet_closedBall]
    have h := tendsto_integral_filter_of_dominated_convergence
      (μ := volume.restrict D) (l := 𝓝[>] (0:ℝ)) (f := fun _ => (0:ℝ))
      (F := fun η => (closedBall z η).indicator f) (fun y => ‖f y‖)
      (Eventually.of_forall fun _ =>
        hf.aestronglyMeasurable.indicator measurableSet_closedBall)
      (Eventually.of_forall fun η => Eventually.of_forall fun y => norm_indicator_le_norm_self _ _)
      hf.norm
    simp only [integral_zero] at h
    apply h
    have hn : ∀ᵐ y ∂volume.restrict D, y ≠ z := by rw [ae_iff]; simp
    filter_upwards [hn] with y hy
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds
      (Iio_mem_nhds (dist_pos.mpr hy))] with η hη
    exact (indicator_of_notMem ((show y ∉ closedBall z η by exact not_le.mpr hη)) f).symm
  obtain ⟨η,h,hη⟩ := ((hlim.eventually_lt_const hδ).and (show ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t from self_mem_nhdsWithin)).exists
  refine ⟨η,hη,fun T ht hq hu => le_trans ?_ h.le⟩
  rw [Measure.restrict_restrict measurableSet_closedBall]
  exact setIntegral_mono_set ((energy hk hl).mono_set inter_subset_right)
    (Eventually.of_forall fun _ => sq_nonneg _)
    (Eventually.of_forall fun y hy => ⟨hu hy,ht hy,hq hy⟩)
end

section
open Metric
variable {z y : Plane} {r a : ℝ}

def center (z : Plane) (r a : ℝ) : Plane :=
  (min z.1 (1/2-r) - a,min z.2 (1/2-r) - a)

theorem center_cover (hy : y ∈ closedBall z r) (h₁ : y.1 ≤ 1/2) (h₂ : y.2 ≤ 1/2) :
    y - (a,a) ∈ closedBall (center z r a) r := by
  have h (s t : ℝ) (ht : t ≤ 1/2) (hu : |t-s| ≤ r) :
      |t-a-(min s (1/2-r)-a)| ≤ r := by
    rw [abs_le] at hu ⊢
    rcases le_total s (1/2-r) with h|h
    · rw [min_eq_left h]
      constructor <;> linarith
    · rw [min_eq_right h]
      constructor <;> linarith
  simp only [mem_closedBall,Prod.dist_eq,Real.dist_eq,max_le_iff] at hy ⊢
  exact ⟨h _ _ h₁ hy.1,h _ _ h₂ hy.2⟩

theorem center_subset (h₁ : z.1 ≤ 1/2) (h₂ : z.2 ≤ 1/2)
    (ha : 0 < a) (har : a ≤ r) :
    closedBall (center z r a) r ⊆ closedBall z (3*r) := by
  have h (s : ℝ) (hs : s ≤ 1/2) : |min s (1/2-r) - a - s| ≤ 2*r := by
    rcases le_total s (1/2-r) with h|h
    · rw [min_eq_left h,abs_le]
      constructor <;> linarith
    · rw [min_eq_right h,abs_le]
      constructor <;> linarith
  have hc : dist (center z r a) z ≤ 2*r := by
    rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,max_le_iff]
    exact ⟨h _ h₁,h _ h₂⟩
  intro y hy
  rw [mem_closedBall] at hy ⊢
  exact (dist_triangle _ _ _).trans (by linarith)

theorem center_quarter (ha : 0 < a)
    (h : closedBall (center z r a) r ⊆ liquid) :
    closedBall (center z r a) r ⊆ {y | quarterLiquid y} := by
  intro y hy
  have hm := h hy
  have hu (s t : ℝ) (ht : |t-(min s (1/2-r)-a)| ≤ r) : t < 1/2 := by
    linarith [(abs_le.mp ht).2,min_le_right s (1/2-r)]
  simp only [mem_closedBall,Prod.dist_eq,Real.dist_eq,max_le_iff,center] at hy
  have h₁ := hu _ _ hy.1
  have h₂ := hu _ _ hy.2
  refine ⟨hm.1.1.1,h₁,hm.1.2.1,h₂,?_⟩
  have hq : fold y = y := by
    rw [fold,min_eq_left (by linarith),min_eq_left (by linarith)]
  have he := hm.2
  rw [hq] at he
  exact he

theorem translate (ha : 0 < a) (hy : y ∈ liquid) (hh : y-(a,a) ∈ liquid) :
    |candidate y - candidate (y-(a,a))| ≤ 2*a := by
  have h := model_domain.1.lipschitz.dist_le_mul y (y-(a,a))
  rw [(model_near hy).eq_of_nhds,(model_near hh).eq_of_nhds, Real.dist_eq,
    dist_eq_norm,sub_sub_cancel] at h
  simpa [Prod.norm_def,Real.norm_eq_abs,abs_of_pos ha] using h
end

end AlternatingHeight.Heat.LiquidRegular

end

noncomputable section
/-! The physical Hessian pulls back to the radial conductivity.
The calculation uses the trace equation and the symmetry of the
physical gradient, without dividing by the chart determinant. -/

open ASM.Paper ASM.Paper.Surface ASM.Paper.Stationary ASM.Paper.Bethe
open ASM.Paper.Calibration ASM.Paper.Resolvent
open Filter Set
open scoped Topology

namespace AlternatingHeight.Heat.Radial

abbrev Map := Plane →L[ℝ] Plane
abbrev Form := Plane →L[ℝ] Plane →L[ℝ] ℝ

def J (v : Plane) : Plane := (v.2,-v.1)
def pair (u v : Plane) := u.1*v.1+u.2*v.2
def rho (q : Plane) := weight q.2
def stiffness (x : Plane) : Form := fderiv ℝ (fderiv ℝ tension) (grad candidate x)

def Isothermal (B : Form) (T : Map) (w : ℝ) :=
  ∀ u v : Plane, B v (J (T u)) = w * pair v (T (J u))

theorem conductivity : Effective.Rigid.Jet.Conductivity rho := by
  refine ⟨fun z hz => (weight_analytic (le_of_lt hz)).comp analyticAt_snd,
    fun z hz => ?_,fun z _ t => by simp [rho],Real.pi,?_⟩
  · have h := charge_pos (le_of_lt hz)
    unfold rho weight
    positivity
  filter_upwards [eventually_ge_atTop (0:ℝ)] with y hy
  exact (weight_bounds hy).2

variable {B : Form} {S T : Map} {w : ℝ} {x q : Plane}
local notation "e₁" => ((1,0) : Plane)
local notation "e₂" => ((0,1) : Plane)

private theorem symm (hs : (S e₁).2 = (S e₂).1) (u v : Plane) :
    pair (S u) v = pair (S v) u := by
  have he (x : Plane) : S x = x.1 • S e₁ + x.2 • S e₂ := by
    rw [← map_smul,← map_smul,← map_add]
    congr 1
    ext <;> simp
  rw [pair,pair,he u,he v]
  simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,hs]
  ring

private theorem trace (ht : B (S e₁) e₁+B (S e₂) e₂=0) (u v : Plane) :
    B (S u) (J v) = B (S v) (J u) := by
  have he (x y : Plane) : B (S x) (J y) =
      x.1 * (y.2 * B (S e₁) e₁ - y.1 * B (S e₁) e₂) +
      x.2 * (y.2 * B (S e₂) e₁ - y.1 * B (S e₂) e₂) := by
    have hx : S x = x.1 • S e₁ + x.2 • S e₂ := by
      rw [← map_smul,← map_smul,← map_add]
      congr 1
      ext <;> simp
    rw [hx,map_add,map_smul,map_smul,add_apply,smul_apply,smul_apply,smul_eq_mul,smul_eq_mul,
      expand,expand (B (S e₂))]
    simp only [J]
    ring
  rw [he u,he v]
  linear_combination (u.1*v.2-u.2*v.1)*ht

theorem isothermal_of_slopes (hs : (S e₁).2 = (S e₂).1)
    (ht : B (S e₁) e₁+B (S e₂) e₂=0) (ho : Function.Surjective S)
    (h : ∀ u v : Plane, B (S (T u)) (J v) = w * pair (S (T (J u))) v) :
    Isothermal B T w := by
  intro u v
  obtain ⟨y,rfl⟩ := ho v
  rw [trace ht,h,symm hs]

theorem slope_metric (hp : parameterStrip q) (u v : Plane) :
    fderiv ℝ (fderiv ℝ tension) (slopes q) (fderiv ℝ slopes q u.swap) (J v) =
      weight q.1 * pair (fderiv ℝ slopes q (J u).swap) v := by
  have he : fderiv ℝ tension = -fderiv ℝ entropy := by
    funext p
    simp only [tension,fderiv_neg,Pi.neg_apply]
  rw [he,fderiv_neg,neg_apply,neg_apply,hessian_chain hp]
  obtain ⟨hx,hy⟩ := slope_analytic (abs_lt.mpr hp.2)
  rw [conjugateForm_apply hy.differentiableAt,conjugateForm_apply hx.differentiableAt]
  rw [show fderiv ℝ slopes q = _ from
    (hx.differentiableAt.hasFDerivAt.prodMk hy.differentiableAt.hasFDerivAt).fderiv]
  have hh : (u.swap.2,-u.swap.1) = -(J u).swap := by ext <;> simp [J]
  rw [hh,map_neg,map_neg]
  simp only [pair,ContinuousLinearMap.prod_apply,J]
  ring

theorem quarter_metric {Φ : Plane → Plane} (hx : quarterLiquid (Φ q))
    (hΦ : DifferentiableAt ℝ Φ q)
    (h : liquidParameter ∘ Φ =ᶠ[𝓝 q] Prod.swap) :
    Isothermal (stiffness (Φ q)) (fderiv ℝ Φ q) (rho q) := by
  have he : liquidParameter (Φ q) = q.swap := h.self_of_nhds
  have hp : parameterStrip q.swap := he ▸ (liquid_spec hx).1
  have ho : grad candidate ∘ Φ =ᶠ[𝓝 q] slopes ∘ Prod.swap := by
    filter_upwards [h,hΦ.continuousAt.eventually (isOpen_liquid.mem_nhds hx)] with y hy hy'
    exact (LiquidRegular.grad_eq hy').trans (congrArg slopes hy)
  have hd : HasFDerivAt Prod.swap ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod
      (ContinuousLinearMap.fst ℝ ℝ ℝ)) q :=
    hasFDerivAt_snd.prodMk hasFDerivAt_fst
  have he' := ho.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp q (LiquidRegular.grad_analytic hx).differentiableAt hΦ,
    fderiv_comp q (slopes_analytic (abs_lt.mpr hp.2)).differentiableAt
      hd.differentiableAt,hd.fderiv] at he'
  have hi (u : Plane) : fderiv ℝ (grad candidate) (Φ q) (fderiv ℝ Φ q u) =
      fderiv ℝ slopes q.swap u.swap := by
    exact DFunLike.congr_fun he' u
  refine isothermal_of_slopes (LiquidRegular.symmetric hx) (LiquidRegular.trace_zero hx) ?_ ?_
  · intro v
    obtain ⟨u,hu⟩ := (invertible_slopes hp (det_pos hp).ne').bijective.2 v
    exact ⟨_,(hi u.swap).trans hu⟩
  intro u v
  rw [stiffness,LiquidRegular.grad_eq hx,he,hi,hi]
  exact slope_metric hp u v

end AlternatingHeight.Heat.Radial

end

noncomputable section
/-! The Piola transformation for locally integrable divergence-free
fields under a C¹ chart. Change of variables is local, so the
periodic chart need not be globally injective. -/

open Filter Set MeasureTheory Module
open scoped Topology ContDiff

namespace AlternatingHeight.Heat.Radial
open Effective Effective.Rigid

abbrev axes := Basis.finTwoProd ℝ
local notation "e₁" => ((1,0) : Plane)
local notation "e₂" => ((0,1) : Plane)

variable {Ω : Set Plane} {X : Vector} {u v : Scalar} {q : Plane} {Φ : Plane → Plane}
    {f : OpenPartialHomeomorph Plane Plane}

def pull (Φ : Plane → Plane) (X : Vector) : Vector :=
  fun q => ![(fderiv ℝ Φ q e₂).2 * X (Φ q) 0 - (fderiv ℝ Φ q e₂).1 * X (Φ q) 1,
    (fderiv ℝ Φ q e₁).1 * X (Φ q) 1 - (fderiv ℝ Φ q e₁).2 * X (Φ q) 0]

theorem pull_action (X : Vector) (hΦ : DifferentiableAt ℝ Φ q)
    (hu : DifferentiableAt ℝ u (Φ q)) (he : u ∘ Φ =ᶠ[𝓝 q] v) :
    action axes (pull Φ X) v q = (fderiv ℝ Φ q).det * action axes X u (Φ q) := by
  simp only [action,d,Effective.grad,axes,Basis.finTwoProd_zero,Basis.finTwoProd_one,
    ← he.fderiv_eq,fderiv_comp q hu hΦ,ContinuousLinearMap.comp_apply,pull,
    Matrix.cons_val_zero,Matrix.cons_val_one,LiquidRegular.det_formula]
  rw [ASM.Paper.Calibration.expand (fderiv ℝ u (Φ q)) (fderiv ℝ Φ q e₁),
    ASM.Paper.Calibration.expand (fderiv ℝ u (Φ q)) (fderiv ℝ Φ q e₂)]
  ring

end AlternatingHeight.Heat.Radial

end

noncomputable section
/-! A harmonic map in the slope metric intertwines the second-order
compatibility operator and the scalar divergence operator. -/

open Filter Set Module
open scoped Topology ContDiff

namespace AlternatingHeight.Heat.Radial.Pull
open Effective Effective.Rigid Effective.Rigid.Jet

local notation "X" => ((1,0) : Plane)
local notation "Y" => ((0,1) : Plane)

def cof (B Q : Form) := B X X * Q Y Y + B Y Y * Q X X - 2 * B X Y * Q X Y

private theorem expand (B : Form) (x y : Plane) :
    B x y = x.1 * (B X X * y.1 + B X Y * y.2) + x.2 * (B Y X * y.1 + B Y Y * y.2) := by
  have he : x = x.1 • X + x.2 • Y := by ext <;> simp
  calc
    _ = B (x.1 • X + x.2 • Y) y := congrArg (fun t => B t y) he
    _ = _ := by
      rw [map_add,map_smul,map_smul,add_apply,smul_apply,smul_apply,smul_eq_mul,smul_eq_mul,
        ASM.Paper.Calibration.expand,ASM.Paper.Calibration.expand (B Y)]

private theorem algebra {T : Map} {B Q : Form} {w : ℝ} (hd : T.det < 0)
    (hm : ∀ u v, B (T u) (J v) = w * pair (T (J u)) v)
    (hs : Q X Y = Q Y X) :
    w * (Q (T X) (T X) + Q (T Y) (T Y)) = |T.det| * cof B Q := by
  have h₁ := hm X X
  have h₂ := hm Y X
  have h₃ := hm X Y
  have h₄ := hm Y Y
  rw [show J X = -Y by ext <;> simp [J],map_neg,map_neg,expand] at h₁
  rw [show J X = -Y by ext <;> simp [J],show J Y = X by simp [J],map_neg,expand] at h₂
  rw [show J X = -Y by ext <;> simp [J],show J Y = X by simp [J],map_neg,expand] at h₃
  rw [show J Y = X by simp [J],expand] at h₄
  simp [pair] at h₁ h₂ h₃ h₄
  have ha : w * ((T X).1^2 + (T Y).1^2) = -T.det * B Y Y := by
    rw [LiquidRegular.det_formula]
    linear_combination (T Y).1*h₁ - (T X).1*h₂
  have hb : w * ((T X).2^2 + (T Y).2^2) = -T.det * B X X := by
    rw [LiquidRegular.det_formula]
    linear_combination (T Y).2*h₃ - (T X).2*h₄
  have hc : w * ((T X).1*(T X).2 + (T Y).1*(T Y).2) = T.det * B X Y := by
    rw [LiquidRegular.det_formula]
    linear_combination (T Y).2*h₁ - (T X).2*h₂
  rw [abs_of_neg hd,expand Q (T X),expand Q (T Y),← hs,cof]
  linear_combination Q X X*ha + Q Y Y*hb + 2*Q X Y*hc

variable {ρ ψ v : Scalar} {σ : Plane → Plane} {p : Plane}

def op (ρ φ : Scalar) (x : Plane) := dx (ρ * dx φ) x + dy (ρ * dy φ) x

private def term (ρ : Scalar) (σ : Plane → Plane) (p a : Plane) :=
  fderiv ℝ ρ p a • fderiv ℝ σ p a + ρ p • (fderiv ℝ (fderiv ℝ σ) p a a)

private theorem along (hr : DifferentiableAt ℝ ρ p) (hs : ContDiffAt ℝ 2 σ p)
    (hψ : ContDiff ℝ 2 ψ) (he : ψ ∘ σ =ᶠ[𝓝 p] v) (a : Plane) :
    fderiv ℝ (ρ * (fun t => fderiv ℝ v t a)) p a =
      fderiv ℝ ψ (σ p) (term ρ σ p a) +
        ρ p * fderiv ℝ (fderiv ℝ ψ) (σ p) (fderiv ℝ σ p a) (fderiv ℝ σ p a) := by
  have hσ := hs.differentiableAt (by decide)
  have hψ' := (hψ.fderiv_right (m := 1) (by decide)).differentiable one_ne_zero (σ p)
  have hσ' := (hs.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero
  have hd := hψ'.comp p hσ
  have ht := hσ'.clm_apply (differentiableAt_const a)
  have h : ρ * (fun t => fderiv ℝ v t a) =ᶠ[𝓝 p]
      ρ * (fun t => ((fderiv ℝ ψ) ∘ σ) t (fderiv ℝ σ t a)) := by
    filter_upwards [he.eventuallyEq_nhds,hs.eventually (by decide)] with t hv hs'
    simp only [Pi.mul_apply,← hv.fderiv_eq,fderiv_comp t
      (hψ.differentiable (by decide) _) (hs'.differentiableAt (by decide)),
      ContinuousLinearMap.comp_apply,Function.comp_apply]
  rw [h.fderiv_eq,fderiv_mul hr (hd.clm_apply ht),fderiv_clm_apply hd ht,
    fderiv_comp p hψ' hσ,fderiv_clm_apply hσ' (differentiableAt_const a)]
  simp [term]
  ring

private theorem total (hr : DifferentiableAt ℝ ρ p) (hs : ContDiffAt ℝ 2 σ p)
    (hψ : ContDiff ℝ 2 ψ) (he : ψ ∘ σ =ᶠ[𝓝 p] v) :
    op ρ v p =
      fderiv ℝ ψ (σ p) (term ρ σ p X + term ρ σ p Y) +
      ρ p * (fderiv ℝ (fderiv ℝ ψ) (σ p) (fderiv ℝ σ p X) (fderiv ℝ σ p X) +
        fderiv ℝ (fderiv ℝ ψ) (σ p) (fderiv ℝ σ p Y) (fderiv ℝ σ p Y)) := by
  unfold op dx dy
  rw [along hr hs hψ he X,along hr hs hψ he Y,map_add]
  ring

theorem chain {B : Form} (hr : DifferentiableAt ℝ ρ p) (hs : ContDiffAt ℝ 2 σ p)
    (hd : (fderiv ℝ σ p).det < 0)
    (hm : ∀ u w, B (fderiv ℝ σ p u) (J w) = ρ p * pair (fderiv ℝ σ p (J u)) w)
    (hh : ∀ i : Fin 2, op ρ (fun t => pair (σ t) (axes i)) p = 0)
    (hψ : ContDiff ℝ 2 ψ) (he : ψ ∘ σ =ᶠ[𝓝 p] v) :
    op ρ v p = |(fderiv ℝ σ p).det| * cof B (fderiv ℝ (fderiv ℝ ψ) (σ p)) := by
  have hf (L : Plane →L[ℝ] ℝ) :
      op ρ (L ∘ σ) p = L (term ρ σ p X + term ρ σ p Y) := by
    rw [total hr hs L.contDiff EventuallyEq.rfl]
    have heL : fderiv ℝ L = fun _ => L := funext fun _ => L.hasFDerivAt.fderiv
    simp [heL]
  have hz : term ρ σ p X + term ρ σ p Y = 0 := by
    apply Prod.ext
    · change (ContinuousLinearMap.fst ℝ ℝ ℝ) (term ρ σ p X + term ρ σ p Y) = 0
      rw [← hf]
      simpa [pair,axes,Function.comp_def] using hh 0
    · change (ContinuousLinearMap.snd ℝ ℝ ℝ) (term ρ σ p X + term ρ σ p Y) = 0
      rw [← hf]
      simpa [pair,axes,Function.comp_def] using hh 1
  rw [total hr hs hψ he,hz,map_zero,zero_add]
  exact algebra hd hm (hψ.contDiffAt.isSymmSndFDerivAt (by simp) |>.eq X Y)

end AlternatingHeight.Heat.Radial.Pull
