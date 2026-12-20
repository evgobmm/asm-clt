module

public import ASMCLT.Heat.JetPhysical

@[expose] public section

noncomputable section
open ASM.Paper ASM.Paper.Bethe ASM.Paper.Surface ASM.Paper.Resolvent ASM.Paper.Stationary
open Filter Set
open scoped Topology
namespace AlternatingHeight.Heat.Radial
open Effective.Rigid.Jet

section
/-! In one quarter the two functions F+σ₁ and F+σ₂ are monotone
in opposite directions. Their values at the common seam squeeze
the centered intercept uniformly as the width diverges. -/

local notation "a₀" => ASM.Paper.alpha

variable {q : Plane} {b : ℝ}

theorem seam_band (hb : 0 < b) : (a₀,b) ∈ band :=
  ⟨⟨pa,show a₀ < 2*a₀ by linarith [pa]⟩,hb⟩

theorem intercept_seam (hb : 0 < b) : intercept (a₀,b) = -filling b 0/2 := by
  rw [intercept_first (Ioo_subset_Ico_self (seam_band hb).1)]
  simp only [filling,zero_sub,zero_add,Prod.swap,
    even_moment (v := a₀) (by rw [abs_of_pos pa]; unfold ASM.Paper.alpha; linarith [Real.pi_pos])]
  ring

theorem side_signs (hq : q ∈ strip) :
    dx intercept q + dx (fun p => (sigma p).1) q ≤ 0 ∧ 0 ≤ dx intercept q + dx (fun p => (sigma p).2) q := by
  have hc := strip_cylinder hq
  have hd := (sigma_C2 hc).differentiableAt (by decide)
  obtain ⟨hx,hy⟩ := slope_analytic (p := q.swap) (abs_lt.mpr hq.2)
  have hu : dx (fun p => (sigma p).1) q = dTheta slopeX q.swap := by
    rw [dx,hd.hasFDerivAt.fst.fderiv,dTheta_eq_fderiv hx.differentiableAt]
    change (fderiv ℝ sigma q (1,0)).1 = _
    rw [sigma_d_strip hq,show fderiv ℝ slopes q.swap = _ from
      (hx.differentiableAt.hasFDerivAt.prodMk hy.differentiableAt.hasFDerivAt).fderiv]
    rfl
  have hv : dx (fun p => (sigma p).2) q = dTheta slopeY q.swap := by
    rw [dx,hd.hasFDerivAt.snd.fderiv,dTheta_eq_fderiv hy.differentiableAt]
    change (fderiv ℝ sigma q (1,0)).2 = _
    rw [sigma_d_strip hq,show fderiv ℝ slopes q.swap = _ from
      (hx.differentiableAt.hasFDerivAt.prodMk hy.differentiableAt.hasFDerivAt).fderiv]
    rfl
  obtain ⟨_,h₁,_,h₂⟩ := slope_rows (p := q.swap) hq
  have h₃ := (imag_compare hq.1.le (angles (p := q.swap) hq).1).1
  have h₄ := (imag_compare hq.1.le (angles (p := q.swap) hq).2).1
  have hp := charge_pos hq.1.le
  have hm : dx (fun p => (sigma p).1) q ≤ 0 := by rw [hu,h₁]; exact neg_nonpos.mpr (by positivity)
  have hn : 0 ≤ dx (fun p => (sigma p).2) q := by rw [hv,h₂]; positivity
  have hw := nw_quarter (nw_maps hq)
  rw [intercept_chain hc,physical_strip hq]
  constructor
  · nlinarith only [mul_nonpos_of_nonneg_of_nonpos
      (show 0 ≤ 1-(nw q).1 by linarith [hw.1.2]) hm,mul_nonneg hw.2.1.le hn]
  nlinarith only [mul_nonpos_of_nonneg_of_nonpos hw.1.1.le hm,
    mul_nonneg (show 0 ≤ 1-(nw q).2 by linarith [hw.2.2]) hn]

private theorem sides (hq : q ∈ strip) :
    (intercept (a₀,q.2) + (sigma (a₀,q.2)).1 ≤ intercept q + (sigma q).1) ∧
    (intercept q + (sigma q).2 ≤ intercept (a₀,q.2) + (sigma (a₀,q.2)).2) := by
  have hb (t : ℝ) : (t,q.2) ∈ cylinder := hq.1
  have hf (t) := deriv_x (intercept_analytic _ (hb t)).differentiableAt
  have hu (t) := (hf t).add (deriv_x (slope_first.analytic _ (hb t)).differentiableAt)
  have hv (t) := (hf t).add (deriv_x (slope_second.analytic _ (hb t)).differentiableAt)
  let S := Icc q.1 a₀
  have hs (t) (ht : t ∈ interior S) : (t,q.2) ∈ strip := by
    rw [show S = Icc q.1 a₀ from rfl,interior_Icc] at ht
    exact ⟨hq.1,lt_trans hq.2.1 ht.1,ht.2⟩
  have h₁ := antitoneOn_of_deriv_nonpos (convex_Icc q.1 a₀)
    (fun t _ => (hu t).continuousAt.continuousWithinAt)
    (fun t _ => (hu t).differentiableAt.differentiableWithinAt)
    (fun t ht => by rw [(hu t).deriv]; exact (side_signs (hs t ht)).1)
  have h₂ := monotoneOn_of_deriv_nonneg (convex_Icc q.1 a₀)
    (fun t _ => (hv t).continuousAt.continuousWithinAt)
    (fun t _ => (hv t).differentiableAt.differentiableWithinAt)
    (fun t ht => by rw [(hv t).deriv]; exact (side_signs (hs t ht)).2)
  have hh : q.1 ≤ a₀ := hq.2.2.le
  exact ⟨h₁ ⟨le_rfl,hh⟩ ⟨hh,le_rfl⟩ hh,h₂ ⟨le_rfl,hh⟩ ⟨hh,le_rfl⟩ hh⟩

theorem intercept_bound (hq : q ∈ cylinder) :
    |intercept q + offset q| ≤ 2 * (1/2 - filling q.2 0) := by
  refine sweep (P := fun p => |intercept p + offset p| ≤ 2 * (1/2 - filling p.2 0))
    ?_ ?_ ?_ hq
  · intro p hp
    have hs := sigma_bound (strip_cylinder hp)
    rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,max_le_iff,abs_le,abs_le] at hs
    have he := sides hp
    rw [intercept_seam (show 0 < p.2 from hp.1),sigma_seam (seam_band (show 0 < p.2 from hp.1)) rfl] at he
    simp only at he hs
    rw [offset,abs_le]
    constructor <;> linarith
  · rintro ⟨t,b⟩ hp hs
    change t = a₀ at hs
    subst t
    have hb : 0 < b := hp.2
    rw [intercept_seam hb,offset,sigma_seam (seam_band hb) rfl]
    have h := (filling_interior hb (v := 0) (by rw [abs_zero]; exact pa.le)).2
    rw [abs_le]
    simp only
    constructor <;> linarith
  intro p _
  have he : intercept (advance p) + offset (advance p) = -(intercept p + offset p) := by
    rw [intercept_next,offset,offset,sigma_next]
    simp only [spin,Equiv.coe_fn_mk]
    ring
  rw [he,abs_neg,advance,Prod.snd_add,add_zero]

theorem intercept_center : Center intercept := by
  refine ⟨-1/4,fun ε he => ?_⟩
  have h0 : |(0:ℝ)| ≤ a₀ := by rw [abs_zero]; exact pa.le
  filter_upwards [eventually_gt_atTop (0:ℝ),
    (filling_limit h0).eventually (lt_mem_nhds (show 1/2-ε/4 < (1/2:ℝ) by linarith))]
    with b hb hh t
  have hq : (t,b) ∈ cylinder := hb
  have hs := sigma_bound hq
  rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,max_le_iff,abs_le,abs_le] at hs
  have hu := abs_le.mp (intercept_bound hq)
  simp only [offset] at hu hs
  rw [abs_le]
  constructor <;> linarith
end

section
/-! Angular reversal interchanges the two physical coordinates.
Consequently each angular seam lies on the expected midline. -/

local notation "a₀" => ASM.Paper.alpha

variable {q : Plane} {b : ℝ}

def reverse (q : Plane) := (-q.1,q.2)

theorem physical_reverse_strip (hq : q ∈ strip) : physical (reverse q) = (physical q).swap := by
  have hr : reverse q ∈ strip := ⟨hq.1,neg_lt_neg hq.2.2,neg_lt.mp hq.2.1⟩
  rw [physical_strip hr,physical_strip hq]
  let z := nw q
  have hθ : |q.1| < a₀ := abs_lt.mpr hq.2
  apply Eq.symm
  apply (loc_iff hr).mp
  have he : gradient z (q.2,q.1) = 0 := (loc_iff hq).mpr rfl
  have hb : dB (smoothPhase z.swap) (q.2,-q.1) = dB (smoothPhase z) (q.2,q.1) := by
    unfold dB
    simp_rw [reflect_phase z _ hθ]
  have hh : (fun t => smoothPhase z.swap (q.2,-t)) =ᶠ[𝓝 q.1] fun t => smoothPhase z (q.2,t) :=
    (continuous_abs.continuousAt.eventually (gt_mem_nhds hθ)).mono fun _ ht => reflect_phase z _ ht
  have hd := hh.deriv_eq
  rw [deriv_comp_neg (fun t => smoothPhase z.swap (q.2,t))] at hd
  apply Complex.ext
  · exact hb.trans (congrArg Complex.re he)
  have h : -dTheta (smoothPhase z) (q.2,q.1) = 0 := congrArg Complex.im he
  exact hd.trans (neg_eq_zero.mp h)

theorem physical_reverse (hq : q ∈ cylinder) : physical (reverse q) = (physical q).swap := by
  have ho : (0,1) ∈ strip := ⟨one_pos,neg_lt_zero.mpr pa,pa⟩
  have hr : AnalyticOnNhd ℝ (physical ∘ reverse) cylinder :=
    fun p hp => (physical_analytic (reverse p) hp).comp (f := reverse)
      (analyticAt_fst.neg.prod analyticAt_snd)
  have hs : AnalyticOnNhd ℝ (Prod.swap ∘ physical) cylinder := fun p hp =>
    (analyticAt_snd.prod analyticAt_fst).comp (physical_analytic p hp)
  exact hr.eqOn_of_preconnected_of_eventuallyEq hs cylinder_convex.isPreconnected
    (strip_cylinder ho) ((open_strip.eventually_mem ho).mono fun _ h => physical_reverse_strip h) hq

def mid (b : ℝ) := (physical (a₀,b)).2

theorem physical_seam (hb : 0 < b) : physical (a₀,b) = (1/2,mid b) := by
  have h : (a₀,b) ∈ cylinder := hb
  have he := physical_next (q := reverse (a₀,b)) hb
  rw [physical_reverse h,show advance (reverse (a₀,b)) = (a₀,b) by
    ext <;> simp [advance,reverse]; ring] at he
  have hh : (physical (a₀,b)).1 = 1-(physical (a₀,b)).1 := congrArg Prod.fst he
  exact Prod.ext (by linarith) rfl

theorem physical_opposite (hb : 0 < b) : physical (-a₀,b) = (mid b,1/2) := by
  change physical (reverse (a₀,b)) = _
  rw [physical_reverse (show (a₀,b) ∈ cylinder from hb),physical_seam hb]
  rfl

theorem mid_analytic (hb : 0 < b) : AnalyticAt ℝ mid b :=
  (analyticAt_snd.comp (physical_analytic (a₀,b) hb)).comp
    (f := fun u => (a₀,u)) (analyticAt_const.prod analyticAt_id)
end

end AlternatingHeight.Heat.Radial

end

noncomputable section
/-! Rotation through the seam need not be differentiated twice.
Testing the metric identity against the slope derivative removes
the tension Hessian from the equation, so both sides are analytic. -/

open ASM.Paper ASM.Paper.Calibration
open Filter Set
open scoped Topology

namespace AlternatingHeight.Heat.Radial
open Effective.Rigid.Jet

local notation "e₁" => ((1,0) : Plane)
local notation "e₂" => ((0,1) : Plane)

variable {q : Plane}

theorem physical_d_strip (hq : q ∈ strip) :
    fderiv ℝ physical q = fderiv ℝ nw q := by
  have h : physical =ᶠ[𝓝 q] nw := (open_strip.eventually_mem hq).mono fun _ hp => physical_strip hp
  exact h.fderiv_eq

private theorem pairing {U V : Plane → Plane}
    (hu : AnalyticOnNhd ℝ U cylinder) (hv : AnalyticOnNhd ℝ V cylinder) (x y : Plane) :
    AnalyticOnNhd ℝ (fun p => pair (fderiv ℝ U p x) (fderiv ℝ V p y)) cylinder := by
  intro p hp
  have ha := ((ContinuousLinearMap.apply ℝ Plane x).analyticAt _).comp (hu _ hp).fderiv
  have hb := ((ContinuousLinearMap.apply ℝ Plane y).analyticAt _).comp (hv _ hp).fderiv
  exact ((analyticAt_fst.comp ha).mul (analyticAt_fst.comp hb)).add
    ((analyticAt_snd.comp ha).mul (analyticAt_snd.comp hb))

theorem physical_metric (hq : q ∈ cylinder) :
    Isothermal (fderiv ℝ (fderiv ℝ tension) (sigma q)) (fderiv ℝ physical q) (rho q) := by
  intro u v
  obtain ⟨L,hL⟩ := sigma_invertible hq
  obtain ⟨w,rfl⟩ : ∃ w, fderiv ℝ sigma q w = v := by rw [hL.fderiv]; exact L.surjective v
  rw [sigma_metric hq]
  have h := pairing sigma_analytic physical_analytic (J w) u
  have h' := pairing sigma_analytic physical_analytic w (J u)
  have ho : (0,1) ∈ strip := ⟨one_pos,neg_lt_zero.mpr pa,pa⟩
  apply congrArg (rho q * ·)
  refine h.eqOn_of_preconnected_of_eventuallyEq h' cylinder_connected (strip_cylinder ho) ?_ hq
  filter_upwards [open_strip.mem_nhds ho] with p hp
  apply mul_left_cancel₀ (conductivity.pos _ (strip_cylinder hp)).ne'
  have he := nw_metric hp u (fderiv ℝ sigma p w)
  rw [stiffness,nw_grad hp,← sigma_strip hp,sigma_metric (strip_cylinder hp)] at he
  rwa [physical_d_strip hp]

theorem Isothermal.trace_energy {B : Form} {T : Map} {w : ℝ} (h : Isothermal B T w) :
    w * (((T e₁).1^2+(T e₂).1^2) + ((T e₁).2^2+(T e₂).2^2)) =
      T.det * (B e₁ e₁+B e₂ e₂) := by
  have h₁ := h e₁ e₁
  have h₂ := h e₂ e₁
  have h₃ := h e₁ e₂
  have h₄ := h e₂ e₂
  rw [show J e₁ = -e₂ by ext <;> simp [J],map_neg] at h₁ h₃
  rw [show J e₂ = e₁ by simp [J]] at h₂ h₄
  rw [expand (B e₁)] at h₁ h₂
  rw [expand (B e₂)] at h₃ h₄
  simp only [pair,J,Prod.fst_neg,Prod.snd_neg,one_mul,zero_mul,add_zero,zero_add] at h₁ h₂ h₃ h₄
  rw [LiquidRegular.det_formula]
  linear_combination (T e₂).1*h₁-(T e₁).1*h₂+(T e₂).2*h₃-(T e₁).2*h₄

theorem physical_det_pos (hq : q ∈ cylinder) (hn : fderiv ℝ physical q ≠ 0) :
    0 < (fderiv ℝ physical q).det := by
  let T := fderiv ℝ physical q
  have hT : T e₁ ≠ 0 ∨ T e₂ ≠ 0 := by
    by_contra! he
    apply hn
    apply ContinuousLinearMap.ext
    intro u
    have hu : u = u.1 • e₁ + u.2 • e₂ := by ext <;> simp
    change T u = 0
    rw [hu,map_add,map_smul,map_smul,he.1,he.2]
    simp
  have hx (p : Plane) (hp : p ≠ 0) : 0 < p.1^2+p.2^2 := by
    by_cases h : p.1 = 0
    · have : p.2 ≠ 0 := fun he => hp (Prod.ext h he)
      positivity
    positivity
  have ha : 0 < (T e₁).1^2+(T e₂).1^2+((T e₁).2^2+(T e₂).2^2) := by
    rcases hT with h|h
    · nlinarith only [hx _ h,sq_nonneg (T e₂).1,sq_nonneg (T e₂).2]
    nlinarith only [hx _ h,sq_nonneg (T e₁).1,sq_nonneg (T e₁).2]
  have hp := mul_pos (conductivity.pos _ hq) ha
  unfold T at hp
  rw [(physical_metric hq).trace_energy] at hp
  obtain ⟨a,b,ha',_,h⟩ := Tension.full_bounds (Tension.depth_iff.mpr (sigma_maps hq))
  apply pos_of_mul_pos_left hp
  exact add_nonneg ((show 0 ≤ 2*a * ‖e₁‖^2 by positivity).trans ((h _ le_rfl).2.2 e₁).1)
    ((show 0 ≤ 2*a * ‖e₂‖^2 by positivity).trans ((h _ le_rfl).2.2 e₂).1)

theorem physical_d_next (hq : q ∈ cylinder) (v : Plane) :
    fderiv ℝ physical (advance q) v = -J (fderiv ℝ physical q v) := by
  have hd := (physical_analytic _ hq).differentiableAt.hasFDerivAt
  have he := ((hd.snd.const_sub 1).prodMk hd.fst).congr_of_eventuallyEq
    (f₁ := fun p => physical (advance p))
    ((cylinder_open.eventually_mem hq).mono fun _ hp => physical_next hp)
  rw [advance,← fderiv_comp_add_right]
  exact (DFunLike.congr_fun he.fderiv v).trans
    (Prod.ext rfl (neg_neg (fderiv ℝ physical q v).1).symm)

end AlternatingHeight.Heat.Radial

end

noncomputable section
/-! The area of the physical quarter controls angular Dirichlet energy on
the high end of the parameter strip. -/

open ASM.Paper ASM.Paper.Surface ASM.Paper.Stationary
open Set Filter MeasureTheory
open scoped Topology

namespace AlternatingHeight.Heat.Radial.Mid
open Effective.Rigid.Jet

local notation "e₁" => ((1,0) : Plane)
local notation "e₂" => ((0,1) : Plane)
local notation "a₀" => ASM.Paper.alpha

def angular (q : Plane) := (fderiv ℝ physical q e₁).1

theorem angular_cont {q : Plane} (hq : q ∈ Effective.Rigid.Jet.cylinder) : ContinuousAt angular q :=
  ((physical_analytic q hq).fderiv.continuousAt.clm_apply continuousAt_const).fst

theorem area : IntegrableOn (fun q => |(fderiv ℝ nw q).det|) strip := by
  have hu : nw '' strip ⊆ square := by
    rintro _ ⟨q,hq,rfl⟩
    have h := nw_quarter (nw_maps hq)
    exact ⟨⟨h.1.1.le,by linarith [h.1.2]⟩,h.2.1.le,by linarith [h.2.2]⟩
  have hi : IntegrableOn (fun _ => (1:ℝ)) (nw '' strip) :=
    (integrableOn_const compact_square.measure_lt_top.ne).mono_set hu
  have hD (q : Plane) (hq : q ∈ strip) :
      HasFDerivWithinAt nw (fderiv ℝ nw q) strip q :=
    (nw_analytic hq).differentiableAt.hasFDerivAt.hasFDerivWithinAt
  have hi' := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume
    open_strip.measurableSet hD (show InjOn nw strip from quarterChart.injOn)
    (fun _ => (1:ℝ))).mp hi
  simpa using hi'

theorem control {q : Plane} {c C : ℝ} (hc : 0 < c) (hq : q ∈ strip)
    (hb : Tension.Bounds (sigma q) c C) :
    2*c * angular q ^ 2 ≤ Real.pi * |(fderiv ℝ nw q).det| := by
  let T := fderiv ℝ physical q
  have hl : |angular q| ≤ ‖J (T e₁)‖ := by
    simp [J,T,angular]
  have hs : angular q ^ 2 ≤ ‖J (T e₁)‖^2 := by
    rw [← sq_abs]
    gcongr
  have he : pair (J (T e₁)) (T (J e₁)) = (fderiv ℝ nw q).det := by
    rw [← physical_d_strip hq,LiquidRegular.det_formula,
      show J e₁ = -e₂ by ext <;> simp [J],map_neg]
    simp only [pair,J,T,Prod.fst_neg,Prod.snd_neg]
    ring
  refine (mul_le_mul_of_nonneg_left hs (by positivity)).trans
    (((hb.2.2 (J (T e₁))).1).trans ?_)
  rw [physical_metric (strip_cylinder hq)]
  change rho q * pair (J (T e₁)) (T (J e₁)) ≤ _
  rw [he]
  exact mul_le_mul (weight_bounds hq.1.le).2 (le_abs_self _) (nw_det hq) Real.pi_pos.le

theorem finite : ∃ b : ℝ, 0 < b ∧
    IntegrableOn (fun q => angular q ^ 2) (Ioo (-a₀) a₀ ×ˢ Ioi b) := by
  obtain ⟨r,c,C,hr,hc,_,h⟩ := Tension.full_local_bounds
    (show ((1/2,1/2) : Plane) ∈ openSquare by norm_num [openSquare])
  obtain ⟨b,hb⟩ := eventually_atTop.1 ((eventually_gt_atTop (0:ℝ)).and (sigma_center r hr))
  let S := Ioo (-a₀) a₀ ×ˢ Ioi b
  have hs : S ⊆ strip := fun _ hq => ⟨(hb _ hq.2.le).1,hq.1⟩
  have hh : ContinuousOn (fun q => angular q ^ 2) S :=
    fun q hq => ((angular_cont (strip_cylinder (hs hq))).pow 2).continuousWithinAt
  refine ⟨b,(hb _ le_rfl).1,(((area.mono_set hs).const_mul Real.pi).div_const (2*c)).mono'
    (hh.aestronglyMeasurable (measurableSet_Ioo.prod measurableSet_Ioi)) ?_⟩
  filter_upwards [ae_restrict_mem (show MeasurableSet S from
    measurableSet_Ioo.prod measurableSet_Ioi)] with q hq
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  exact (le_div_iff₀' (by positivity)).mpr (control hc (hs hq) (h _ ((hb _ hq.2.le).2 _)))

end AlternatingHeight.Heat.Radial.Mid

end

noncomputable section
/-! Small angular energy along a sequence of high horizontal sections
forces the image of the seam to accumulate at the center. -/

open ASM.Paper Filter Set MeasureTheory
open scoped Topology

namespace AlternatingHeight.Heat.Radial
open Effective.Rigid.Jet Mid

local notation "e₁" => ((1,0) : Plane)
local notation "a₀" => ASM.Paper.alpha
local notation "I" => Ioo (-a₀) a₀

private theorem mid_bound {b : ℝ} (hb : 0 < b) :
    (mid b - 1/2)^2 ≤ 2*a₀ * (∫ x in I, angular (x,b)^2) := by
  let d := 1/2 - mid b
  let L := 2*a₀
  let F := fun x => angular (x,b)
  have hL : 0 < L := mul_pos two_pos pa
  have ho : -a₀ ≤ a₀ := by linarith [pa]
  have hc : Continuous F := continuous_iff_continuousAt.mpr fun x =>
    (angular_cont (q := (x,b)) hb).comp_of_eq
      (continuousAt_id.prodMk continuousAt_const) rfl
  have hi : IntegrableOn F I := hc.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hi' : IntegrableOn (fun x => F x^2) I :=
    (hc.pow 2).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have ht : (∫ x in I, F x) = d := by
    rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le ho]
    have hh (x : ℝ) : HasDerivAt (fun t => (physical (t,b)).1) (F x) x :=
      HasFDerivAt.comp_hasDerivAt (l := fun p : Plane => (physical p).1)
        (l' := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (fderiv ℝ physical (x,b)))
        x (physical_analytic (x,b) hb).differentiableAt.hasFDerivAt.fst
        ((hasDerivAt_id' x).prodMk (hasDerivAt_const x b))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hh x)
      (hc.intervalIntegrable _ _),physical_seam hb,physical_opposite hb]

  have hC : IntegrableOn (fun _ => d^2) I := integrableOn_const measure_Ioo_lt_top.ne
  have h := integral_mono (hi.const_mul (2*L*d))
    ((hi'.const_mul (L^2)).add hC) (fun x => by
      change 2*L*d*F x ≤ L^2 * F x ^ 2 + d^2
      nlinarith only [sq_nonneg (L * F x - d)])
  have hV : volume.real I = L := by
    rw [Real.volume_real_Ioo,max_eq_left (by linarith [pa])]
    unfold L
    ring
  change (∫ x in I, 2*L*d*F x) ≤ ∫ x in I, L^2 * F x ^ 2 + d^2 at h
  rw [integral_add (hi'.const_mul _) hC,integral_const_mul,integral_const_mul,
    ht,setIntegral_const,hV,smul_eq_mul] at h
  rw [sub_sq_comm]
  change d^2 ≤ L * (∫ x in I, F x ^ 2)
  apply le_of_mul_le_mul_left _ hL
  linarith only [h]

theorem mid_large {ε : ℝ} (he : 0 < ε) : ∃ᶠ b in atTop, |mid b - 1/2| < ε := by
  obtain ⟨a,ha,hi⟩ := Mid.finite
  rw [IntegrableOn,Measure.volume_eq_prod,← Measure.prod_restrict] at hi
  have hi' : IntegrableOn (fun b => 2*a₀ * (∫ x in I, angular (x,b)^2)) (Ioi a) :=
    hi.integral_prod_right.const_mul _
  by_contra h
  obtain ⟨B,hB⟩ := eventually_atTop.1 (not_frequently.mp h)
  have hne : IntegrableOn (fun _ => ε^2) (Ioi (max B a)) := by
    refine (hi'.mono_set (Ioi_subset_Ioi (le_max_right B a))).mono'
      aestronglyMeasurable_const ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with b hb
    obtain ⟨h₁,h₂⟩ := max_lt_iff.mp (show max B a < b from hb)
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    refine le_trans ?_ (mid_bound (ha.trans h₂))
    rw [← sq_abs (mid b - 1/2)]
    exact pow_le_pow_left₀ he.le (le_of_not_gt (hB b h₁.le)) _
  simp [Real.volume_Ioi,he.ne'] at hne

end AlternatingHeight.Heat.Radial
