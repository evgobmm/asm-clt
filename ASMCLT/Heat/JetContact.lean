module

public import ASMCLT.Heat.JetModesDecay

@[expose] public section

noncomputable section
/-! The stationary equations provide an explicit analytic inverse to
the physical quarter chart. The angular coordinate comes first. -/

open ASM.Paper ASM.Paper.Stationary ASM.Paper.Surface ASM.Paper.Resolvent
open Filter Set
open scoped Topology ContDiff

namespace AlternatingHeight.Heat.Radial

def loc (p : Plane) : Plane :=
  ((dB integratedMoment p * dTheta slopeY p - dTheta integratedMoment p * dB slopeY p) / slopeDet p,
   (dTheta integratedMoment p * dB slopeX p - dB integratedMoment p * dTheta slopeX p) / slopeDet p)

def nw (q : Plane) : Plane := loc q.swap
def forward (z : Plane) : Plane := (liquidParameter z).swap
def NW := {z : Plane | quarterLiquid z}
def strip := {q : Plane | parameterStrip q.swap}

variable {z p q : Plane}

theorem open_NW : IsOpen NW := isOpen_liquid
theorem open_strip : IsOpen strip := isOpen_parameter.preimage continuous_swap
theorem in_strip (hz : z ∈ NW) : forward z ∈ strip := (liquid_spec hz).1
theorem strip_cylinder : strip ⊆ Effective.Rigid.Jet.cylinder := fun _ h => h.1

private theorem moment (hp : parameterStrip p) : AnalyticAt ℝ integratedMoment p := by
  have h := abs_lt.mpr hp.2
  unfold ASM.Paper.alpha at h
  exact analyticAt_integratedMoment (by linarith [Real.pi_pos])

theorem loc_analytic (hp : parameterStrip p) : AnalyticAt ℝ loc p := by
  obtain ⟨hx,hy⟩ := slope_analytic (abs_lt.mpr hp.2)
  have hm := moment hp
  have hd : AnalyticAt ℝ slopeDet p :=
    ((analyticAt_dB hx).mul (analyticAt_dTheta hy)).sub
      ((analyticAt_dB hy).mul (analyticAt_dTheta hx))
  exact ((((analyticAt_dB hm).mul (analyticAt_dTheta hy)).sub
    ((analyticAt_dTheta hm).mul (analyticAt_dB hy))).div hd (det_pos hp).ne').prod
    ((((analyticAt_dTheta hm).mul (analyticAt_dB hx)).sub
      ((analyticAt_dB hm).mul (analyticAt_dTheta hx))).div hd (det_pos hp).ne')

theorem nw_analytic (hq : q ∈ strip) : AnalyticAt ℝ nw q :=
  (loc_analytic hq).comp (f := Prod.swap) (analyticAt_snd.prod analyticAt_fst)

theorem forward_analytic (hz : z ∈ NW) : AnalyticAt ℝ forward z :=
  (analyticAt_snd.prod analyticAt_fst).comp (liquid_analytic hz)

theorem stationary_rows (hp : parameterStrip p) (z : Plane) :
    gradient z p = 0 ↔
      z.1*dB slopeX p + z.2*dB slopeY p = dB integratedMoment p ∧
      z.1*dTheta slopeX p + z.2*dTheta slopeY p = dTheta integratedMoment p := by
  have ht := abs_lt.mpr hp.2
  obtain ⟨hx,hy⟩ := slope_analytic ht
  have hm := moment hp
  have hs := (smoothPhase_analytic z ht).differentiableAt
  have hd := ((hx.differentiableAt.hasFDerivAt.const_mul z.1).add
    (hy.differentiableAt.hasFDerivAt.const_mul z.2)).sub hm.differentiableAt.hasFDerivAt
  have he : fderiv ℝ (smoothPhase z) p =
      z.1 • fderiv ℝ slopeX p + z.2 • fderiv ℝ slopeY p - fderiv ℝ integratedMoment p := by
    rw [show smoothPhase z = ((fun q => z.1*slopeX q) + fun q => z.2*slopeY q) - integratedMoment
      from funext (smooth_linear z)]
    exact hd.fderiv
  rw [Complex.ext_iff]
  change dB (smoothPhase z) p = 0 ∧ -dTheta (smoothPhase z) p = 0 ↔ _
  rw [dB_eq_fderiv hs,dTheta_eq_fderiv hs,he,
    dB_eq_fderiv hx.differentiableAt,dB_eq_fderiv hy.differentiableAt,
    dTheta_eq_fderiv hx.differentiableAt,dTheta_eq_fderiv hy.differentiableAt,
    dB_eq_fderiv hm.differentiableAt,dTheta_eq_fderiv hm.differentiableAt]
  simp only [sub_apply,add_apply,smul_apply,smul_eq_mul,neg_eq_zero,sub_eq_zero]

theorem loc_iff (hp : parameterStrip p) : gradient z p = 0 ↔ z = loc p := by
  rw [stationary_rows hp]
  have hd := (det_pos hp).ne'
  constructor
  · rintro ⟨h₁,h₂⟩
    apply Prod.ext <;> apply (eq_div_iff hd).mpr <;> unfold slopeDet
    · linear_combination dTheta slopeY p*h₁-dB slopeY p*h₂
    linear_combination dB slopeX p*h₂-dTheta slopeX p*h₁
  rintro rfl
  simp only [loc]
  constructor <;> field_simp <;> unfold slopeDet <;> ring

theorem nw_forward (hz : z ∈ NW) : nw (forward z) = z :=
  ((loc_iff (liquid_spec hz).1).mp (liquid_spec hz).2).symm

theorem forward_nw (hq : q ∈ strip) (hz : nw q ∈ NW) : forward (nw q) = q := by
  have he := (unique_gradient_zero hz).unique (liquid_spec hz)
    (show parameterStrip q.swap ∧ gradient (nw q) q.swap = 0 from
      ⟨hq,(loc_iff hq).mpr rfl⟩)
  exact congrArg Prod.swap he

theorem forward_inv (hz : z ∈ NW) : (fderiv ℝ forward z).IsInvertible := by
  have he : nw ∘ forward =ᶠ[𝓝 z] id :=
    mem_of_superset (open_NW.mem_nhds hz) fun _ hx => nw_forward hx
  have hs := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp z (nw_analytic (in_strip hz)).differentiableAt
    (forward_analytic hz).differentiableAt,fderiv_id] at hs
  have hi : Function.Injective (fderiv ℝ forward z) := by
    intro x y h
    have h₁ := DFunLike.congr_fun hs x
    have h₂ := DFunLike.congr_fun hs y
    rw [ContinuousLinearMap.comp_apply,h] at h₁
    exact h₁.symm.trans h₂
  exact ⟨(LinearEquiv.ofBijective (fderiv ℝ forward z).toLinearMap
    ⟨hi,LinearMap.surjective_of_injective hi⟩).toContinuousLinearEquiv,rfl⟩

theorem open_forward : IsOpen (forward '' NW) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨z,hz,rfl⟩
  obtain ⟨L,hL⟩ := forward_inv hz
  have hd : HasStrictFDerivAt forward (L : Plane →L[ℝ] Plane) z := by
    rw [hL]
    exact ((forward_analytic hz).contDiffAt (n := 1)).hasStrictFDerivAt one_ne_zero
  rw [← hd.map_nhds_eq_of_equiv]
  exact image_mem_map (open_NW.mem_nhds hz)

end AlternatingHeight.Heat.Radial

end

noncomputable section
/-! A finite interior chart parameter cannot accumulate at a contact
along only some approaches. The stationary gradient has isolated
zeros and the physical quarter liquid is convex. -/

open ASM.Paper ASM.Paper.Stationary ASM.Paper.Surface ASM.Paper.Resolvent
open Filter Set Real Metric
open scoped Topology

namespace AlternatingHeight.Heat.Radial

local notation "a₀" => ASM.Paper.alpha
variable {z p q : Plane}

private theorem nonzero (hz : X z < 1) {t : ℂ} (ht : |t.im| < a₀) :
    ¬complexGradient z =ᶠ[𝓝 t] 0 := by
  let S := {t : ℂ | |t.im| < a₀}
  have ha : AnalyticOnNhd ℝ (complexGradient z) S := fun _ h => analyticAt_complexGradient z h
  have hc : IsPreconnected S := by
    change IsPreconnected {t : ℂ | |t.im| < a₀}
    simp_rw [abs_lt]
    exact ((convex_halfSpace_im_gt _).inter (convex_halfSpace_im_lt _)).isPreconnected
  intro he
  have hu := ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero hc ht he (x := (0:ℂ))
    (by simp [S,ASM.Paper.alpha,Real.pi_pos])
  have hv : dB (smoothPhase z) (0,0) = 0 := congrArg Complex.re hu
  rw [smooth_initial z (by simp [ASM.Paper.alpha,Real.pi_pos])] at hv
  simp only [zero_div,mul_zero,div_one,cos_zero,sin_zero,sub_zero,mul_one] at hv
  exact (mul_pos (by positivity : 0 < 3/(2*π)) (sub_pos.mpr hz)).ne' hv

private theorem isolated (hq : q ∈ strip) (hz : X (nw q) < 1) :
    ∀ᶠ p in 𝓝 q, nw p = nw q → p = q := by
  let t := chart.symm q.swap
  have ht : |t.im| < a₀ := abs_lt.mpr hq.2
  have hg : complexGradient (nw q) t = 0 := (loc_iff hq).mpr rfl
  obtain ⟨n,_,c,hc,hl⟩ := Critical.local_factor realPart
    (analyticAt_complexGradient (nw q) ht) (analyticAt_factorCoefficient (show 0 < t.re from hq.1))
    (eventually_of_mem ((isOpen_lt Complex.continuous_im.abs
      (continuous_const (y := a₀))).mem_nhds (x := t) ht) fun s hs => gradient_equation (nw q) hs)
    hg (nonzero hz ht)
  have he : ∀ᶠ s in 𝓝 t, s ≠ t → complexGradient (nw q) s ≠ 0 := by
    apply (eventually_nhdsWithin_iff (s := {t}ᶜ)).mp
    filter_upwards [hl.eventually_ne hc] with s hs hzero
    simp [hzero] at hs
  have hv : Tendsto (fun p : Plane => chart.symm p.swap) (𝓝 q) (𝓝 t) :=
    (chart.symm.continuous.comp continuous_swap).tendsto q
  filter_upwards [hv.eventually he,open_strip.mem_nhds hq] with p hp hp' hp''
  have ha : complexGradient (nw q) (chart.symm p.swap) = 0 := (loc_iff hp').mpr hp''.symm
  exact Prod.swap_injective (chart.symm.injective (Classical.byContradiction fun hn => hp hn ha))

theorem contact_limit (hq : q ∈ strip) (hz : X (nw q) < 1)
    (hi : q ∈ closure (forward '' NW)) :
    Tendsto forward (𝓝[NW] (nw q)) (𝓝 q) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hv₀ : ∀ᶠ p in 𝓝 q, p ∈ strip ∧ (nw p = nw q → p = q) ∧ p ∈ ball q ε :=
    inter_mem (open_strip.mem_nhds hq) (inter_mem (isolated hq hz) (ball_mem_nhds q hε))
  obtain ⟨r,hr,h⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hv₀
  have hs : sphere q r ⊆ strip := fun _ hp => (h (sphere_subset_closedBall hp)).1
  have hc := (isCompact_sphere q r).image_of_continuousOn
    (show ContinuousOn nw (sphere q r) from fun _ hp =>
      (nw_analytic (hs hp)).continuousAt.continuousWithinAt)
  have hn : nw q ∉ nw '' sphere q r := by
    rintro ⟨p,hp,hp'⟩
    have h₀ := (h (sphere_subset_closedBall hp)).2.1 hp'
    exact hr.ne (by simpa [h₀] using mem_sphere.mp hp)
  obtain ⟨δ,hδ,he⟩ := Metric.mem_nhds_iff.mp (hc.isClosed.isOpen_compl.mem_nhds hn)
  have hw : ∀ᶠ p in 𝓝 q, p ∈ ball q r ∧ nw p ∈ ball (nw q) δ :=
    inter_mem (ball_mem_nhds q hr) ((nw_analytic hq).continuousAt.eventually
      (ball_mem_nhds (nw q) hδ))
  obtain ⟨_,⟨x,hx,rfl⟩,hp,hx'⟩ := ((mem_closure_iff_frequently.mp hi).and_eventually hw).exists
  rw [nw_forward hx] at hx'
  let K := NW ∩ ball (nw q) δ
  have hK : Convex ℝ K := convex_liquid.inter (convex_ball ..)
  have hv : ContinuousOn (fun x => dist (forward x) q) K :=
    fun _ hx => ((forward_analytic hx.1).continuousAt.dist (continuousAt_const (y := q))).mono_left nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (nw q) hδ)]
    with y hy hy'
  suffices dist (forward y) q ≤ r from (h (mem_closedBall.mpr this)).2.2
  by_contra! hb
  obtain ⟨w,hw,hw'⟩ := hK.isPreconnected.intermediate_value (a := x) (b := y)
    ⟨hx,hx'⟩ ⟨hy,hy'⟩ hv ⟨(mem_ball.mp hp).le,hb.le⟩
  exact (he hw.2) ⟨forward w,hw',nw_forward hw.1⟩

end AlternatingHeight.Heat.Radial
