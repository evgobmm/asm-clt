module

public import ASMLimitShape.MomentumEndpoints
public import ASMCLT.Heat.JetSectors

@[expose] public section

noncomputable section
open ASM.Paper ASM.Paper.Bethe ASM.Paper.Resolvent
open Real Filter Set
open scoped Topology ContDiff
namespace AlternatingHeight.Heat.Tension.Sea

section
/-! Compactify the exterior half-lines by dividing by sinh.
The new angular data are smooth even at the edge pole. -/

local notation "a₀" => ASM.Paper.alpha
local notation "L" B:max => (𝓝 B ×ˢ 𝓝[<] (2*a₀) : Filter Plane)

variable {B b v w t ε : ℝ}

namespace Angular

def point (t : ℝ) : Plane := ((sh t)⁻¹,ch t / sh t)

def rect (b : ℝ) : Set Plane :=
  let a := 1 + (sh b)⁻¹
  Icc (-a) a ×ˢ Icc (-a) a

theorem compact (b : ℝ) : IsCompact (rect b) := isCompact_Icc.prod isCompact_Icc

theorem point_mem (hb : 0 < b) (ht : b ≤ |t|) : point t ∈ rect b := by
  have hl : sh b ≤ |sh t| := by
    rw [sh,sh,abs_sinh,sinh_le_sinh,abs_div,abs_mul]; norm_num; linarith
  have hp := (shpos hb).trans_le hl
  have h₁ : |(sh t)⁻¹| ≤ 1 + (sh b)⁻¹ := by
    rw [abs_inv]
    have := one_div_le_one_div_of_le (shpos hb) hl
    simp only [one_div] at this
    linarith
  have h₂ : |ch t / sh t| ≤ 1 + (sh b)⁻¹ := by
    rw [abs_div,abs_of_pos (chpos t),div_le_iff₀ hp,add_mul,one_mul]
    have hh := mul_le_mul_of_nonneg_left hl (inv_pos.mpr (shpos hb)).le
    rw [inv_mul_cancel₀ (shpos hb).ne'] at hh
    linarith [ch_le t]
  exact ⟨abs_le.mp h₁,abs_le.mp h₂⟩

theorem nz (hb : 0 < b) (ht : b ≤ |t|) : sh t ≠ 0 := by
  apply abs_pos.mp
  rw [sh,abs_sinh,sinh_pos_iff,abs_pos]
  exact div_ne_zero (mul_ne_zero (by norm_num) (abs_pos.mp (hb.trans_le ht))) (by norm_num)

def R (z : Plane × ℝ) :=
  c * z.1.1 * z.1.2 * cos (3*z.2/4) / (1 + (z.1.1 * cos (3*z.2/4))^2)

def I (z : Plane × ℝ) :=
  c * z.1.1 * sin (3*z.2/4) / (1 + (z.1.1 * cos (3*z.2/4))^2)

private theorem norm (t v : ℝ) :
    Complex.normSq (D t v) = sh t ^ 2 + cos (3*v/4)^2 := by
  rw [← Complex.sq_norm,(coords t v).2.2]
  linarith only [csub t,sin_sq_add_cos_sq (3*v/4)]

structure Data (P : ℂ →L[ℝ] ℝ) (F : Plane × ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ 1 F
  read : ∀ t, sh t ≠ 0 → ∀ v, P (g t v) = F (point t,v)

private theorem denom_eq (h : sh t ≠ 0) (v : ℝ) :
    1 + ((sh t)⁻¹ * cos (3*v/4))^2 = (sh t ^ 2 + cos (3*v/4)^2) / sh t ^ 2 := by
  field_simp

theorem real_data : Data Complex.reCLM R where
  smooth := by unfold R; fun_prop (disch := intros; positivity)
  read := by
    intro t ht v
    rw [Complex.reCLM_apply,g_eq,Complex.div_re,Complex.ofReal_re,Complex.ofReal_im,
      (coords t v).1,norm]
    simp only [R,point,denom_eq ht,zero_mul,zero_div,add_zero,div_div_eq_mul_div]
    field_simp

theorem imag_data : Data Complex.imCLM I where
  smooth := by unfold I; fun_prop (disch := intros; positivity)
  read := by
    intro t ht v
    rw [Complex.imCLM_apply,g_eq,Complex.div_im,Complex.ofReal_re,Complex.ofReal_im,
      (coords t v).2.1,norm]
    simp only [I,point,denom_eq ht,zero_mul,zero_div,zero_sub,div_div_eq_mul_div]
    field_simp

theorem zero_data : Data 0 0 := ⟨contDiff_const,fun _ _ _ => rfl⟩

end Angular
end

section
/-! Uniform control of differences all the way to the upper edge. -/

local notation "a₀" => ASM.Paper.alpha
local notation "L" B:max => (𝓝 B ×ˢ 𝓝[<] (2*a₀) : Filter Plane)

variable {B b v w t ε : ℝ}

namespace Angular

variable {F G : Plane × ℝ → ℝ} {P Q : ℂ →L[ℝ] ℝ}

def rate (F : Plane × ℝ → ℝ) (z : Plane × ℝ) := fderiv ℝ F z (0,1)

theorem rate_at (h : ContDiff ℝ 1 F) (p : Plane) (v : ℝ) :
    HasDerivAt (fun x => F (p,x)) (rate F (p,v)) v :=
  (h.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt v
    ((hasDerivAt_const v p).prodMk (hasDerivAt_id' v))

theorem rate_im (p : Plane) : rate I (p,2*a₀) = rate 0 (p,2*a₀) := by
  have he : cos (3*(2*a₀)/4) = 0 := by
    rw [show 3*(2*a₀)/4 = π/2 by unfold ASM.Paper.alpha; ring,Real.cos_pi_div_two]
  have h := ((hasDerivAt_id' (2*a₀)).const_mul 3).div_const 4
  have hd := (h.sin.const_mul (c * p.1)).div
    (((h.cos.const_mul p.1).pow 2).const_add 1) (by simp [he])
  have hh : HasDerivAt (fun x => I (p,x)) 0 (2*a₀) := by
    simpa [I,he] using! hd
  exact ((rate_at imag_data.smooth p _).unique hh).trans
    ((hasDerivAt_const (2*a₀) (0:ℝ)).unique (rate_at zero_data.smooth p _))

theorem near_rate (h : ContDiff ℝ 1 F) (b : ℝ) (hε : 0 < ε) :
    ∃ δ > (0:ℝ), ∀ p ∈ rect b, ∀ v ∈ Icc 0 (2*a₀), 2*a₀-δ ≤ v →
      |rate F (p,v) - rate F (p,2*a₀)| ≤ ε := by
  have hc : Continuous (rate F) := (h.continuous_fderiv (by simp)).clm_apply continuous_const
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuousOn_iff_le.mp
    (((compact b).prod (isCompact_Icc (a := (0:ℝ)) (b := 2*a₀))).uniformContinuousOn_of_continuous
      hc.continuousOn) ε hε
  refine ⟨δ,hδ,fun p hp v hv hw => ?_⟩
  rw [← Real.dist_eq]
  apply hd (x := (p,v)) ⟨hp,hv⟩ (y := (p,2*a₀)) ⟨hp,hv.1.trans hv.2,le_rfl⟩
  rw [Prod.dist_eq,dist_self,Real.dist_eq,max_le_iff,abs_le]
  exact ⟨hδ.le,by linarith,by linarith [hv.2]⟩

theorem control (hF : Data P F) (hG : Data Q G)
    (he : ∀ p, rate F (p,2*a₀) = rate G (p,2*a₀)) (hb : 0 < b) (hε : 0 < ε) :
    ∃ δ > (0:ℝ), ∀ v ∈ Ico 0 (2*a₀), 2*a₀-δ ≤ v → ∀ w ∈ Ico 0 (2*a₀), 2*a₀-δ ≤ w →
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ t, b ≤ |t| →
      |(P (g t (v+s)) - Q (g t (w+s))) - (P (g t v) - Q (g t w))| ≤ ε*s := by
  obtain ⟨r,hr,hr'⟩ := near_rate hF.smooth b (half_pos hε)
  obtain ⟨a,ha,ha'⟩ := near_rate hG.smooth b (half_pos hε)
  refine ⟨min r a,lt_min hr ha,fun v hv hrv w hw haw => ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hv.2),Ioo_mem_nhdsGT
    (sub_pos.mpr hw.2)] with s hs ht'
  intro t ht
  let p := point t
  let f (x : ℝ) := F (p,v+x) - G (p,w+x)
  let d (x : ℝ) := rate F (p,v+x) - rate G (p,w+x)
  have hd (x : ℝ) : HasDerivAt f (d x) x := by
    simpa only [f,d,Function.comp_def,mul_one] using!
      (((rate_at hF.smooth p _).comp x ((hasDerivAt_id' x).const_add v)).sub
       ((rate_at hG.smooth p _).comp x ((hasDerivAt_id' x).const_add w)))
  have hp := point_mem hb ht
  have h (x) (hx : x ∈ Ico (0:ℝ) s) : ‖d x‖ ≤ ε := by
    have hf := hr' p hp (v+x) ⟨add_nonneg hv.1 hx.1,by linarith [hx.2,hs.2]⟩
      (by linarith [min_le_left r a,hx.1])
    have hg := ha' p hp (w+x) ⟨add_nonneg hw.1 hx.1,by linarith [hx.2,ht'.2]⟩
      (by linarith [min_le_right r a,hx.1])
    rw [he] at hf
    unfold d
    rw [Real.norm_eq_abs,abs_le]
    obtain ⟨_,_⟩ := abs_le.mp hf
    obtain ⟨_,_⟩ := abs_le.mp hg
    constructor <;> linarith
  have hl := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun x _ => (hd x).hasDerivWithinAt) h s ⟨hs.1.le,le_rfl⟩
  simp only [hF.read _ (nz hb ht),hG.read _ (nz hb ht)]
  simpa only [f,p,Real.norm_eq_abs,add_zero,sub_zero] using hl

end Angular
end

section
/-! The angular derivative of the real part extends to the seam.
That of the imaginary part converges to zero. -/

local notation "a₀" => ASM.Paper.alpha
local notation "L" B:max => (𝓝 B ×ˢ 𝓝[<] (2*a₀) : Filter Plane)

variable {B b v w t ε : ℝ}

namespace Angular

theorem near_top (hb : 0 < B) :
    ∀ᶠ p in L B, B/2 ≤ p.1 ∧ p.2 ∈ Ico 0 (2*a₀) := by
  have hh : 0 < 2*a₀ := by unfold ASM.Paper.alpha; positivity
  filter_upwards [(tendsto_fst : Tendsto Prod.fst (L B) (𝓝 B)).eventually
    (lt_mem_nhds (half_lt_self hb)),(tendsto_snd : Tendsto Prod.snd (L B)
      (𝓝[<] (2*a₀))).eventually (Ioo_mem_nhdsLT hh)] with p hp hq
  exact ⟨hp.le,Ioo_subset_Ico_self hq⟩

private theorem nearby {P Q : ℂ →L[ℝ] ℝ} {F G : Plane × ℝ → ℝ}
    (hF : Data P F) (hG : Data Q G)
    (he : ∀ p, rate F (p,2*a₀) = rate G (p,2*a₀)) (hb : 0 < B) (hε : 0 < ε) :
    ∃ w : ℝ, ∀ᶠ p in L B, dist (delta P p) (delta Q (B,w)) < ε := by
  obtain ⟨δ,hδ,h⟩ := control hF hG he (half_pos hb) (show 0 < ε/8 by positivity)
  have hh : 0 < 2*a₀ := by unfold ASM.Paper.alpha; positivity
  have hn : ∀ᶠ v in 𝓝[<] (2*a₀), v ∈ Ico 0 (2*a₀) ∧ 2*a₀-δ ≤ v := by
    filter_upwards [Ioo_mem_nhdsLT hh,Ioo_mem_nhdsLT (sub_lt_self _ hδ)] with v hv hw
    exact ⟨Ioo_subset_Ico_self hv,hw.1.le⟩
  obtain ⟨w,hw,hw'⟩ := hn.exists
  have hq := analytic Q (p := (B,w)) (by dsimp; rw [abs_of_nonneg hw.1]; exact hw.2)
  have hqc : ContinuousAt (fun b => delta Q (b,w)) B :=
    (hq.fderiv.continuousAt.clm_apply (continuousAt_const (y := ((0,1):Plane)))).comp
      (f := fun b => (b,w)) (by fun_prop)
  refine ⟨w,?_⟩
  filter_upwards [near_top hb,tendsto_snd.eventually hn,
    (hqc.tendsto.comp tendsto_fst).eventually
      (Metric.ball_mem_nhds _ (half_pos hε))] with p hp hv hc
  have hr := derivative (P := P) (Q := Q) ((half_pos hb).le.trans hp.1) hv.1 hw
    (show 0 ≤ ε/8 by positivity) ((h p.2 hv.1 hv.2 w hw hw').mono
      fun _ hs t ht => hs t (hp.1.trans ht))
  rw [← Real.dist_eq] at hr
  change dist (delta Q (p.1,w)) (delta Q (B,w)) < ε/2 at hc
  refine (dist_triangle _ _ _).trans_lt ((add_lt_add_of_le_of_lt hr hc).trans_le ?_)
  linarith

theorem delta_real (hb : 0 < B) :
    ∃ a : ℝ, Tendsto (delta Complex.reCLM) (L B) (𝓝 a) := by
  apply cauchy_map_iff_exists_tendsto.mp
  refine Metric.cauchy_iff.mpr ⟨inferInstance,fun ε he => ?_⟩
  obtain ⟨w,hw⟩ := nearby real_data real_data (fun _ => rfl) hb (half_pos he)
  refine ⟨Metric.ball (delta Complex.reCLM (B,w)) (ε/2),hw,?_⟩
  intro x hx y hy
  exact (dist_triangle_right x y _).trans_lt ((add_lt_add (Metric.mem_ball.mp hx)
    (Metric.mem_ball.mp hy)).trans_eq (add_halves _))

theorem delta_imag (hb : 0 < B) : Tendsto (delta Complex.imCLM) (L B) (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨w,hw⟩ := nearby imag_data zero_data rate_im hb he
  have hf : E 0 = fun _ => 0 := rfl
  simpa only [show delta 0 (B,w) = 0 by simp [delta,hf]] using hw

end Angular
end

section
/-! Commuting the two derivatives of each Bethe primitive recovers
the width derivative from angular data. -/

local notation "a₀" => ASM.Paper.alpha
local notation "L" B:max => (𝓝 B ×ˢ 𝓝[<] (2*a₀) : Filter Plane)

variable {B b v w t ε : ℝ}

namespace Angular

local notation "U" => E Complex.reCLM
local notation "V" => E Complex.imCLM

private theorem cross {F X Y : Plane → ℝ} {r : ℝ → ℝ} {p : Plane}
    (hf : AnalyticAt ℝ F p) (hx : AnalyticAt ℝ X p) (hy : AnalyticAt ℝ Y p)
    (hr : AnalyticAt ℝ r p.1) (hn : r p.1 ≠ 0)
    (ha : dB F =ᶠ[𝓝 p] (fun z => r z.1 * X z))
    (hb : dTheta F =ᶠ[𝓝 p] (fun z => r z.1 * Y z)) :
    fderiv ℝ Y p (1,0) = fderiv ℝ X p (0,1) - deriv r p.1 / r p.1 * Y p := by
  have he := dB_dTheta_comm hf
  rw [dB_congr hb,dTheta_congr ha] at he
  have ht : DifferentiableAt ℝ (fun t : ℝ => X (p.1,t)) p.2 :=
    (hx.comp (f := fun t : ℝ => (p.1,t)) (analyticAt_const.prod analyticAt_id)).differentiableAt
  have hu : DifferentiableAt ℝ (fun s : ℝ => Y (s,p.2)) p.1 :=
    (analyticAt_B_slice hy).differentiableAt
  rw [← dB_eq_fderiv hy.differentiableAt,← dTheta_eq_fderiv hx.differentiableAt]
  unfold dB dTheta at he ⊢
  dsimp only at he
  rw [deriv_fun_mul hr.differentiableAt hu,deriv_const_mul _ ht] at he
  field_simp
  linarith only [he]

def r (b : ℝ) := 2 * charge b
def s (b : ℝ) := 2 * π / charge b

theorem r_analytic (B : ℝ) : AnalyticAt ℝ r B :=
  analyticAt_const.mul (analytic_charge B)

theorem s_analytic (hb : 0 ≤ B) : AnalyticAt ℝ s B :=
  analyticAt_const.div (analytic_charge B) (charge_pos hb).ne'

theorem r_ne (hb : 0 ≤ B) : r B ≠ 0 := mul_ne_zero (by norm_num) (charge_pos hb).ne'

theorem s_ne (hb : 0 ≤ B) : s B ≠ 0 := by
  unfold s
  have := charge_pos hb
  positivity

private def F (p : Plane) := filling p.1 (-p.2)
private def G (p : Plane) := -conjugateField p.1 (-p.2)

private theorem pair (p : Plane) (hb : 0 < p.1) (hv : |p.2| < 2*a₀) :
    dB F p = r p.1 * U p ∧ dTheta F p = r p.1 * V p ∧
    dB G p = s p.1 * (-V p) ∧ dTheta G p = s p.1 * U p := by
  obtain ⟨B,v⟩ := p
  have hh : |-v| < 2*a₀ := by rwa [abs_neg]
  refine ⟨(filling_dB hh B).deriv,?_,?_,?_⟩
  · simpa [dTheta,F,Function.comp_def,r,E,endpoint] using
      ((filling_dv hh B).comp v (hasDerivAt_id' v).neg).deriv
  · simpa [dB,G,s,E,endpoint,div_mul_eq_mul_div] using
      (conjugate_along hb.le hh (hasDerivAt_id' B) (hasDerivAt_const B (-v)) rfl rfl).neg.deriv
  · have ht := (conjugate_along hb.le hh (hasDerivAt_const v B)
      (hasDerivAt_id' v).neg rfl rfl).deriv
    simp [dTheta,G,s,E,endpoint,Complex.mul_im,div_mul_eq_mul_div] at ht ⊢
    rw [ht]
    ring

theorem system {p : Plane} (hb : 0 < p.1) (hv : |p.2| < 2*a₀) :
    fderiv ℝ U p (1,0) = -delta Complex.imCLM p - deriv s p.1 / s p.1 * U p ∧
    fderiv ℝ V p (1,0) = delta Complex.reCLM p - deriv r p.1 / r p.1 * V p := by
  have h : ∀ᶠ q : Plane in 𝓝 p, 0 < q.1 ∧ |q.2| < 2*a₀ :=
    ((continuous_fst.tendsto p).eventually (lt_mem_nhds hb)).and
      ((continuous_snd.abs.tendsto p).eventually (gt_mem_nhds hv))
  have hh := h.mono fun z hz => pair z hz.1 hz.2
  have hU := analytic Complex.reCLM hv
  have hV := analytic Complex.imCLM hv
  have hn : |(p.1,-p.2).2| < 2*a₀ := by simpa using hv
  have hf : AnalyticAt ℝ F p := (analytic_filling hn).comp
    (f := fun z : Plane => (z.1,-z.2)) (analyticAt_fst.prod analyticAt_snd.neg)
  have hg : AnalyticAt ℝ G p := ((analytic_conjugate (p := (p.1,-p.2)) hb.le hn).comp
    (f := fun z : Plane => (z.1,-z.2)) (analyticAt_fst.prod analyticAt_snd.neg)).neg
  refine ⟨?_,cross hf hU hV (r_analytic _) (r_ne hb.le)
    (hh.mono fun _ hz => hz.1) (hh.mono fun _ hz => hz.2.1)⟩
  have eq := cross hg hV.neg hU (s_analytic hb.le) (s_ne hb.le)
    (hh.mono fun _ hz => hz.2.2.1) (hh.mono fun _ hz => hz.2.2.2)
  simpa [delta,fderiv_neg] using eq

end Angular
end

section
local notation "a₀" => ASM.Paper.alpha
local notation "L" B:max => (𝓝 B ×ˢ 𝓝[<] (2*a₀) : Filter Plane)

variable {B b v w t ε : ℝ}

open Angular

theorem high_derivs (hb : 0 < B) :
    ∃ a b : ℝ,
      Tendsto (fun p : Plane => fderiv ℝ (fun t : Plane => (endpoint t.1 t.2).re) p (1,0)) (L B) (𝓝 0) ∧
      Tendsto (fun p : Plane => fderiv ℝ (fun t : Plane => (endpoint t.1 t.2).re) p (0,1)) (L B) (𝓝 a) ∧
      Tendsto (fun p : Plane => fderiv ℝ (fun t : Plane => (endpoint t.1 t.2).im) p (1,0)) (L B) (𝓝 b) ∧
      Tendsto (fun p : Plane => fderiv ℝ (fun t : Plane => (endpoint t.1 t.2).im) p (0,1)) (L B) (𝓝 0) := by
  obtain ⟨a,ha⟩ := delta_real hb
  obtain ⟨d,_,hd⟩ := high_im hb
  have hz := delta_imag hb
  have ht : Tendsto Prod.fst (L B) (𝓝 B) := tendsto_fst
  have ratio {g : ℝ → ℝ} (h : AnalyticAt ℝ g B) (hn : g B ≠ 0) :
      Tendsto (fun p : Plane => deriv g p.1 / g p.1) (L B) (𝓝 (deriv g B / g B)) :=
    (h.deriv.continuousAt.tendsto.comp ht).div (h.continuousAt.tendsto.comp ht) hn
  refine ⟨a,a - deriv r B / r B * d,?_,ha,?_,hz⟩
  · have h := hz.neg.sub ((ratio (s_analytic hb.le) (s_ne hb.le)).mul (high_re hb))
    rw [neg_zero,mul_zero,sub_zero] at h
    apply h.congr'
    filter_upwards [near_top hb] with p hp
    exact (system ((half_pos hb).trans_le hp.1) (by
      rw [abs_of_nonneg hp.2.1]; exact hp.2.2)).1.symm
  · apply (ha.sub ((ratio (r_analytic B) (r_ne hb.le)).mul hd)).congr'
    filter_upwards [near_top hb] with p hp
    exact (system ((half_pos hb).trans_le hp.1) (by
      rw [abs_of_nonneg hp.2.1]; exact hp.2.2)).2.symm
end

end AlternatingHeight.Heat.Tension.Sea

end

noncomputable section
/-! C² regularity and range of the global slope chart. -/

open ASM.Paper ASM.Paper.Stationary ASM.Paper.Surface ASM.Paper.Bethe
open Filter Set
open scoped Topology

namespace AlternatingHeight.Heat.Radial
open Effective.Rigid.Jet

local notation "a₀" => ASM.Paper.alpha

variable {q p : Plane}

theorem sigma_seam (hq : q ∈ band) (hs : q.1 = a₀) :
    sigma q = (filling q.2 0,1/2) := by
  rw [sigma_band hq,seam_value hs]
  simp [joinX,slopeX,hs]

theorem spin_square : spin p ∈ openSquare ↔ p ∈ openSquare := by
  simp only [spin,Equiv.coe_fn_mk,openSquare,mem_prod,mem_Ioo]
  constructor
  · rintro ⟨h₁,h₂,h₃⟩
    exact ⟨⟨by linarith,by linarith⟩,h₁⟩
  rintro ⟨⟨h₁,h₂⟩,h₃⟩
  exact ⟨h₃,by linarith,by linarith⟩

theorem sigma_maps : MapsTo sigma cylinder openSquare := by
  intro q hq
  refine sweep (P := fun p => sigma p ∈ openSquare) ?_ ?_ ?_ hq
  · intro p hp
    rw [sigma_strip hp]
    exact (entropy_at_slopes hp (det_pos hp).ne').1
  · intro p hp hs
    rw [sigma_seam hp hs]
    obtain ⟨hl,hu⟩ := filling_interior (B := p.2) (v := 0) hp.2 (by rw [abs_zero]; exact pa.le)
    exact ⟨⟨hl,by linarith⟩,by norm_num,by norm_num⟩
  intro p _
  rw [sigma_next,spin_square]

theorem sigma_strip_analytic (hq : q ∈ strip) : AnalyticAt ℝ sigma q := by
  refine ((slopes_analytic (p := q.swap) (abs_lt.mpr hq.2)).comp
    (f := Prod.swap) (analyticAt_snd.prod analyticAt_fst)).congr ?_
  filter_upwards [open_strip.mem_nhds hq] with p hp
  exact (sigma_strip hp).symm

theorem sigma_band_C2 (hq : q ∈ band) : ContDiffAt ℝ 2 sigma q := by
  have ht : Terminal := fun _ hb => Tension.Sea.high_derivs hb
  refine ((joinX_analytic hq).contDiffAt.prodMk (joinY_C2 ht hq)).congr_of_eventuallyEq ?_
  filter_upwards [band_open.mem_nhds hq] with p hp
  exact sigma_band hp

theorem sigma_C2 (hq : q ∈ cylinder) : ContDiffAt ℝ 2 sigma q := by
  refine sweep (P := fun p => ContDiffAt ℝ 2 sigma p)
    (fun _ h => (sigma_strip_analytic h).contDiffAt) (fun _ h _ => sigma_band_C2 h) ?_ hq
  intro p _
  constructor
  · intro h
    have he : ContDiffAt ℝ 2 (fun q => sigma (q-(2*a₀,0))) (advance p) := by
      have h₀ : ContDiffAt ℝ 2 sigma (advance p-(2*a₀,0)) := by simpa [advance] using h
      exact h₀.comp (advance p) (f := fun q => q-(2*a₀,0)) (by fun_prop)
    have h₁ : ContDiffAt ℝ 2 spin (sigma (advance p-(2*a₀,0))) := by
      change ContDiffAt ℝ 2 (fun p : Plane => (p.2,1-p.1)) _
      fun_prop
    refine (h₁.comp (advance p) (f := fun q => sigma (q-(2*a₀,0))) he).congr_of_eventuallyEq (Eventually.of_forall fun q => ?_)
    have hn := sigma_next (q-(2*a₀,0))
    rw [show advance (q-(2*a₀,0)) = q by simp [advance]] at hn
    exact hn
  intro h
  have h₁ : ContDiffAt ℝ 2 spin.symm (sigma (advance p)) := by
    change ContDiffAt ℝ 2 (fun p : Plane => (1-p.2,p.1)) _
    fun_prop
  have h₂ : ContDiffAt ℝ 2 advance p := by unfold advance; fun_prop
  refine (h₁.comp p (f := sigma ∘ advance) (h.comp _ h₂)).congr_of_eventuallyEq (Eventually.of_forall fun q => ?_)
  exact (spin.symm_apply_eq.mpr (sigma_next q)).symm

end AlternatingHeight.Heat.Radial

end

noncomputable section
/-! Invertibility of the slope chart everywhere, including the seam. -/

open ASM.Paper ASM.Paper.Stationary ASM.Paper.Surface ASM.Paper.Bethe ASM.Paper.Resolvent
open Filter Set
open scoped Topology

namespace AlternatingHeight.Heat.Radial
open Effective.Rigid.Jet

local notation "a₀" => ASM.Paper.alpha
local notation "e₁" => ((1,0) : Plane)
local notation "e₂" => ((0,1) : Plane)

variable {q p : Plane}

theorem advance_mem (hq : q ∈ cylinder) : advance q ∈ cylinder := by
  change 0 < q.2+0
  rwa [add_zero]

theorem spin_d (p : Plane) : HasFDerivAt spin ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    (-ContinuousLinearMap.fst ℝ ℝ ℝ)) p :=
  hasFDerivAt_snd.prodMk (hasFDerivAt_fst.const_sub 1)

theorem sigma_d_next (hq : q ∈ cylinder) (v : Plane) :
    fderiv ℝ sigma (advance q) v = J (fderiv ℝ sigma q v) := by
  have hd : HasFDerivAt advance (ContinuousLinearMap.id ℝ Plane) q :=
    (hasFDerivAt_id q).add_const _
  have h := ((sigma_C2 (advance_mem hq)).differentiableAt (by decide)).hasFDerivAt.comp q hd
  have h' := (spin_d (sigma q)).comp q ((sigma_C2 hq).differentiableAt (by decide)).hasFDerivAt
  exact DFunLike.congr_fun (h.unique (h'.congr_of_eventuallyEq
    (Eventually.of_forall sigma_next))) v

theorem sigma_d_strip (hq : q ∈ strip) (v : Plane) :
    fderiv ℝ sigma q v = fderiv ℝ slopes q.swap v.swap := by
  have hd : HasFDerivAt Prod.swap ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod
      (ContinuousLinearMap.fst ℝ ℝ ℝ)) q :=
    hasFDerivAt_snd.prodMk hasFDerivAt_fst
  have h := (slopes_analytic (p := q.swap) (abs_lt.mpr hq.2)).differentiableAt.hasFDerivAt.comp q hd
  have he := h.congr_of_eventuallyEq (f₁ := sigma)
    (mem_of_superset (open_strip.mem_nhds hq) fun _ hp => sigma_strip hp)
  exact DFunLike.congr_fun he.fderiv v

theorem sigma_det (hq : q ∈ cylinder) : (fderiv ℝ sigma q).det < 0 := by
  refine sweep (P := fun p => (fderiv ℝ sigma p).det < 0) ?_ ?_ ?_ hq
  · intro p hp
    obtain ⟨hx,hy⟩ := slope_analytic (p := p.swap) (abs_lt.mpr hp.2)
    rw [LiquidRegular.det_formula,sigma_d_strip hp,sigma_d_strip hp]
    have he := det_pos hp
    rw [slopeDet,dB_eq_fderiv hx.differentiableAt,dB_eq_fderiv hy.differentiableAt,
      dTheta_eq_fderiv hx.differentiableAt,dTheta_eq_fderiv hy.differentiableAt] at he
    rw [show fderiv ℝ slopes p.swap = _ from
      (hx.differentiableAt.hasFDerivAt.prodMk hy.differentiableAt.hasFDerivAt).fderiv]
    simp only [ContinuousLinearMap.prod_apply,Prod.swap] at he ⊢
    linarith
  · intro p hp hs
    obtain ⟨hx,hx'⟩ := joinX_seam hp hs
    obtain ⟨hy,hy'⟩ := joinY_seam hp hs
    have hd := (joinX_analytic hp).differentiableAt.hasFDerivAt.prodMk
      ((joinY_C1 hp).differentiableAt one_ne_zero).hasFDerivAt
    have he := hd.congr_of_eventuallyEq (f₁ := sigma)
      (mem_of_superset (band_open.mem_nhds hp) fun _ hu => sigma_band hu)
    rw [LiquidRegular.det_formula,he.fderiv]
    change dx joinX p * dy joinY p - dx joinY p * dy joinX p < 0
    rw [hx,zero_mul]
    exact sub_neg.mpr (mul_pos hy hx')
  intro p hp
  have he : (fderiv ℝ sigma (advance p)).det = (fderiv ℝ sigma p).det := by
    rw [LiquidRegular.det_formula,LiquidRegular.det_formula,sigma_d_next hp,sigma_d_next hp]
    simp only [J]
    ring
  rw [he]

theorem sigma_invertible (hq : q ∈ cylinder) :
    ∃ L : Plane ≃L[ℝ] Plane, HasFDerivAt sigma (L : Map) q := by
  let L := (LinearMap.equivOfDetNeZero (fderiv ℝ sigma q).toLinearMap
    (sigma_det hq).ne).toContinuousLinearEquiv
  exact ⟨L,((sigma_C2 hq).differentiableAt (by decide)).hasFDerivAt⟩

theorem sigma_local (hq : q ∈ cylinder) :
    ∃ f : OpenPartialHomeomorph Plane Plane, q ∈ f.source ∧ f.source ⊆ cylinder ∧
      EqOn f sigma f.source ∧ ∀ p ∈ f.target, ContDiffAt ℝ 2 f.symm p := by
  obtain ⟨L,hL⟩ := sigma_invertible hq
  let g := (sigma_C2 hq).toOpenPartialHomeomorph sigma hL (by decide)
  let f := g.restrOpen cylinder cylinder_open
  have hs : f.source ⊆ cylinder := fun _ h => h.2
  refine ⟨f,⟨(sigma_C2 hq).mem_toOpenPartialHomeomorph_source hL (by decide),hq⟩,
    hs,fun _ _ => rfl,?_⟩
  intro p hp
  have hr := hs (f.map_target hp)
  obtain ⟨M,hM⟩ := sigma_invertible hr
  exact f.contDiffAt_symm hp hM (sigma_C2 hr)

end AlternatingHeight.Heat.Radial

end

noncomputable section
/-! The metric identity holds on the full cylinder by continuity and
the rotational symmetry of the tension Hessian. -/

open ASM.Paper ASM.Paper.Stationary ASM.Paper.Surface
open Filter Set
open scoped Topology

namespace AlternatingHeight.Heat.Radial
open Effective.Rigid.Jet

local notation "a₀" => ASM.Paper.alpha

variable {q p : Plane}

theorem tension_spin (hp : p ∈ openSquare) : tension (spin p) = tension p := by
  have h : p ∈ ASM.Paper.square := interior_subset (by rw [interior_square]; exact hp)
  have h' : (p.2,p.1) ∈ ASM.Paper.square := ⟨⟨h.1.2,h.1.1⟩,h.2.2,h.2.1⟩
  exact congrArg Neg.neg ((entropy_mirror h').trans (entropy_swap h))

theorem gradient_spin (hp : p ∈ openSquare) (v : Plane) :
    fderiv ℝ tension (spin p) (J v) = fderiv ℝ tension p v := by
  have h := ((Tension.interior_C2 (spin_square.mpr hp)).differentiableAt
    (by decide)).hasFDerivAt.comp p (spin_d p)
  have ho : IsOpen openSquare := isOpen_Ioo.prod isOpen_Ioo
  have he := h.congr_of_eventuallyEq (f₁ := tension)
    (mem_of_superset (ho.mem_nhds hp) fun _ hq => (tension_spin hq).symm)
  exact DFunLike.congr_fun he.fderiv.symm v

theorem hessian_spin (hp : p ∈ openSquare) (u v : Plane) :
    fderiv ℝ (fderiv ℝ tension) (spin p) (J u) (J v) =
      fderiv ℝ (fderiv ℝ tension) p u v := by
  let A (x) := ContinuousLinearMap.apply ℝ ℝ (x : Plane)
  have ho : IsOpen openSquare := isOpen_Ioo.prod isOpen_Ioo
  have he : A (J v) ∘ (fderiv ℝ tension ∘ spin) =ᶠ[𝓝 p] A v ∘ fderiv ℝ tension :=
    mem_of_superset (ho.mem_nhds hp) fun _ hq => gradient_spin hq v
  have h := (A (J v)).hasFDerivAt.comp p
    ((Tension.strict_gradient (spin_square.mpr hp)).hasFDerivAt.comp p (spin_d p))
  have h' := (A v).hasFDerivAt.comp p (Tension.strict_gradient hp).hasFDerivAt
  exact DFunLike.congr_fun (h.unique (h'.congr_of_eventuallyEq he)) u

def MetricLaw (q : Plane) := ∀ u v : Plane,
  fderiv ℝ (fderiv ℝ tension) (sigma q) (fderiv ℝ sigma q u) (J v) =
    rho q * pair (fderiv ℝ sigma q (J u)) v

theorem metric_next (hq : q ∈ cylinder) : MetricLaw q ↔ MetricLaw (advance q) := by
  have hw : rho (advance q) = rho q := by simp [rho,advance]
  have h (u v : Plane) :
      (fderiv ℝ (fderiv ℝ tension) (sigma (advance q))
        (fderiv ℝ sigma (advance q) u) (J (J v)) =
        rho (advance q) * pair (fderiv ℝ sigma (advance q) (J u)) (J v)) ↔
      (fderiv ℝ (fderiv ℝ tension) (sigma q) (fderiv ℝ sigma q u) (J v) =
        rho q * pair (fderiv ℝ sigma q (J u)) v) := by
    rw [sigma_next,sigma_d_next hq,sigma_d_next hq,hessian_spin (sigma_maps hq),hw,
      show ∀ x, pair (J x) (J v) = pair x v from fun x => by simp [pair,J,add_comm]]
  constructor
  · intro he u v
    obtain ⟨z,rfl⟩ : ∃ z, J z = v := ⟨(-v.2,v.1),by simp [J]⟩
    exact (h u z).mpr (he u z)
  intro he u v
  exact (h u v).mp (he u (J v))

theorem sigma_metric (hq : q ∈ cylinder) (u v : Plane) :
    fderiv ℝ (fderiv ℝ tension) (sigma q) (fderiv ℝ sigma q u) (J v) =
      rho q * pair (fderiv ℝ sigma q (J u)) v := by
  have h (p : Plane) (hp : p ∈ strip) : MetricLaw p := by
    intro x y
    rw [sigma_strip hp,sigma_d_strip hp,sigma_d_strip hp]
    exact slope_metric hp x y
  refine sweep (P := MetricLaw) h ?_ (fun _ hw => metric_next hw) hq u v
  intro p hp hs x y
  have hc : p ∈ cylinder := hp.2
  have hd := (sigma_C2 hc).continuousAt_fderiv (by decide)
  have hh := (Tension.continuous_hessian (sigma_maps hc)).comp (sigma_C2 hc).continuousAt
  have hl : ContinuousAt (fun z => fderiv ℝ (fderiv ℝ tension) (sigma z)
      (fderiv ℝ sigma z x) (J y)) p :=
    (hh.clm_apply (hd.clm_apply continuousAt_const)).clm_apply continuousAt_const
  have hr : ContinuousAt (fun z => rho z * pair (fderiv ℝ sigma z (J x)) y) p := by
    have he : ContinuousAt (fun z => fderiv ℝ sigma z (J x)) p := hd.clm_apply continuousAt_const
    exact (conductivity.analytic p hc).continuousAt.mul
      ((he.fst.mul continuousAt_const).add (he.snd.mul continuousAt_const))
  have ht : Tendsto (fun t : ℝ => (t,p.2)) (𝓝[<] p.1) (𝓝 p) :=
    (tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id.prodMk_nhds tendsto_const_nhds))
  apply tendsto_nhds_unique ((hl.tendsto.comp ht).congr' _) (hr.tendsto.comp ht)
  filter_upwards [Ioo_mem_nhdsLT (show -a₀ < p.1 by rw [hs]; linarith [pa])] with t ht'
  exact h (t,p.2) ⟨hc,ht'.1,ht'.2.trans_eq hs⟩ x y

end AlternatingHeight.Heat.Radial

end

noncomputable section
/-! The slopes are exactly harmonic: the rotated tension gradient
is an explicit stream for each linear combination. -/

open ASM.Paper ASM.Paper.Calibration
open Filter Set
open scoped Topology

namespace AlternatingHeight.Heat.Radial
open Effective.Rigid.Jet

local notation "e₁" => ((1,0) : Plane)
local notation "e₂" => ((0,1) : Plane)

variable {p q v : Plane}

def component (v q : Plane) := pair (sigma q) v
def dual (v q : Plane) := fderiv ℝ tension (sigma q) (J v)

theorem component_eq (v : Plane) :
    component v = form v.1 v.2 ∘ sigma := by
  ext
  simp [component,pair,form_apply,mul_comm]

theorem component_C2 (hq : q ∈ cylinder) (v : Plane) :
    ContDiffAt ℝ 2 (component v) q := by
  rw [component_eq]
  exact (form v.1 v.2).contDiff.contDiffAt.comp _ (sigma_C2 hq)

theorem component_d (hq : q ∈ cylinder) (v w : Plane) :
    fderiv ℝ (component v) q w = pair (fderiv ℝ sigma q w) v := by
  rw [component_eq,((form v.1 v.2).hasFDerivAt.comp q
    ((sigma_C2 hq).differentiableAt (by decide)).hasFDerivAt).fderiv]
  simp [pair,form_apply,mul_comm]

theorem dual_identity (hq : q ∈ cylinder) (v : Plane) :
    DifferentiableAt ℝ (dual v) q ∧
      dx (dual v) q = -(rho * dy (component v)) q ∧
      dy (dual v) q = (rho * dx (component v)) q := by
  have hd := (ContinuousLinearMap.apply ℝ ℝ (J v)).hasFDerivAt.comp q
    ((Tension.strict_gradient (sigma_maps hq)).hasFDerivAt.comp q
      ((sigma_C2 hq).differentiableAt (by decide)).hasFDerivAt)
  have he (u : Plane) : fderiv ℝ (dual v) q u =
      rho q * pair (fderiv ℝ sigma q (J u)) v :=
    (DFunLike.congr_fun hd.fderiv u).trans (sigma_metric hq u v)
  refine ⟨hd.differentiableAt,?_⟩
  unfold dx dy
  rw [he,he,Pi.mul_apply,Pi.mul_apply,component_d hq,component_d hq,
    show J e₂ = e₁ by simp [J],show J e₁ = -e₂ by ext <;> simp [J],map_neg]
  simp [pair]
  ring

theorem component_harmonic (hq : q ∈ cylinder) (v : Plane) :
    dx (rho * dx (component v)) q + dy (rho * dy (component v)) q = 0 := by
  have h := cylinder_open.eventually_mem hq
  have hx : dx (dual v) =ᶠ[𝓝 q] -(rho * dy (component v)) :=
    h.mono fun _ hz => (dual_identity hz v).2.1
  have hy : dy (dual v) =ᶠ[𝓝 q] rho * dx (component v) :=
    h.mono fun _ hz => (dual_identity hz v).2.2
  have hu := ((component_C2 hq v).fderiv_right (m := 1) (by decide))
  have hr : ContDiffAt ℝ 1 rho q := (conductivity.analytic q hq).contDiffAt
  have ha : ContDiffAt ℝ 2 (dual v) q := c2_of_partials
    (h.mono fun _ hz => (dual_identity hz v).1)
    ((hr.mul (hu.clm_apply (contDiffAt_const (c := e₂)))).neg.congr_of_eventuallyEq hx)
    ((hr.mul (hu.clm_apply (contDiffAt_const (c := e₁)))).congr_of_eventuallyEq hy)
  have hd := (ha.fderiv_right (m := 1) (by decide)).differentiableAt (by decide)
  have he : dx (dy (dual v)) q = dy (dx (dual v)) q := by
    unfold dx dy
    rw [fderiv_clm_apply hd (differentiableAt_const _),
      fderiv_clm_apply hd (differentiableAt_const _)]
    simpa using (ha.isSymmSndFDerivAt (by simp)).eq (1,0) (0,1)
  have H : fderiv ℝ (dy (dual v)) q e₁ = fderiv ℝ (dx (dual v)) q e₂ := he
  rw [hy.fderiv_eq,hx.fderiv_eq,fderiv_neg,neg_apply] at H
  exact add_eq_zero_iff_eq_neg.mpr H

theorem sigma_harmonic (hq : q ∈ cylinder) (i : Fin 2) :
    dx (rho * dx (fun t => pair (sigma t) (axes i))) q +
      dy (rho * dy (fun t => pair (sigma t) (axes i))) q = 0 :=
  component_harmonic hq _

end AlternatingHeight.Heat.Radial
