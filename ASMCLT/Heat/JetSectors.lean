module

public import ASMCLT.Heat.JetQuarter

@[expose] public section

noncomputable section
/-! Joining two C¹ pieces across a straight seam via matching
derivative limits. The same result applies to the derivative. -/

open ASM.Paper Filter Set Metric
open scoped Topology

namespace AlternatingHeight.Heat.Radial

local notation "a₀" => ASM.Paper.alpha

def band : Set Plane := Ioo (0:ℝ) (2*a₀) ×ˢ Ioi (0:ℝ)
def gap : Set Plane := {q | q.1 ≠ a₀}
def before : Set Plane := {q | q.1 < a₀}
def after : Set Plane := {q | a₀ < q.1}

theorem band_open : IsOpen band := isOpen_Ioo.prod isOpen_Ioi
theorem before_open : IsOpen before := isOpen_lt continuous_fst continuous_const
theorem after_open : IsOpen after := isOpen_lt continuous_const continuous_fst

variable {p q : Plane}

theorem gap_neBot (p : Plane) : NeBot (𝓝[gap] p) := by
  by_cases hp : p ∈ gap
  · exact nhdsWithin_neBot_of_mem hp
  have h : p.1 = a₀ := not_ne_iff.mp hp
  have he : Tendsto (fun t : ℝ => (p.1+t,p.2)) (𝓝[>] 0) (𝓝 p) := by
    simpa using ((show Continuous (fun t : ℝ => (p.1+t,p.2)) by fun_prop).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
  have ht : Tendsto (fun t : ℝ => (p.1+t,p.2)) (𝓝[>] 0) (𝓝[gap] p) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨he,?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (show a₀ < p.1+t by rw [← h]; exact lt_add_of_pos_right _ ht).ne'
  exact ht.neBot

theorem gap_limit {Y : Type*} [TopologicalSpace Y] {f : Plane → Y} {y : Y}
    (hl : Tendsto f (𝓝[before] p) (𝓝 y)) (hr : Tendsto f (𝓝[after] p) (𝓝 y)) :
    Tendsto f (𝓝[gap] p) (𝓝 y) := by
  have he : gap = before ∪ after := by ext; exact ne_iff_lt_or_gt
  rw [he,nhdsWithin_union]
  exact hl.sup hr

theorem gap_continuous {Y : Type*} [MetricSpace Y] {f : Plane → Y}
    (h : ∀ q ∈ band, Tendsto f (𝓝[gap] q) (𝓝 (f q))) (hp : p ∈ band) : ContinuousAt f p := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have ht := eventually_nhdsWithin_iff.mp (Metric.tendsto_nhds.mp (h _ hp) _ (half_pos hε))
  filter_upwards [band_open.eventually_mem hp,ht.eventually_nhds] with q hq hh
  have := gap_neBot q
  have hu := (h _ hq).dist (tendsto_const_nhds (x := f p))
  exact lt_of_le_of_lt (le_of_tendsto hu
    ((eventually_nhdsWithin_iff.mpr hh).mono fun _ he => he.le)) (half_lt_self hε)

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : Plane → Y} {A : Plane →L[ℝ] Y}

private theorem seam_bound {ε : ℝ}
    (hc : ∀ u ∈ band, ContinuousAt f u)
    (hs : ∀ t ∈ Icc (0:ℝ) 1, q + t • (p-q) ∈ band)
    (hd : ∀ t ∈ Ico (0:ℝ) 1, DifferentiableAt ℝ f (q+t • (p-q)) ∧
        ‖fderiv ℝ f (q+t • (p-q)) - A‖ ≤ ε) :
    ‖f q - f p - A (q-p)‖ ≤ ε * ‖q-p‖ := by
  let z (t : ℝ) := q + t • (p-q)
  let g (t : ℝ) := f (z t) - A (z t)
  let g' (t : ℝ) := (fderiv ℝ f (z t) - A) (p-q)
  have hz (t) : HasDerivAt z (p-q) t := by
    simpa [z] using (((hasDerivAt_id' t).smul_const (p-q)).const_add q)
  have hg : ContinuousOn g (Icc 0 1) := by
    intro t ht
    have hv : ContinuousAt f (z t) := hc _ (hs _ ht)
    exact ((hv.comp (hz t).continuousAt).sub
      (A.continuous.continuousAt.comp (hz t).continuousAt)).continuousWithinAt
  have he (t) (ht : t ∈ Ico (0:ℝ) 1) : HasDerivWithinAt g (g' t) (Ici t) t := by
    have hv : DifferentiableAt ℝ f (z t) := (hd _ ht).1
    exact ((hv.hasFDerivAt.sub A.hasFDerivAt).comp_hasDerivAt t (hz t)).hasDerivWithinAt
  have hb (t) (ht : t ∈ Ico (0:ℝ) 1) : ‖g' t‖ ≤ ε * ‖p-q‖ :=
    (fderiv ℝ f (z t) - A).le_of_opNorm_le (hd _ ht).2 (p-q)
  have H := norm_image_sub_le_of_norm_deriv_right_le_segment hg he hb 1
    (right_mem_Icc.mpr zero_le_one)
  simp only [g,z,one_smul,add_sub_cancel,zero_smul,add_zero,sub_zero,mul_one] at H
  rw [norm_sub_rev,norm_sub_rev p q] at H
  rw [map_sub,show f q - f p - (A q-A p) = f q - A q - (f p - A p) by abel]
  exact H

theorem seam_deriv (hp : p ∈ band) (h0 : p.1 = a₀) (hc : ∀ u ∈ band, ContinuousAt f u)
    (hd : ∀ u ∈ band, u ∈ gap → DifferentiableAt ℝ f u)
    (h : Tendsto (fderiv ℝ f) (𝓝[gap] p) (𝓝 A)) : HasFDerivAt f A p := by
  rw [hasFDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨r,hr,hu⟩ := Metric.eventually_nhds_iff.mp ((band_open.eventually_mem hp).and
    (eventually_nhdsWithin_iff.mp (Metric.tendsto_nhds.mp h ε hε)))
  have ht : ∀ᶠ q in 𝓝 p, q ∈ gap → ‖f q - f p - A (q-p)‖ ≤ ε * ‖q-p‖ := by
    filter_upwards [ball_mem_nhds p hr] with q hq hreg
    have hb (t) (ht : t ∈ Icc (0:ℝ) 1) : dist (q+t • (p-q)) p < r := by
      rw [dist_eq_norm,show q+t • (p-q)-p = (1-t) • (q-p) by module,
        norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ht.2)]
      rw [mem_ball,dist_eq_norm] at hq
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ ht.1)) hq
    refine seam_bound hc (fun t h₁ => (hu (hb t h₁)).1) ?_
    intro t h₁
    obtain ⟨hp',hw⟩ := hu (hb t ⟨h₁.1,h₁.2.le⟩)
    have hv : q+t • (p-q) ∈ gap := by
      change q.1+t*(p.1-q.1) ≠ a₀
      rw [h0]
      exact sub_ne_zero.mp (by
        rw [show q.1+t*(a₀-q.1)-a₀ = (1-t)*(q.1-a₀) by ring]
        exact mul_ne_zero (sub_pos.mpr h₁.2).ne' (sub_ne_zero.mpr hreg))
    exact ⟨hd _ hp' hv,by rw [← dist_eq_norm]; exact (hw hv).le⟩
  filter_upwards [band_open.eventually_mem hp,ht.eventually_nhds] with q hq hh
  have := gap_neBot q
  have h₁ : ContinuousAt (fun z => ‖f z - f p - A (z-p)‖) q :=
    (((hc q hq).sub continuousAt_const).sub
      (A.continuous.continuousAt.comp (continuousAt_id.sub continuousAt_const))).norm
  have h₂ : ContinuousAt (fun z => ε * ‖z-p‖) q := by fun_prop
  exact le_of_tendsto_of_tendsto h₁.continuousWithinAt h₂.continuousWithinAt
    (eventually_nhdsWithin_iff.mpr hh)

theorem seam_C1 [CompleteSpace Y] (hc : ∀ u ∈ band, ContinuousAt f u)
    (hd : ∀ u ∈ band, u ∈ gap → AnalyticAt ℝ f u)
    (h : ∀ u ∈ band, u.1 = a₀ → ∃ A, Tendsto (fderiv ℝ f) (𝓝[gap] u) (𝓝 A))
    (hp : p ∈ band) : ContDiffAt ℝ 1 f p := by
  have he (u) (hu : u ∈ band) :
      HasFDerivAt f (fderiv ℝ f u) u ∧
      Tendsto (fderiv ℝ f) (𝓝[gap] u) (𝓝 (fderiv ℝ f u)) := by
    by_cases hx : u.1 = a₀
    · obtain ⟨A,hA⟩ := h u hu hx
      have ht := seam_deriv hu hx hc (fun _ hv hw => (hd _ hv hw).differentiableAt) hA
      rw [ht.fderiv]
      exact ⟨ht,hA⟩
    exact ⟨(hd _ hu hx).differentiableAt.hasFDerivAt,
      (hd _ hu hx).fderiv.continuousAt.continuousWithinAt⟩
  refine contDiffAt_one_iff.mpr ⟨fderiv ℝ f,band,band_open.mem_nhds hp,?_,fun u hu => (he u hu).1⟩
  exact fun _ hu => (gap_continuous (fun u h => (he u h).2) hu).continuousWithinAt

end AlternatingHeight.Heat.Radial

end

noncomputable section
/-! Reflection of first jets at the angular seam. -/

open ASM.Paper ASM.Paper.Calibration Filter Set
open scoped Topology

namespace AlternatingHeight.Heat.Radial
open Effective.Rigid.Jet

local notation "a₀" => ASM.Paper.alpha
local notation "e₁" => ((1,0) : Plane)
local notation "e₂" => ((0,1) : Plane)

def flip (q : Plane) : Plane := (2*a₀-q.1,q.2)

def ReflectionLaw (f : Plane → ℝ) (k c : ℝ) :=
  ∀ q ∈ band, q ∈ after → f q = c+k*f (flip q)

variable {p q : Plane} {f : Plane → ℝ} {a b k c : ℝ}

theorem flip_maps (hp : p ∈ band) (ha : p ∈ after) :
    flip p ∈ band ∧ flip p ∈ before := by
  change a₀ < p.1 at ha
  exact ⟨⟨⟨sub_pos.mpr hp.1.2,sub_lt_self _ hp.1.1⟩,hp.2⟩,show 2*a₀-p.1 < a₀ by linarith⟩

theorem flip_limit (h : p.1 = a₀) :
    Tendsto flip (𝓝[after] p) (𝓝[before] p) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · have he : flip p = p := Prod.ext (show 2*a₀-p.1 = p.1 by linarith) rfl
    simpa only [he] using ((show Continuous flip by unfold flip; fun_prop).tendsto p).mono_left
      (nhdsWithin_le_nhds (s := after))
  filter_upwards [self_mem_nhdsWithin] with q hq
  exact show 2*a₀-q.1 < a₀ by linarith [show a₀ < q.1 from hq]

theorem ReflectionLaw.value (h : ReflectionLaw f k c) (hp : p ∈ band) (hs : p.1 = a₀)
    (hl : Tendsto f (𝓝[before] p) (𝓝 a)) (ha : c+k*a = a) :
    Tendsto f (𝓝[gap] p) (𝓝 a) := by
  have ht := ((hl.comp (flip_limit hs)).const_mul k).const_add c
  rw [ha] at ht
  refine gap_limit hl (ht.congr' ?_)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (band_open.mem_nhds hp),self_mem_nhdsWithin] with q hq ha'
  exact (h _ hq ha').symm

theorem flip_d (q : Plane) :
    HasFDerivAt flip ((-ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) q :=
  (hasFDerivAt_fst.const_sub _).prodMk hasFDerivAt_snd

theorem ReflectionLaw.partials (h : ReflectionLaw f k c)
    (hd : ∀ q ∈ band, q ∈ gap → AnalyticAt ℝ f q) :
    ReflectionLaw (dx f) (-k) 0 ∧ ReflectionLaw (dy f) k 0 := by
  have he (q : Plane) (hq : q ∈ band) (ha : q ∈ after) :
      dx f q = 0 + -k * dx f (flip q) ∧ dy f q = 0 + k * dy f (flip q) := by
    obtain ⟨hw,hb⟩ := flip_maps hq ha
    have hv := (((hd _ hw (show (flip q).1 < a₀ from hb).ne).differentiableAt.hasFDerivAt.comp q
      (flip_d q)).const_mul k).const_add c
    have hi := hv.congr_of_eventuallyEq (f₁ := f) (by
      filter_upwards [band_open.mem_nhds hq,after_open.mem_nhds ha] with t ht ha'
      exact h _ ht ha')
    unfold dx dy
    rw [hi.fderiv]
    change k * fderiv ℝ f (flip q) (-(1:ℝ),0) = _ ∧
      k * fderiv ℝ f (flip q) (-(0:ℝ),1) = _
    rw [show (-(1:ℝ),0) = -e₁ by ext <;> simp,map_neg,neg_zero]
    constructor <;> ring
  exact ⟨fun q hq ha => (he q hq ha).1,fun q hq ha => (he q hq ha).2⟩

theorem form_limit {l : Filter Plane}
    (hx : Tendsto (dx f) l (𝓝 a)) (hy : Tendsto (dy f) l (𝓝 b)) :
    Tendsto (fderiv ℝ f) l (𝓝 (form a b)) := by
  refine ((hx.smul_const (ContinuousLinearMap.fst ℝ ℝ ℝ)).add
    (hy.smul_const (ContinuousLinearMap.snd ℝ ℝ ℝ))).congr' ?_
  filter_upwards with z
  exact (ContinuousLinearMap.ext (expand (fderiv ℝ f z))).symm

theorem ReflectionLaw.form (h : ReflectionLaw f k c)
    (hd : ∀ q ∈ band, q ∈ gap → AnalyticAt ℝ f q) (hp : p ∈ band) (hs : p.1 = a₀)
    (hx : Tendsto (dx f) (𝓝[before] p) (𝓝 a)) (hy : Tendsto (dy f) (𝓝[before] p) (𝓝 b))
    (ha : -k*a = a) (hb : k*b = b) :
    Tendsto (fderiv ℝ f) (𝓝[gap] p) (𝓝 (form a b)) :=
  form_limit ((h.partials hd).1.value hp hs hx (by rw [zero_add,ha]))
    ((h.partials hd).2.value hp hs hy (by rw [zero_add,hb]))

end AlternatingHeight.Heat.Radial

end

noncomputable section
open ASM.Paper ASM.Paper.Calibration ASM.Paper.Bethe ASM.Paper.Stationary ASM.Paper.Resolvent
open Filter Set
open scoped Topology
namespace AlternatingHeight.Heat.Radial
open Effective.Rigid.Jet

section
/-! The two slope coordinates around the joining angle α. -/

local notation "a₀" => ASM.Paper.alpha

def joinX (q : Plane) := slopeX q.swap

def joinY (q : Plane) :=
  if q.1 < a₀ then slopeY q.swap
  else if a₀ < q.1 then 1 - slopeY (flip q).swap else 1/2

def raised (q : Plane) : Plane := (q.2,a₀+q.1)

variable {p q : Plane}

theorem band_strip (hp : p ∈ band) (hb : p ∈ before) : p ∈ strip :=
  ⟨hp.2,(neg_neg_of_pos (show 0 < a₀ by unfold ASM.Paper.alpha; positivity)).trans hp.1.1,hb⟩

theorem joinX_analytic (hp : p ∈ band) : AnalyticAt ℝ joinX p := by
  have h : |p.1-a₀| < 2*a₀ := abs_lt.mpr
    ⟨by linarith [hp.1.1,hp.1.2],by linarith [hp.1.1,hp.1.2]⟩
  exact AnalyticAt.comp (g := fun q : Plane => filling q.1 q.2)
    (f := fun q : Plane => (q.2,q.1-a₀)) (x := p)
    (analytic_filling h) (analyticAt_snd.prod (analyticAt_fst.sub analyticAt_const))

theorem left_value (hb : q ∈ before) : joinY q = slopeY q.swap := ite_eq_left hb

theorem flip_value (ha : q ∈ after) : joinY q = 1 - slopeY (flip q).swap := by
  have h : a₀ < q.1 := ha
  simp only [joinY,ite_eq_right h.not_gt,ite_eq_left h]

theorem seam_value (he : q.1 = a₀) : joinY q = 1/2 := by simp [joinY,he]

theorem joinY_law : ReflectionLaw joinY (-1) 1 := by
  intro q hq ha
  rw [flip_value ha,left_value (flip_maps hq ha).2]
  ring

theorem joinY_left (hp : p ∈ band) (hb : p ∈ before) : AnalyticAt ℝ joinY p := by
  have h := (slope_analytic (p := p.swap) (abs_lt.mpr (band_strip hp hb).2)).2
  exact (h.comp (f := Prod.swap) (analyticAt_snd.prod analyticAt_fst)).congr
    (mem_of_superset (before_open.mem_nhds hb) fun _ ht => (left_value ht).symm)

theorem joinY_analytic (p : Plane) (hp : p ∈ band) (hg : p ∈ gap) :
    AnalyticAt ℝ joinY p := by
  rcases lt_or_gt_of_ne (show p.1 ≠ a₀ from hg) with hb|ha
  · exact joinY_left hp hb
  obtain ⟨hq,hq'⟩ := flip_maps hp ha
  have ht : AnalyticAt ℝ flip p := (analyticAt_const.sub analyticAt_fst).prod analyticAt_snd
  have h : AnalyticAt ℝ (fun q => 1 + -1*joinY (flip q)) p :=
    analyticAt_const.add (analyticAt_const.mul ((joinY_left hq hq').comp ht))
  apply h.congr
  filter_upwards [band_open.mem_nhds hp,after_open.mem_nhds ha] with z hz hz'
  exact (joinY_law _ hz hz').symm

theorem raised_limit (hs : p.1 = a₀) :
    Tendsto raised (𝓝[before] p) (𝓝 p.2 ×ˢ 𝓝[<] (2*a₀)) := by
  have h : Tendsto id (𝓝[before] p) (𝓝 p) := tendsto_id.mono_left nhdsWithin_le_nhds
  refine h.snd_nhds.prodMk (tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩)
  · simpa only [hs,two_mul,id] using h.fst_nhds.const_add a₀
  filter_upwards [self_mem_nhdsWithin] with q hq
  exact show a₀+q.1 < 2*a₀ by linarith [show q.1 < a₀ from hq]

theorem joinY_value_limit (hp : p ∈ band) (hs : p.1 = a₀) :
    Tendsto joinY (𝓝[before] p) (𝓝 (1/2)) := by
  have ht := raised_limit hs
  have hw : 0 < p.2 := hp.2
  apply tendsto_order.mpr
  constructor
  · intro x hx
    filter_upwards [(tendsto_snd.comp ht).eventually (terminal_fill (half_pos hw) hx),
      (tendsto_fst.comp ht).eventually (lt_mem_nhds (half_lt_self hw)),
      mem_nhdsWithin_of_mem_nhds (band_open.mem_nhds hp),self_mem_nhdsWithin] with q h₁ h₂ hq hq'
    have ha : a₀+q.1 ∈ Ico 0 (2*a₀) := (angles (p := q.swap) (band_strip hq hq')).2
    have he : filling q.2 (-(a₀+q.1)) = slopeY q.swap := by
      rw [filling_even _ (v := a₀+q.1) (by rw [abs_of_nonneg ha.1]; exact ha.2),add_comm]
      rfl
    rw [left_value hq',← he]
    exact lt_trans h₁ (fill_width_increasing ha (half_pos hw).le (show 0 ≤ q.2 from
      (show 0 < q.2 from hq.2).le) h₂)
  intro x hx
  filter_upwards [mem_nhdsWithin_of_mem_nhds (band_open.mem_nhds hp),self_mem_nhdsWithin] with q hq hq'
  rw [left_value hq']
  exact (slope_low (band_strip hq hq')).2.trans hx

theorem joinY_continuous (p : Plane) (hp : p ∈ band) : ContinuousAt joinY p := by
  refine gap_continuous ?_ hp
  intro q hq
  by_cases he : q.1 = a₀
  · rw [seam_value he]
    exact joinY_law.value hq he (joinY_value_limit hq he) (by norm_num)
  exact (joinY_analytic q hq he).continuousAt.continuousWithinAt
end

section
/-! The seam Jacobian is invertible by the strict signs of the two
nonvanishing endpoint projections. -/

local notation "a₀" => ASM.Paper.alpha
variable {p q : Plane}

def amp (q : Plane) := 2 * charge q.2
def er (q : Plane) := (endpoint q.1 q.2).re
def ei (q : Plane) := (endpoint q.1 q.2).im

theorem amp_analytic (q : Plane) : AnalyticAt ℝ amp q :=
  analyticAt_const.mul ((analytic_charge _).comp analyticAt_snd)

theorem amp_pos (hp : p ∈ band) : 0 < amp p :=
  mul_pos two_pos (charge_pos (show 0 < p.2 from hp.2).le)

theorem partial_swap {f g : Plane → ℝ} (hf : DifferentiableAt ℝ f q.swap)
    (he : g =ᶠ[𝓝 q] f ∘ Prod.swap) :
    dx g q = dTheta f q.swap ∧ dy g q = dB f q.swap := by
  have hd : HasFDerivAt Prod.swap ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod
      (ContinuousLinearMap.fst ℝ ℝ ℝ)) q :=
    hasFDerivAt_snd.prodMk hasFDerivAt_fst
  rw [dx,dy,he.fderiv_eq,(hf.hasFDerivAt.comp q hd).fderiv,dTheta_eq_fderiv hf,dB_eq_fderiv hf]
  exact ⟨rfl,rfl⟩

theorem joinX_seam (hp : p ∈ band) (hs : p.1 = a₀) :
    dx joinX p = 0 ∧ 0 < dy joinX p := by
  have ha : 0 < a₀ := by unfold ASM.Paper.alpha; positivity
  have ht : |p.1-a₀| < 2*a₀ := by rw [hs,sub_self,abs_zero]; positivity
  have hf : AnalyticAt ℝ slopeX p.swap :=
    AnalyticAt.comp (g := fun q : Plane => filling q.1 q.2)
      (f := fun q : Plane => (q.1,q.2-a₀)) (x := p.swap)
      (analytic_filling ht) (analyticAt_fst.prod (analyticAt_snd.sub analyticAt_const))
  obtain ⟨hx,hy⟩ := partial_swap (g := joinX) hf.differentiableAt (EventuallyEq.rfl)
  obtain ⟨he,he'⟩ := rowX (B := p.2) ht
  obtain ⟨ha',hb⟩ := Tension.Sea.low (B := p.2) hp.2
  rw [hx,hy,show p.swap = (p.2,p.1) from rfl,he,he',hs,sub_self,hb,mul_zero,neg_zero]
  exact ⟨rfl,mul_pos (amp_pos hp) ha'⟩

theorem joinY_row (hq : q ∈ band) (hb : q ∈ before) :
    dx joinY q = amp q * ei (raised q) ∧ dy joinY q = amp q * er (raised q) := by
  have hs : parameterStrip q.swap := band_strip hq hb
  have hf := (slope_analytic (abs_lt.mpr hs.2)).2.differentiableAt
  have he : joinY =ᶠ[𝓝 q] slopeY ∘ Prod.swap :=
    mem_of_superset (before_open.mem_nhds hb) fun _ h => left_value h
  have hp := partial_swap hf he
  have hd := (slope_rows hs).2.2
  exact ⟨hp.1.trans hd.2,hp.2.trans hd.1⟩

theorem joinY_boundary (hp : p ∈ band) (hs : p.1 = a₀) :
    ∃ a : ℝ, 0 < a ∧ Tendsto (fderiv ℝ joinY) (𝓝[gap] p) (𝓝 (form a 0)) := by
  obtain ⟨d,hd,ht⟩ := Tension.Sea.high_im (B := p.2) hp.2
  have hr := Tension.Sea.high_re (B := p.2) hp.2
  have hv := raised_limit hs
  have ha := (amp_analytic p).continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (s := before))
  refine ⟨_,mul_pos (amp_pos hp) hd,joinY_law.form joinY_analytic hp hs ?_ ?_
    (by ring) (by ring)⟩
  · refine (ha.mul (ht.comp hv)).congr' ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds (band_open.mem_nhds hp),
      self_mem_nhdsWithin] with q hq hb
    exact (joinY_row hq hb).1.symm
  have hw := ha.mul (hr.comp hv)
  rw [mul_zero] at hw
  refine hw.congr' ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds (band_open.mem_nhds hp),
    self_mem_nhdsWithin] with q hq hb
  exact (joinY_row hq hb).2.symm

theorem joinY_C1 (hp : p ∈ band) : ContDiffAt ℝ 1 joinY p := by
  apply seam_C1 joinY_continuous joinY_analytic _ hp
  intro q hq hs
  obtain ⟨a,_,ha⟩ := joinY_boundary hq hs
  exact ⟨_,ha⟩

theorem joinY_seam (hp : p ∈ band) (hs : p.1 = a₀) :
    0 < dx joinY p ∧ dy joinY p = 0 := by
  obtain ⟨a,ha,he⟩ := joinY_boundary hp hs
  have hd := seam_deriv hp hs joinY_continuous
    (fun q hq hb => (joinY_analytic q hq hb).differentiableAt) he
  simpa [dx,dy,hd.fderiv,form_apply] using ha
end

end AlternatingHeight.Heat.Radial

end

noncomputable section
/-! Second derivatives of the crossing slope coordinate. The angular
reflection changes its sign, so both pure second derivatives must
vanish on the seam. -/

open ASM.Paper ASM.Paper.Calibration ASM.Paper.Bethe ASM.Paper.Resolvent
open Filter Set
open scoped Topology

namespace AlternatingHeight.Heat.Radial
open Effective.Rigid.Jet

local notation "a₀" => ASM.Paper.alpha
local notation "L" B:max => (𝓝 B ×ˢ 𝓝[<] (2*a₀) : Filter Plane)

def Terminal : Prop := ∀ B : ℝ, 0 < B → ∃ a b : ℝ,
  Tendsto (dx er) (L B) (𝓝 0) ∧ Tendsto (dy er) (L B) (𝓝 a) ∧
  Tendsto (dx ei) (L B) (𝓝 b) ∧ Tendsto (dy ei) (L B) (𝓝 0)

variable {p q : Plane} {g : Plane → ℝ}

theorem amp_dx (q : Plane) : dx amp q = 0 := by
  have h := (((analytic_charge q.2).differentiableAt.hasFDerivAt.comp q
    (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ))).const_mul 2)
  rw [dx, show fderiv ℝ amp q = _ from h.fderiv]
  simp

theorem amp_raised (hq : q ∈ band) (hb : q ∈ before) (U : ℂ →L[ℝ] ℝ)
    (he : ∀ z ∈ band, z ∈ before → g z = amp z * Tension.Sea.Angular.E U (raised z)) :
    dx g q = amp q * dy (Tension.Sea.Angular.E U) (raised q) ∧
    dy g q = dy amp q * Tension.Sea.Angular.E U (raised q) +
      amp q * dx (Tension.Sea.Angular.E U) (raised q) := by
  have hs : HasFDerivAt raised ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod
      (ContinuousLinearMap.fst ℝ ℝ ℝ)) q :=
    hasFDerivAt_snd.prodMk (hasFDerivAt_fst.const_add _)
  have ht : (raised q).2 ∈ Ico 0 (2*a₀) := (angles (p := q.swap) (band_strip hq hb)).2
  have h := Tension.Sea.Angular.analytic U (p := raised q)
    (by rw [abs_of_nonneg ht.1]; exact ht.2)
  have hd := (amp_analytic q).differentiableAt.hasFDerivAt.mul
    (h.differentiableAt.hasFDerivAt.comp q hs)
  have hm := hd.congr_of_eventuallyEq (f₁ := g) (by
    filter_upwards [band_open.mem_nhds hq,before_open.mem_nhds hb] with z hz hz'
    exact he z hz hz')
  unfold dx dy
  rw [hm.fderiv]
  have hv : fderiv ℝ amp q (1,0) = 0 := amp_dx _
  simp [hv]
  ring

theorem joinY_second (h : Terminal) (hp : p ∈ band) (hs : p.1 = a₀) :
    ∃ c d : ℝ, Tendsto (dx (dx joinY)) (𝓝[before] p) (𝓝 0) ∧
    Tendsto (dy (dx joinY)) (𝓝[before] p) (𝓝 c) ∧
    Tendsto (dx (dy joinY)) (𝓝[before] p) (𝓝 d) ∧
    Tendsto (dy (dy joinY)) (𝓝[before] p) (𝓝 0) := by
  have hr := Tension.Sea.high_re (B := p.2) hp.2
  obtain ⟨r,_,hi⟩ := Tension.Sea.high_im (B := p.2) hp.2
  obtain ⟨a,b,hx,hy,hu,hv⟩ := h p.2 hp.2
  have hf := raised_limit hs
  have ha := (amp_analytic p).continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (s := before))
  have hd : Tendsto (dy amp) (𝓝[before] p) (𝓝 (dy amp p)) :=
    (((ContinuousLinearMap.apply ℝ ℝ ((0,1) : Plane)).analyticAt _).comp
      (amp_analytic p).fderiv).continuousAt.continuousWithinAt
  have h₁ := ha.mul (hv.comp hf)
  have h₂ := (hd.mul (hi.comp hf)).add (ha.mul (hu.comp hf))
  have h₃ := ha.mul (hy.comp hf)
  have h₄ := (hd.mul (hr.comp hf)).add (ha.mul (hx.comp hf))
  rw [mul_zero] at h₁
  rw [mul_zero,mul_zero,zero_add] at h₄
  have hx' (z : Plane) (hz : z ∈ band) (hb : z ∈ before) :=
    amp_raised (g := dx joinY) hz hb Complex.imCLM (fun _ hq hq' => (joinY_row hq hq').1)
  have hy' (z : Plane) (hz : z ∈ band) (hb : z ∈ before) :=
    amp_raised (g := dy joinY) hz hb Complex.reCLM (fun _ hq hq' => (joinY_row hq hq').2)
  refine ⟨_,_,h₁.congr' ?_,h₂.congr' ?_,h₃.congr' ?_,h₄.congr' ?_⟩
  all_goals
    filter_upwards [mem_nhdsWithin_of_mem_nhds (band_open.mem_nhds hp),
      self_mem_nhdsWithin] with z hz hb
  · exact (hx' z hz hb).1.symm
  · exact (hx' z hz hb).2.symm
  · exact (hy' z hz hb).1.symm
  · exact (hy' z hz hb).2.symm

variable {p : Plane}

theorem c2_of_partials {u : Plane → ℝ} (hd : ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ u q)
    (hx : ContDiffAt ℝ 1 (dx u) p) (hy : ContDiffAt ℝ 1 (dy u) p) :
    ContDiffAt ℝ 2 u p := by
  refine (contDiffAt_succ_iff_hasFDerivAt (n := 1)).mpr ⟨fderiv ℝ u,?_,?_⟩
  · exact ⟨_,hd,fun _ h => h.hasFDerivAt⟩
  have he : fderiv ℝ u = fun q => form (dx u q) (dy u q) :=
    funext fun q => ContinuousLinearMap.ext (expand (fderiv ℝ u q))
  rw [he]
  exact (hx.smul contDiffAt_const).add (hy.smul contDiffAt_const)

theorem joinY_C2 (h : Terminal) (hp : p ∈ band) : ContDiffAt ℝ 2 joinY p := by
  have hc (q) (hq : q ∈ band) := ((joinY_C1 hq).fderiv_right (m := 0) (by simp)).continuousAt
  have ha (v : Plane) (q) (hq : q ∈ band) (hg : q ∈ gap) :=
    ((ContinuousLinearMap.apply ℝ ℝ v).analyticAt _).comp (joinY_analytic q hq hg).fderiv
  obtain ⟨hx,hy⟩ := joinY_law.partials joinY_analytic
  refine c2_of_partials ?_ ?_ ?_
  · filter_upwards [band_open.mem_nhds hp] with q hq
    exact (joinY_C1 hq).differentiableAt one_ne_zero
  · refine seam_C1 (fun q hq => (hc q hq).clm_apply continuousAt_const) (ha (1,0)) ?_ hp
    intro q hq hs
    obtain ⟨c,_,hu,hv,_,_⟩ := joinY_second h hq hs
    exact ⟨_,hx.form (ha (1,0)) hq hs hu hv (by ring) (by ring)⟩
  · refine seam_C1 (fun q hq => (hc q hq).clm_apply continuousAt_const) (ha (0,1)) ?_ hp
    intro q hq hs
    obtain ⟨_,d,_,_,hu,hv⟩ := joinY_second h hq hs
    exact ⟨_,hy.form (ha (0,1)) hq hs hu hv (by ring) (by ring)⟩

end AlternatingHeight.Heat.Radial

end

noncomputable section
/-! Rotational continuation of the slope coordinates to all angular
arguments. A quarter turn of the slope square advances the angle by 2α. -/

open ASM.Paper ASM.Paper.Stationary ASM.Paper.Surface ASM.Paper.Bethe
open Filter Set
open scoped Topology

namespace AlternatingHeight.Heat.Radial
open Effective.Rigid.Jet

local notation "a₀" => ASM.Paper.alpha

def spin : Equiv.Perm Plane where
  toFun p := (p.2,1-p.1)
  invFun p := (1-p.2,p.1)
  left_inv _ := by simp
  right_inv _ := by simp

def advance (q : Plane) : Plane := q+(2*a₀,0)

def sector (q : Plane) : ℤ := ⌊q.1/(2*a₀)⌋
def phase (q : Plane) : Plane := (q.1-sector q*(2*a₀),q.2)

def sigma (q : Plane) : Plane :=
  (spin ^ sector q) (joinX (phase q),joinY (phase q))

variable {q : Plane}

theorem pa : 0 < a₀ := by unfold ASM.Paper.alpha; positivity

theorem sector_next (q : Plane) : sector (advance q) = sector q + 1 := by
  have h : (advance q).1/(2*a₀) = q.1/(2*a₀)+1 := by
    change (q.1+2*a₀)/(2*a₀) = _
    rw [add_div,div_self (mul_pos two_pos pa).ne']
  rw [sector,h,Int.floor_add_one]
  rfl

theorem sigma_next (q : Plane) : sigma (advance q) = spin (sigma q) := by
  have h : phase (advance q) = phase q := by
    unfold phase
    rw [sector_next]
    simp [advance]
    ring
  rw [sigma,h,sector_next,add_comm,zpow_add,zpow_one]
  rfl

theorem sigma_period (q : Plane) : sigma (q+(8*a₀,0)) = sigma q := by
  rw [show q+(8*a₀,0) = advance (advance (advance (advance q))) by
    ext <;> simp [advance]; ring]
  simp [sigma_next,spin]

theorem sigma_first (h : q.1 ∈ Ico 0 (2*a₀)) : sigma q = (joinX q,joinY q) := by
  have hp := mul_pos two_pos pa
  have hs : sector q = 0 :=
    Int.floor_eq_zero_iff.mpr ⟨div_nonneg h.1 hp.le,(div_lt_one hp).mpr h.2⟩
  simp [sigma,hs,phase]

theorem sigma_band (h : q ∈ band) : sigma q = (joinX q,joinY q) :=
  sigma_first (Ioo_subset_Ico_self h.1)

theorem sigma_strip (h : q ∈ strip) : sigma q = slopes q.swap := by
  obtain ⟨hb,h₁,h₂⟩ := (show 0 < q.2 ∧ -a₀ < q.1 ∧ q.1 < a₀ from h)
  by_cases ht : 0 ≤ q.1
  · rw [sigma_first ⟨ht,by linarith [pa]⟩,left_value h₂]
    rfl
  apply spin.injective
  have ha : advance q ∈ after := show a₀ < q.1+2*a₀ by linarith
  have hf : flip (advance q) = (-q.1,q.2) := by ext <;> simp [flip,advance]
  rw [← sigma_next,sigma_first ⟨by change 0 ≤ q.1+2*a₀; linarith [pa],
    by change q.1+2*a₀ < 2*a₀; linarith⟩,flip_value ha,hf]
  have he : slopeY (q.2,-q.1) = slopeX q.swap :=
    congrArg Prod.snd (reflect_slopes (B := q.2) (abs_lt.mpr ⟨h₁,h₂⟩)).1
  rw [show (-q.1,q.2).swap = (q.2,-q.1) from rfl,he]
  change (filling (q.2+0) ((q.1+2*a₀)-a₀),_) = (filling q.2 (q.1+a₀),_)
  rw [add_zero,show q.1+2*a₀-a₀ = q.1+a₀ by ring]
  rfl

theorem sweep {P : Plane → Prop} (h₁ : ∀ q ∈ strip, P q)
    (h₂ : ∀ q ∈ band, q.1 = a₀ → P q)
    (hs : ∀ q ∈ cylinder, P q ↔ P (advance q)) (hq : q ∈ cylinder) : P q := by
  let z (k : ℤ) : Plane := (q.1+k*(2*a₀),q.2)
  have ha (k : ℤ) : P (z k) ↔ P (z (k+1)) := by
    rw [show z (k+1) = advance (z k) by ext <;> simp [z,advance]; ring]
    exact hs _ hq
  have ht (k : ℤ) : P q ↔ P (z k) := by
    induction k using Int.induction_on with
    | zero => simp [z]
    | succ i ih => exact ih.trans (ha _)
    | pred i ih =>
      have hb := (ha (-(i:ℤ)-1)).symm
      rw [sub_add_cancel] at hb
      exact ih.trans hb
  let k := ⌊(a₀-q.1)/(2*a₀)⌋
  have hb := mul_pos two_pos pa
  have hl : k*(2*a₀) ≤ a₀-q.1 := (le_div_iff₀ hb).mp (Int.floor_le _)
  have hr : a₀-q.1 < (k+1 : ℝ)*(2*a₀) := (div_lt_iff₀ hb).mp (Int.lt_floor_add_one _)
  have hw : -a₀ < (z k).1 ∧ (z k).1 ≤ a₀ := by
    simp only [z]
    rw [add_mul,one_mul] at hr
    constructor <;> linarith
  apply (ht k).mpr
  rcases hw.2.eq_or_lt with he|he
  · exact h₂ _ ⟨⟨by rw [he]; exact pa,by rw [he]; linarith [pa]⟩,hq⟩ he
  exact h₁ _ ⟨hq,hw.1,he⟩

end AlternatingHeight.Heat.Radial
