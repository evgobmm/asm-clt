module

public import ASMCLT.Supremum
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Analysis.SpecialFunctions.PolarCoord

@[expose] public section

noncomputable section
/-! Smooth compactly supported variations of the maximizing height. -/

open ASM.Paper ASM.Paper.Surface ASM.Paper.Stationary
open Filter Set MeasureTheory Real
open scoped Topology

namespace AlternatingHeight

theorem compact_depth {K : Set Plane} (hk : IsCompact K) (hl : K ⊆ liquid) :
    ∃ d : ℝ, 0 < d ∧ ∀ z ∈ K, regular z → d ≤ depth (grad candidate z) := by
  obtain ⟨b,hb,h⟩ := compact_width hk hl
  obtain ⟨c,C,hc,_,he⟩ := depth_comparison
  refine ⟨c * min b 1,mul_pos hc (lt_min hb one_pos),fun z hz hr => ?_⟩
  have hq := hr.2.2.2.1
  have hp := (liquid_spec hq).1
  have hs : depth (slopes (liquidParameter (fold z))) = depth (grad candidate z) := by
    rw [← hr.2.2.2.2.1]
    exact box_depth (fold_box (q := grad candidate z)
      ⟨Ioo_subset_Icc_self hr.2.1.1,Ioo_subset_Icc_self hr.2.1.2⟩).1
  rw [← hs]
  exact (mul_le_mul_of_nonneg_left (min_le_min (h _ hz hq) le_rfl) hc.le).trans (he _ hp).1

theorem depth_shift {p v : Plane} (hp : 0 < depth p) (hv : 2 * ‖v‖ ≤ depth p) :
    p+v ∈ square ∧ depth p ≤ 2*depth (p+v) := by
  have hd : (depth p ≤ p.1 ∧ depth p ≤ 1-p.1) ∧ (depth p ≤ p.2 ∧ depth p ≤ 1-p.2) := by
    simpa only [depth,fold,le_min_iff] using (le_refl (depth p))
  have hx := abs_le.mp (show |v.1| ≤ ‖v‖ from norm_fst_le v)
  have hy := abs_le.mp (show |v.2| ≤ ‖v‖ from norm_snd_le v)
  constructor
  · simp only [square,mem_prod,mem_Icc,Prod.fst_add,Prod.snd_add]
    exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩
  · apply (div_le_iff₀' (by norm_num : (0:ℝ)<2)).mp
    change depth p/2 ≤ min (min (p.1+v.1) (1-(p.1+v.1))) (min (p.2+v.2) (1-(p.2+v.2)))
    simp only [le_min_iff]
    exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩

theorem model_near {z : Plane} (hz : z ∈ liquid) : modelHeight =ᶠ[𝓝 z] candidate :=
  (eventually_mem_set.mpr (square_nhds hz.1)).mono fun _ hx => model_value hx

end AlternatingHeight

end

noncomputable section
/-! A local remainder whose integral gives the symmetric change of entropy. -/

open ASM.Paper ASM.Paper.Surface ASM.Paper.Stationary
open Set Filter MeasureTheory Real
open scoped Topology

namespace AlternatingHeight

def scaledGap (p v : Plane) (t : ℝ) := 2 * gap p (p + t • v) / t^2

theorem scaled_limit {p : Plane} (hp : ContDiffAt ℝ 2 entropy p) (v : Plane) :
    Tendsto (scaledGap p v) (𝓝[≠] 0) (𝓝 (energyAt p v)) := by
  have hc : ContinuousAt (fun q => energyAt q v) p :=
    ((((hp.fderiv_right (m := 1) (by decide)).continuousAt_fderiv (by decide)).clm_apply
      continuousAt_const).clm_apply continuousAt_const).neg
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ,hδ,h⟩ := Metric.eventually_nhds_iff.mp
    ((hp.eventually (by simp)).and (Metric.continuousAt_iff'.mp hc ε hε))
  have ht : Tendsto (fun t : ℝ => t • v) (𝓝[≠] 0) (𝓝 0) := by
    simpa using ((tendsto_id.mono_left nhdsWithin_le_nhds :
      Tendsto id (𝓝[≠] (0:ℝ)) (𝓝 0)).smul_const v)
  filter_upwards [self_mem_nhdsWithin,ht.eventually (Metric.ball_mem_nhds _ hδ)] with t hn hm
  have hs (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
      dist (p+s • (p+t • v-p)) p < δ := by
    rw [dist_eq_norm,add_sub_cancel_left,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg hs.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans_lt (by
      simpa [Metric.mem_ball,dist_zero_right] using hm)
  obtain ⟨s,hs',e⟩ := gap_taylor (p := p) (q := p+t • v) fun s hs' => (h (hs s hs')).1
  have eq : scaledGap p v t = energyAt (p+s • (p+t • v-p)) v := by
    have ht' : t ≠ 0 := hn
    rw [scaledGap,e]
    simp only [add_sub_cancel_left,energyAt,map_smul,smul_apply,smul_eq_mul]
    field_simp
  rw [eq]
  exact (h (hs s (Ioo_subset_Icc_self hs'))).2

theorem scaled_bound {p v : Plane} {A d t : ℝ} (ha : 0 < A) (hd : 0 < d)
    (hp : ErrorBounds A p) (hm : d ≤ depth p) (hs : 2*‖t • v‖ ≤ depth p) :
    ‖scaledGap p v t‖ ≤ (8*A/d)*‖v‖^2 := by
  by_cases ht : t = 0
  · simp [scaledGap,ht]; positivity
  obtain ⟨hq,h⟩ := depth_shift (hd.trans_le hm) hs
  obtain ⟨hl,hu⟩ := hp.2 _ hq
  have h₁ := hu h
  have hg := nonneg_of_mul_nonneg_right
    ((mul_nonneg (hd.le.trans hm) (sq_nonneg _)).trans hl) (by positivity : 0 < 8*A)
  rw [add_sub_cancel_left,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs] at h₁
  rw [Real.norm_eq_abs,scaledGap,abs_of_nonneg (div_nonneg
    (mul_nonneg (by norm_num) hg) (sq_nonneg _)),div_le_iff₀ (sq_pos_of_ne_zero ht)]
  field_simp
  nlinarith only [h₁,mul_le_mul_of_nonneg_right hm hg]

end AlternatingHeight

end

noncomputable section
/-! A global bound on slope deviations for arbitrary valid profiles. -/

open ASM.Paper ASM.Paper.Surface ASM.Paper.Stationary
open Set Filter Real MeasureTheory

namespace AlternatingHeight

theorem depth_margin :
    ∃ b : ℝ, 0 < b ∧ ∀ z : Plane, regular z → b * margin z ≤ depth (grad candidate z) := by
  obtain ⟨b,B,hb,_,h⟩ := depth_comparison
  refine ⟨b,hb,fun z hz => ?_⟩
  have hq := hz.2.2.2.1
  have he : depth (slopes (liquidParameter (fold z))) = depth (grad candidate z) := by
    rw [← hz.2.2.2.2.1]
    exact box_depth (fold_box (q := grad candidate z)
      ⟨Ioo_subset_Icc_self hz.2.1.1,Ioo_subset_Icc_self hz.2.1.2⟩).1
  rw [←he]
  have hp := (liquid_spec hq).1
  apply le_trans _ (h _ hp).1
  apply mul_le_mul_of_nonneg_left _ hb.le
  change √(-arcticPolynomial (fold z)) ≤ _
  apply le_min
  · exact sqrt_le_iff.mpr ⟨hp.1.le,by
      linarith [Boundary.radial_bound hq,sq_nonneg (liquidParameter (fold z)).1]⟩
  · rw [arcticPolynomial_coordinates]
    exact sqrt_le_iff.mpr ⟨zero_le_one,by nlinarith [sq_nonneg (X (fold z)),sq_nonneg (Y (fold z))]⟩

end AlternatingHeight

end

noncomputable section
/-! Localize the barrier estimate away from the four contacts. -/

open ASM.Paper ASM.Paper.Surface ASM.Paper.Stationary
open Set Filter
open scoped Topology

namespace AlternatingHeight

theorem open_liquid : IsOpen liquid := by
  have hc : Continuous (fun p => arctic (fold p)) := by unfold arctic fold; fun_prop
  exact (isOpen_Ioo.prod isOpen_Ioo).inter (isOpen_lt hc continuous_const)

end AlternatingHeight

end

noncomputable section
/-! Uniformly bounded cost of removing a neighborhood of the contacts. -/

open ASM.Paper ASM.Paper.Surface
open Set Filter MeasureTheory Metric
open scoped Topology NNReal

namespace AlternatingHeight

def Lip (f : Plane → ℝ) := ∃ C, LipschitzWith C f

theorem Lip.continuous {f : Plane → ℝ} (h : Lip f) : Continuous f :=
  h.choose_spec.continuous

theorem Lip.add {f g : Plane → ℝ} (h : Lip f) (k : Lip g) : Lip (f+g) :=
  ⟨_,h.choose_spec.add k.choose_spec⟩

theorem Lip.ae {f : Plane → ℝ} (h : Lip f) : ∀ᵐ z, DifferentiableAt ℝ f z :=
  differentiable_ae h.choose_spec

theorem lip_scale {f : Plane → ℝ} {C : ℝ≥0} (h : LipschitzWith C f) (r : ℝ) :
    LipschitzWith (‖r‖₊ * C) (r • f) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [Pi.smul_apply,dist_eq_norm,←smul_sub,norm_smul,NNReal.coe_mul,
    coe_nnnorm,mul_assoc]
  exact mul_le_mul_of_nonneg_left (by simpa [dist_eq_norm] using h.dist_le_mul x y)
    (norm_nonneg _)

theorem Lip.smul {f : Plane → ℝ} (h : Lip f) (r : ℝ) : Lip (r • f) :=
  ⟨_,lip_scale h.choose_spec _⟩

theorem grad_le {f : Plane → ℝ} {C : ℝ≥0} (h : LipschitzWith C f) (x : Plane) :
    ‖grad f x‖ ≤ (C : ℝ) := by
  have hb := (fderiv ℝ f x).le_of_opNorm_le (norm_fderiv_le_of_lipschitz ℝ h)
  exact max_le (by simpa [grad] using! hb (1,0)) (by simpa [grad] using! hb (0,1))

theorem grad_measurable (f : Plane → ℝ) : Measurable (grad f) :=
  (measurable_fderiv_apply_const ℝ f (1,0)).prodMk
    (measurable_fderiv_apply_const ℝ f (0,1))

theorem Lip.integrable {f : Plane → ℝ} (h : Lip f) {s : Set Plane} (hs : volume s ≠ ⊤) :
    IntegrableOn (fun z => ‖grad f z‖^2) s := by
  obtain ⟨C,hc⟩ := h
  apply (integrableOn_const (C := (C:ℝ)^2) hs).mono'
    ((grad_measurable f).norm.pow_const 2).aestronglyMeasurable
  filter_upwards with z
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (grad_le hc z) _

end AlternatingHeight

end

noncomputable section
/-! Mollification of compactly supported Lipschitz functions. -/

open MeasureTheory Set Filter Metric ContinuousLinearMap
open scoped Topology ContDiff Convolution NNReal

namespace AlternatingHeight

def smooth (φ : ContDiffBump (0 : Plane)) (u : Plane → ℝ) :=
  φ.normed volume ⋆[lsmul ℝ ℝ,volume] u

theorem smooth_deriv {u : Plane → ℝ} {C : ℝ≥0} (hu : LipschitzWith C u)
    (φ : ContDiffBump (0 : Plane)) (x : Plane) :
    fderiv ℝ (smooth φ u) x =
      (φ.normed volume ⋆[lsmul ℝ ℝ,volume] fderiv ℝ u) x ∧
    ‖fderiv ℝ (smooth φ u) x‖ ≤ C := by
  let F (z y : Plane) := φ.normed volume y • u (z-y)
  let G (y : Plane) := φ.normed volume y • fderiv ℝ u (x-y)
  have hφ := φ.continuous_normed (μ := volume)
  have hc := hu.continuous
  have he := hasFDerivAt_integral_of_dominated_loc_of_lip (μ := volume) (𝕜 := ℝ)
    (x₀ := x) (F := F) (F' := G) (bound := fun y => φ.normed volume y * C)
    univ_mem (Eventually.of_forall fun z => (show Continuous (F z) by unfold F; fun_prop).aestronglyMeasurable)
    (φ.hasCompactSupport_normed.convolutionExists_left (lsmul ℝ ℝ)
      hφ hc.locallyIntegrable x)
    ((hφ.measurable.smul ((measurable_fderiv ℝ u).comp
      (measurable_const.sub measurable_id))).aestronglyMeasurable)
    (by
      filter_upwards with y
      apply LipschitzWith.lipschitzOnWith
      apply LipschitzWith.of_dist_le_mul
      intro a b
      unfold F
      rw [Real.coe_nnabs,abs_of_nonneg (mul_nonneg (φ.nonneg_normed y) C.coe_nonneg),
        dist_eq_norm,←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg (φ.nonneg_normed _),
        mul_assoc,←dist_eq_norm]
      exact mul_le_mul_of_nonneg_left (by simpa using hu.dist_le_mul (a-y) (b-y))
        (φ.nonneg_normed _))
    (φ.integrable_normed.mul_const C)
    (by
      filter_upwards [(volume.measurePreserving_sub_left x).quasiMeasurePreserving.ae
        (Lip.ae ⟨_,hu⟩)] with y hy
      exact (hy.hasFDerivAt.comp x ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const y)).const_smul (φ.normed volume y))
  have hd : fderiv ℝ (smooth φ u) x = ∫ y, G y := he.2.fderiv
  refine ⟨hd,?_⟩
  rw [hd]
  apply (norm_integral_le_integral_norm _).trans
  apply le_trans (integral_mono he.1.norm (φ.integrable_normed.mul_const (C:ℝ)) ?_)
  · rw [integral_mul_const,φ.integral_normed,one_mul]
  · intro y
    dsimp only [G]
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (φ.nonneg_normed _)]
    exact mul_le_mul_of_nonneg_left (norm_fderiv_le_of_lipschitz ℝ hu) (φ.nonneg_normed _)

def mollifier (n : ℕ) : ContDiffBump (0 : Plane) :=
  ⟨(1/((n:ℝ)+1))/2,1/(n+1),by positivity,half_lt_self (by positivity)⟩

theorem radius_zero : Tendsto (fun n => (mollifier n).rOut) atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

theorem smooth_limit {u : Plane → ℝ} (hu : Lip u) (x : Plane) :
    Tendsto (fun n => smooth (mollifier n) u x) atTop (𝓝 (u x)) :=
  ContDiffBump.convolution_tendsto_right_of_continuous radius_zero hu.continuous x

theorem smooth_gradient {u : Plane → ℝ} (hu : Lip u) :
    ∀ᵐ x, Tendsto (fun n => grad (smooth (mollifier n) u) x) atTop (𝓝 (grad u x)) := by
  obtain ⟨C,hc⟩ := hu
  have hi : LocallyIntegrable (fderiv ℝ u) volume := by
    apply locallyIntegrable_iff.mpr
    intro K hk
    exact (integrableOn_const (C := (C:ℝ)) hk.measure_lt_top.ne).mono'
      (measurable_fderiv ℝ u).aestronglyMeasurable
      (Eventually.of_forall fun _ => norm_fderiv_le_of_lipschitz ℝ hc)
  have hm : ∀ᶠ n in atTop, (mollifier n).rOut ≤ 2 * (mollifier n).rIn :=
    Eventually.of_forall fun n => by simp [mollifier]; linarith
  filter_upwards [ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
    radius_zero hm hi] with x hx
  simp only [grad,fun n => (smooth_deriv hc (mollifier n) x).1]
  have hd (v : Plane) := ((apply ℝ ℝ v).continuous.tendsto (fderiv ℝ u x)).comp hx
  exact (hd (1,0)).prodMk_nhds (hd (0,1))

theorem smooth_admissible {u : Plane → ℝ} (hu : Lip u) (hs : HasCompactSupport u)
    (hl : tsupport u ⊆ liquid) :
    ∀ᶠ n in atTop, admissible (smooth (mollifier n) u) := by
  obtain ⟨δ,hδ,h⟩ := IsCompact.exists_cthickening_subset_open hs open_liquid hl
  filter_upwards [radius_zero.eventually (gt_mem_nhds hδ)] with n hn
  have ht : tsupport (smooth (mollifier n) u) ⊆ cthickening δ (tsupport u) := by
    apply closure_minimal _ isClosed_cthickening
    intro x hx
    by_contra hn'
    have hz (y : Plane) (hy : y ∈ ball x (mollifier n).rOut) : u y = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      intro h'
      exact hn' (thickening_subset_cthickening _ _
        (mem_thickening_iff.mpr ⟨y,h',by rw [dist_comm]; exact lt_trans hy hn⟩))
    have he : u x = 0 := hz x (mem_ball_self (mollifier n).rOut_pos)
    exact hx ((ContDiffBump.normed_convolution_eq_right
      (φ := mollifier n) (μ := volume) (g := u) (x₀ := x)
      fun y hy => (hz _ hy).trans he.symm).trans he)
  exact ⟨(mollifier n).hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ)
      (mollifier n).contDiff_normed hu.continuous.locallyIntegrable,
    compact_square.of_isClosed_subset (isClosed_tsupport _) (ht.trans (h.trans liquid_subset)),
    ht.trans h⟩

end AlternatingHeight

end

noncomputable section
/-! The energy of a Lipschitz function and its smooth approximations. -/

open ASM.Paper ASM.Paper.Surface
open Set Filter MeasureTheory Real
open scoped Topology NNReal

namespace AlternatingHeight

theorem upper_energy :
    ∃ A : ℝ, 0 < A ∧ ∀ z : Plane, regular z → ∀ v : Plane,
      ‖energyAt (grad candidate z) v‖ ≤ A / depth (grad candidate z) * ‖v‖^2 := by
  obtain ⟨A,ha,h⟩ := regular_bounds
  refine ⟨8*A,by positivity,fun z hz v => ?_⟩
  have hd : 0 < depth (grad candidate z) :=
    lt_min (lt_min hz.2.1.1.1 (sub_pos.mpr hz.2.1.1.2))
      (lt_min hz.2.1.2.1 (sub_pos.mpr hz.2.1.2.2))
  apply le_of_tendsto (scaled_limit hz.2.2.1 v).norm
  have ht : Tendsto (fun s : ℝ => 2 * ‖s • v‖) (𝓝[≠] 0) (𝓝 0) :=
    ((show Continuous (fun s : ℝ => 2 * ‖s • v‖) by fun_prop).tendsto' _ _
      (by simp)).mono_left nhdsWithin_le_nhds
  filter_upwards [ht.eventually (gt_mem_nhds hd)] with t ht
  exact scaled_bound ha hd (h z hz) le_rfl (le_of_lt ht)

theorem density_envelope (C : ℝ) :
    ∃ g : Plane → ℝ, IntegrableOn g liquid ∧ ∀ u : Plane → ℝ,
      (∀ z, ‖grad u z‖ ≤ C) → ∀ᵐ z ∂volume.restrict liquid,
        ‖density candidate entropy u z‖ ≤ g z := by
  obtain ⟨A,ha,h⟩ := upper_energy
  obtain ⟨b,hb,h'⟩ := depth_margin
  refine ⟨_,reciprocal_integrable.const_mul (A/b*C^2),fun u hu => ?_⟩
  filter_upwards [regular_liquid,ae_restrict_mem measurable_liquid] with z hz hl
  have hm : 0 < margin z := sqrt_pos_of_pos (neg_pos.mpr hl.2)
  have hd := h' z hz
  have hp := (mul_pos hb hm).trans_le hd
  apply le_trans (h _ hz (grad u z))
  apply le_trans (mul_le_mul (div_le_div_of_nonneg_left ha.le (mul_pos hb hm) hd)
    (pow_le_pow_left₀ (norm_nonneg _) (hu z) 2) (sq_nonneg _) (by positivity))
  exact le_of_eq (by field_simp)

theorem Lip.density {u : Plane → ℝ} (hu : Lip u) :
    IntegrableOn (density candidate entropy u) liquid := by
  obtain ⟨C,hc⟩ := hu
  obtain ⟨_,hi,h⟩ := density_envelope C
  exact hi.mono' (measurable_density u).aestronglyMeasurable (h _ (grad_le hc))

def energy (u : Plane → ℝ) := ∫ z in liquid, density candidate entropy u z

theorem smooth_energy {u : Plane → ℝ} (hu : Lip u) :
    Tendsto (fun n => energy (smooth (mollifier n) u)) atTop (𝓝 (energy u)) := by
  obtain ⟨C,hc⟩ := hu
  obtain ⟨g,hi,h⟩ := density_envelope C
  apply tendsto_integral_of_dominated_convergence g
  · exact fun n => (measurable_density _).aestronglyMeasurable
  · exact hi
  · intro n
    apply h
    intro x
    have hb := (fderiv ℝ (smooth (mollifier n) u) x).le_of_opNorm_le
      (smooth_deriv hc (mollifier n) x).2
    exact max_le (by simpa [grad] using! hb (1,0)) (by simpa [grad] using! hb (0,1))
  · filter_upwards [ae_restrict_of_ae (smooth_gradient ⟨_,hc⟩)] with x hx
    have he : Continuous (fun v : Plane => stiffness candidate entropy x v v) := by fun_prop
    exact (he.tendsto _).comp hx

def force (f : Test) (u : Plane → ℝ) := ∫ z in liquid, extend f z * u z

theorem force_integrable (f : Test) {u : Plane → ℝ} (hu : Continuous u) :
    IntegrableOn (fun z => extend f z * u z) liquid :=
  (((continuousOnExtend f).mul hu.continuousOn).integrableOn_compact compact_square).mono_set
    liquid_subset

theorem smooth_force (f : Test) {u : Plane → ℝ} (hu : Lip u) :
    Tendsto (fun n => force f (smooth (mollifier n) u)) atTop (𝓝 (force f u)) := by
  obtain ⟨C,hc⟩ := hu
  let g (z : Plane) := ‖extend f z‖ * (‖u z‖ + C)
  have hi : IntegrableOn g liquid := by
    have h := (continuousOnExtend f).norm.mul
      ((hc.continuous.norm.add (continuous_const (y := (C:ℝ)))).continuousOn)
    exact (h.integrableOn_compact compact_square).mono_set liquid_subset
  refine tendsto_integral_filter_of_dominated_convergence g ?_ ?_ hi ?_
  · filter_upwards with n
    exact (force_integrable f ((mollifier n).hasCompactSupport_normed.contDiff_convolution_left
      (ContinuousLinearMap.lsmul ℝ ℝ) ((mollifier n).contDiff_normed (n := 1))
      hc.continuous.locallyIntegrable).continuous).aestronglyMeasurable
  · filter_upwards [radius_zero.eventually (gt_mem_nhds zero_lt_one)] with n hn
    filter_upwards with z
    have he : dist (smooth (mollifier n) u z) (u z) ≤ C :=
      ContDiffBump.dist_normed_convolution_le hc.continuous.aestronglyMeasurable
        (fun x hx => (hc.dist_le_mul x z).trans
          (mul_le_of_le_one_right C.coe_nonneg (le_of_lt (lt_trans hx hn))))
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    rw [dist_eq_norm] at he
    linarith only [he,norm_sub_norm_le (smooth (mollifier n) u z) (u z)]
  · filter_upwards with z
    exact (smooth_limit ⟨_,hc⟩ z).const_mul _

theorem lip_objective (f : Test) {u : Plane → ℝ} (hu : Lip u) (hs : HasCompactSupport u)
    (hl : tsupport u ⊆ liquid) : 2 * force f u - energy u ≤ dirichlet f := by
  apply le_of_tendsto (((smooth_force f hu).const_mul 2).sub (smooth_energy hu))
  filter_upwards [smooth_admissible hu hs hl] with n hn
  apply (values_lub f).1
  exact ⟨_,hn,by rw [surface_eq]; rfl⟩

end AlternatingHeight
