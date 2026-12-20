module

public import ASMCLT.LipEnergy

@[expose] public section

noncomputable section
/-! Polarization and the first variation at a near maximizer. -/

open ASM.Paper ASM.Paper.Surface ASM.Paper.Stationary
open Set Filter MeasureTheory Real
open scoped Topology NNReal

namespace AlternatingHeight

def cross (p w v : Plane) := -(fderiv ℝ (fderiv ℝ entropy) p w v) -
  fderiv ℝ (fderiv ℝ entropy) p v w

theorem energy_expand (p w v : Plane) (a : ℝ) :
    energyAt p (w + a • v) = energyAt p w + a * cross p w v + a^2 * energyAt p v := by
  simp only [energyAt,cross,map_add,map_smul,add_apply,smul_apply,smul_eq_mul]
  ring

theorem positive_form {z : Plane} (hz : regular z) (v : Plane) :
    0 ≤ energyAt (grad candidate z) v := by
  obtain ⟨_,_,_,hq,_,h⟩ := hz
  obtain ⟨w,_,he⟩ := h v
  have hp := (liquid_spec hq).1
  obtain ⟨_,_,hk⟩ := uniform_control hp.1
  rw [he]
  exact (metric_bounds hp (hk _ hp le_rfl) _).1

theorem cross_bound {p : Plane} (hp : ∀ w, 0 ≤ energyAt p w)
    (w v : Plane) {r : ℝ} (hr : 0 < r) :
    cross p w v ≤ r * energyAt p w + energyAt p v / r := by
  have h := hp (v + (-r) • w)
  rw [energy_expand,show cross p v w = cross p w v by unfold cross; ring] at h
  rw [← sub_le_iff_le_add',le_div_iff₀ hr]
  linarith

def bilinear (u v : Plane → ℝ) (z : Plane) :=
  cross (grad candidate z) (grad u z) (grad v z)

theorem gradient_mix {u v : Plane → ℝ} (hu : Lip u) (hv : Lip v) (r : ℝ) :
    ∀ᵐ z, grad (u + r • v) z = grad u z + r • grad v z := by
  filter_upwards [hu.ae,hv.ae] with z ha hb
  unfold grad
  rw [fderiv_add ha (hb.const_smul _),fderiv_const_smul hb]
  rfl

theorem integrable_bilinear {u v : Plane → ℝ} (hu : Lip u) (hv : Lip v) :
    IntegrableOn (bilinear u v) liquid := by
  apply (((hu.add (hv.smul 1)).density.sub hu.density).sub hv.density).congr
  filter_upwards [ae_restrict_of_ae (gradient_mix hu hv 1)] with z hz
  simp only [Pi.sub_apply,density_eq,hz,energy_expand,bilinear]
  ring

theorem energy_mix {u v : Plane → ℝ} (hu : Lip u) (hv : Lip v) (r : ℝ) :
    energy (u + r • v) = energy u + r * (∫ z in liquid, bilinear u v z) + r^2 * energy v := by
  have hi := (integrable_bilinear hu hv).const_mul r
  unfold energy
  erw [←integral_const_mul,←integral_const_mul,
    ←integral_add hu.density hi,←integral_add (hu.density.add hi) (hv.density.const_mul _)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae (gradient_mix hu hv r)] with z hz
  rw [density_eq,hz,energy_expand]
  rfl

def InteriorTest (u : Plane → ℝ) := Lip u ∧ HasCompactSupport u ∧ tsupport u ⊆ liquid

theorem InteriorTest.mix {u v : Plane → ℝ} (hu : InteriorTest u) (hv : InteriorTest v)
    (r : ℝ) : InteriorTest (u + r • v) := by
  have ht : tsupport (u + r • v) ⊆ tsupport u ∪ tsupport v := by
    apply closure_minimal _ ((isClosed_tsupport _).union (isClosed_tsupport _))
    intro z hz
    by_contra hn
    rw [mem_union,not_or] at hn
    exact hz (by simp [image_eq_zero_of_notMem_tsupport hn.1,
      image_eq_zero_of_notMem_tsupport hn.2])
  exact ⟨hu.1.add (hv.1.smul r),compact_square.of_isClosed_subset (isClosed_tsupport _)
    (ht.trans ((union_subset hu.2.2 hv.2.2).trans liquid_subset)),
    ht.trans (union_subset hu.2.2 hv.2.2)⟩

theorem rescale_bound (f : Test) {u : Plane → ℝ} (hu : InteriorTest u) (s : ℝ) :
    2*s*force f u - s^2*energy u ≤ dirichlet f := by
  have he : tsupport (s • u) ⊆ tsupport u :=
    closure_minimal (fun z hz => by
      by_contra hn
      exact hz (by simp [image_eq_zero_of_notMem_tsupport hn])) (isClosed_tsupport _)
  have hs : HasCompactSupport (s • u) :=
    compact_square.of_isClosed_subset (isClosed_tsupport _) (he.trans (hu.2.2.trans liquid_subset))
  have h := lip_objective f (hu.1.smul s) hs (he.trans hu.2.2)
  have ha : force f (s • u) = s * force f u := by
    unfold force
    rw [←integral_const_mul]
    apply integral_congr_ae
    filter_upwards with z
    simp only [Pi.smul_apply,smul_eq_mul]
    ring
  have hb : energy (s • u) = s^2 * energy u := by
    unfold energy
    rw [←integral_const_mul]
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae hu.1.ae] with z hz
    have hh : grad (s • u) z = s • grad u z := by
      unfold grad
      rw [fderiv_const_smul hz]
      rfl
    simp only [density,hh,map_smul,smul_apply,smul_eq_mul]
    ring
  rwa [ha,hb,←mul_assoc] at h

end AlternatingHeight

end

noncomputable section
open ASM.Paper ASM.Paper.Surface
open Set Filter MeasureTheory Real
open scoped Topology
namespace AlternatingHeight

section
/-! Uniform comparison of an affine functional with the scaled entropy gap. -/

theorem gap_coercive {p : Plane} {A d : ℝ} (hA : 0 < A) (hp : ErrorBounds A p)
    (hd : d ≤ depth p) {t : ℝ} (ht : 0 < t) {v : Plane} (hq : p+t • v ∈ square) :
    d/(4*A)*‖v‖^2 ≤ scaledGap p v t := by
  have h := (hp.2 _ hq).1
  rw [add_sub_cancel_left,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs] at h
  unfold scaledGap
  field_simp
  nlinarith only [h,mul_le_mul_of_nonneg_right hd (mul_nonneg (sq_nonneg t) (sq_nonneg ‖v‖))]

structure DualBounds (p : Plane) (b c : ℝ) : Prop where
  pos : 0 < b
  cost : 0 < c
  nonneg : ∀ v, 0 ≤ energyAt p v
  upper : ∀ v, energyAt p v ≤ b * ‖v‖^2
  lower : ∀ t : ℝ, 0 < t → ∀ v, p+t • v ∈ square → c * ‖v‖^2 ≤ scaledGap p v t
end

section
/-! An integrable error for the sharp comparison, for arbitrary moving competitors. -/

theorem compact_dual {K : Set Plane} (hc : IsCompact K) (hl : K ⊆ liquid) :
    ∃ b c : ℝ, 0 < b ∧ 0 < c ∧ ∀ z ∈ K, regular z → DualBounds (grad candidate z) b c := by
  obtain ⟨A,hA,h⟩ := upper_energy
  obtain ⟨B,hB,h'⟩ := regular_bounds
  obtain ⟨d,hd,he⟩ := compact_depth hc hl
  refine ⟨A/d,d/(4*B),by positivity,by positivity,fun z hz hr =>
    ⟨by positivity,by positivity,positive_form hr,fun v => ?_,
      fun _ ht _ hq => gap_coercive hB (h' z hr) (he z hz hr) ht hq⟩⟩
  apply (le_abs_self _).trans
  rw [← Real.norm_eq_abs]
  exact (h z hr v).trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_left hA.le hd (he z hz hr)) (sq_nonneg _))
end

end AlternatingHeight

end

noncomputable section
/-! Every weak cluster point has the prescribed one-dimensional projections. -/

open Set Filter MeasureTheory ProbabilityTheory Real
open scoped Topology

namespace AlternatingHeight

structure ScalarLimit (V : Test → ℝ) : Prop where
  moments : ∀ f, Tendsto (fun n => variance n f) atTop (𝓝 (V f))
  projection : ∀ {k : ℕ} {fs : Fin k → Test} {ν : ProbabilityMeasure (Fin k → ℝ)},
    MapClusterPt ν atTop (law fs) → ∀ (L : (Fin k → ℝ) →L[ℝ] ℝ) {f : Test},
    (∀ n (M : ASM n), L (vector fs M) = score n f M) →
    (ν : Measure (Fin k → ℝ)).map L = gaussianReal 0 (V f).toNNReal

namespace ScalarLimit

variable {V : Test → ℝ} {k : ℕ} {fs : Fin k → Test} {ν : ProbabilityMeasure (Fin k → ℝ)}

theorem nonneg (h : ScalarLimit V) (f : Test) : 0 ≤ V f :=
  ge_of_tendsto (h.moments f) (Eventually.of_forall fun _ => integral_nonneg fun _ => sq_nonneg _)

theorem unique (h : ScalarLimit V) (hc : MapClusterPt ν atTop (law fs))
    {μ : ProbabilityMeasure (Fin k → ℝ)} (hd : MapClusterPt μ atTop (law fs)) : μ = ν := by
  apply ProbabilityMeasure.toMeasure_injective
  apply Measure.ext_of_charFunDual
  funext L
  obtain ⟨f,he⟩ := project fs L
  rw [charFunDual_eq_charFun_map_one,charFunDual_eq_charFun_map_one,
    h.projection hc L he,h.projection hd L he]

theorem gaussian (h : ScalarLimit V) (hc : MapClusterPt ν atTop (law fs)) :
    IsGaussian (ν : Measure (Fin k → ℝ)) := by
  apply isGaussian_of_map_eq_gaussianReal
  intro L
  obtain ⟨_,he⟩ := project fs L
  exact ⟨_,_,h.projection hc L he⟩

theorem weak (h : ScalarLimit V) (fs : Fin k → Test) :
    ∃ ν, MapClusterPt ν atTop (law fs) ∧ Tendsto (law fs) atTop (𝓝 ν) := by
  have ht := tight h.moments fs
  have he : ∀ᶠ n in atTop, law fs n ∈ closure (range (law fs)) :=
    Eventually.of_forall fun n => subset_closure (mem_range_self n)
  obtain ⟨ν,_,hc⟩ := ht.exists_mapClusterPt (le_principal_iff.mpr (show
    closure (range (law fs)) ∈ map (law fs) atTop from he))
  exact ⟨ν,hc,ht.tendsto_nhds_of_unique_mapClusterPt he (fun _ _ => h.unique hc)⟩

end ScalarLimit
end AlternatingHeight

end

noncomputable section
/-! Polarization at finite size and in the limiting law. -/

open Set Filter MeasureTheory ProbabilityTheory Real
open scoped Topology BoundedContinuousFunction

namespace AlternatingHeight

def polar (V : Test → ℝ) (f g : Test) := (1/4 : ℝ) * (V (f+g) - V (f-g))

theorem polar_identity {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {x y : Ω → ℝ} (h₁ : Integrable (fun a => (x a + y a)^2) μ)
    (h₂ : Integrable (fun a => (x a - y a)^2) μ) :
    (∫ a, x a * y a ∂μ) =
      (1/4 : ℝ) * ((∫ a, (x a + y a)^2 ∂μ) - ∫ a, (x a - y a)^2 ∂μ) := by
  rw [← integral_sub h₁ h₂, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with a
  ring

theorem finite_polar (n : ℕ) (f g : Test) :
    (∫ M, fluctuation M f * fluctuation M g ∂uniform n) = polar (variance n) f g := by
  have h₁ (M : ASM n) : score n (f+g) M = fluctuation M f + fluctuation M g :=
    map_add (statistic M) f g
  have h₂ (M : ASM n) : score n (f-g) M = fluctuation M f - fluctuation M g :=
    map_sub (statistic M) f g
  simp only [polar,variance,h₁,h₂]
  exact polar_identity Integrable.of_finite Integrable.of_finite

namespace ScalarLimit

variable {V : Test → ℝ} {k : ℕ} {fs : Fin k → Test} {ν : ProbabilityMeasure (Fin k → ℝ)}

theorem mixed (h : ScalarLimit V) (f g : Test) :
    Tendsto (fun n => ∫ M, fluctuation M f * fluctuation M g ∂uniform n)
      atTop (𝓝 (polar V f g)) := by
  simp only [finite_polar,polar]
  exact ((h.moments _).sub (h.moments _)).const_mul _

theorem projection_moments (h : ScalarLimit V) (hc : MapClusterPt ν atTop (law fs))
    (L : (Fin k → ℝ) →L[ℝ] ℝ) {f : Test}
    (he : ∀ n (M : ASM n), L (vector fs M) = score n f M) :
    (∫ x, L x ∂ν) = 0 ∧ Integrable (fun x => (L x)^2) ν ∧
      (∫ x, (L x)^2 ∂ν) = V f := by
  have e := h.projection hc L he
  have hi := L.continuous.measurable.aemeasurable (μ := (ν : Measure _))
  have hr := (continuous_id (X := ℝ)).aestronglyMeasurable (μ := (ν : Measure _).map L)
  have hs := (show Continuous (fun x : ℝ => x^2) by fun_prop).aestronglyMeasurable
    (μ := (ν : Measure _).map L)
  refine ⟨?_,?_,?_⟩
  · exact (integral_map hi hr).symm.trans (by rw [e]; exact integral_id_gaussianReal)
  · apply (integrable_map_measure hs hi).mp
    rw [e]
    exact (memLp_id_gaussianReal' 2 (by norm_num)).integrable_sq
  · apply (integral_map hi hs).symm.trans
    rw [e]
    have hv := variance_id_gaussianReal (μ := 0) (v := (V f).toNNReal)
    rw [variance_eq_integral measurable_id.aemeasurable] at hv
    simpa [integral_id_gaussianReal,Real.coe_toNNReal _ (h.nonneg f)] using hv

theorem centered_gaussian (h : ScalarLimit V) (hc : MapClusterPt ν atTop (law fs)) :
    IsCenteredGaussian fs (polar V) ν := by
  let p (i : Fin k) : (Fin k → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
  refine ⟨inferInstance,h.gaussian hc, fun i =>
    (h.projection_moments hc (p i) (f := fs i) (fun _ _ => rfl)).1, fun i j => ?_⟩
  obtain ⟨_,hi,ei⟩ := h.projection_moments hc (p i + p j) (f := fs i + fs j)
    (fun _ M => (map_add (statistic M) (fs i) (fs j)).symm)
  obtain ⟨_,hj,ej⟩ := h.projection_moments hc (p i - p j) (f := fs i - fs j)
    (fun _ M => (map_sub (statistic M) (fs i) (fs j)).symm)
  rw [polar,←ei,←ej]
  exact polar_identity hi hj

theorem joint (h : ScalarLimit V) (fs : Fin k → Test) : JointLimit fs (polar V) := by
  obtain ⟨ν,hc,hw⟩ := h.weak fs
  refine ⟨ν,h.centered_gaussian hc,fun φ => ?_, fun i j =>
    (h.mixed (fs i) (fs j)).comp (tendsto_add_atTop_nat 1)⟩
  have hl := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hw φ
  simp_rw [law_integral fs _ φ.continuous] at hl
  exact hl.comp (tendsto_add_atTop_nat 1)

end ScalarLimit
end AlternatingHeight

end

noncomputable section
/-! The variational value satisfies the parallelogram law independently
of any finite-size comparison. -/

open MeasureTheory Filter
open scoped Topology

namespace AlternatingHeight

private theorem pair_lub (f g : Test) (B : ℝ)
    (h : ∀ u v, InteriorTest u → InteriorTest v →
      2 * force f u - energy u + (2 * force g v - energy v) ≤ B) :
    dirichlet f + dirichlet g ≤ B := by
  by_contra! h₀
  obtain ⟨_,⟨u,hu,rfl⟩,h₁,_⟩ :=
    (values_lub f).exists_between (sub_lt_iff_lt_add.mpr h₀)
  obtain ⟨_,⟨v,hv,rfl⟩,h₂,_⟩ :=
    (values_lub g).exists_between (sub_lt_comm.mp h₁)
  rw [surface_eq] at h₂
  exact (h u v ⟨hu.1.lipschitzWith_of_hasCompactSupport hu.2.1 (by simp),hu.2⟩
    ⟨hv.1.lipschitzWith_of_hasCompactSupport hv.2.1 (by simp),hv.2⟩).not_gt
      (by rw [add_comm]; exact sub_lt_iff_lt_add.mp h₂)

private theorem force_mix (f g : Test) {u v : Plane → ℝ} (hu : InteriorTest u)
    (hv : InteriorTest v) (r t : ℝ) : force (f + r • g) (u + t • v) =
      force f u + r * force g u + t * (force f v + r * force g v) := by
  unfold force
  have h (w : Plane → ℝ) (hw : InteriorTest w) :=
    (force_integrable f hw.1.continuous).add ((force_integrable g hw.1.continuous).const_mul r)
  erw [← integral_const_mul,← integral_const_mul,
    ← integral_add (force_integrable f hu.1.continuous) ((force_integrable g hu.1.continuous).const_mul _),
    ← integral_add (force_integrable f hv.1.continuous) ((force_integrable g hv.1.continuous).const_mul _),
    ← integral_const_mul,← integral_add (h u hu) ((h v hv).const_mul _)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurable_liquid] with z hz
  simp only [extend,dite_eq_left (liquid_subset hz),ContinuousMap.add_apply,
    ContinuousMap.smul_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem parallelogram (f g : Test) :
    dirichlet (f+g) + dirichlet (f-g) = 2 * (dirichlet f + dirichlet g) := by
  have hh (f g : Test) {u v : Plane → ℝ} (hu : InteriorTest u) (hv : InteriorTest v) :
      force f (u + (1:ℝ) • v) + force g (u + (-1:ℝ) • v) =
        force (f+g) u + force (f-g) v := by
    have hs := force_mix f g hu hv 1 0
    have ht := force_mix f g hv hu (-1) 0
    have hp := force_mix f g hu hv 0 1
    have hm := force_mix g f hu hv 0 (-1)
    simp only [one_smul,zero_smul,neg_one_smul,add_zero,←sub_eq_add_neg] at *
    linarith
  apply le_antisymm
  · apply pair_lub
    intro u v hu hv
    have he' := hh f g hu hv
    have h₁ := rescale_bound f (hu.mix hv 1) (1/2)
    have h₂ := rescale_bound g (hu.mix hv (-1)) (1/2)
    rw [energy_mix hu.1 hv.1] at h₁ h₂
    linarith only [he',h₁,h₂]
  · suffices dirichlet f + dirichlet g ≤ (dirichlet (f+g)+dirichlet (f-g))/2 by linarith
    apply pair_lub
    intro u v hu hv
    have ha := rescale_bound (f+(1:ℝ) • g) (hu.mix hv 1) 1
    have hb := rescale_bound (f+(-1:ℝ) • g) (hu.mix hv (-1)) 1
    rw [energy_mix hu.1 hv.1,force_mix f g hu hv,one_smul] at ha
    rw [energy_mix hu.1 hv.1,force_mix f g hu hv,neg_one_smul,← sub_eq_add_neg] at hb
    linarith only [ha,hb]

end AlternatingHeight

end

noncomputable section
/-! Identification of the pressure response and reduction to the finite-size expansion. -/

open ASM.Paper ASM.Paper.Surface
open Set Filter
open scoped Topology

namespace AlternatingHeight

theorem polar_diagonal (f : Test) : polar dirichlet f f = dirichlet f := by
  have h₀ := parallelogram 0 0
  have h := parallelogram f f
  simp only [add_zero,sub_zero] at h₀
  rw [sub_self] at h
  rw [polar,sub_self]
  linarith only [h₀,h]

theorem covariance_formula :
    IsDirichletCovariance (surface quarterValue) entropy (polar dirichlet) := by
  refine ⟨hasStiffness_ae,density_integrable,?_,?_⟩
  · intro f
    rw [polar_diagonal]
    exact values_lub f
  · intro f g
    rw [polar_diagonal,polar_diagonal]
    rfl

theorem ScalarLimit.global (h : ScalarLimit dirichlet) : GlobalFluctuations :=
  ⟨fun _ => inferInstance,fredholmDefined,quarterValue,entropy,polar dirichlet,lowerShape,
    entropy_spec,covariance_formula,fun _ fs => h.joint fs⟩

end AlternatingHeight
