module

public import ASMPoint.CalOscillation

/-! Testing the continuous form by one oscillatory packet in an arbitrary
neighborhood, uniformly in its prescribed central direction. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ASM.Paper.Surface Finset
open scoped Topology Classical BigOperators
namespace AlternatingHeight.Point.Cell.Cal
open Heat Moves

variable {z ξ : Plane} {K : Set Plane} {a f : Plane → ℝ} {B ε δ : ℝ}

theorem local_integrable (hk : IsCompact K) (hu : K ⊆ liquid) (hf : Effective.Test K f) :
    IntegrableOn (fun x => rate x (grad f x)) K := by
  refine ContinuousOn.integrableOn_compact hk (fun x hx => ?_)
  have hd := hf.1.continuous_fderiv (by simp)
  have hg : Continuous (grad f) :=
    (hd.clm_apply continuous_const).prodMk (hd.clm_apply continuous_const)
  exact ((rate_cont (hu hx) (grad f x)).comp_of_eq
    (continuousAt_id.prodMk hg.continuousAt) rfl).continuousWithinAt

theorem local_error (hk : IsCompact K) (hu : K ⊆ liquid)
    (hf : Effective.Test K f) (ha : Effective.Test K a) (hs : size a = 1)
    (hz : ∀ x ∈ K, |rate x ξ - rate z ξ| ≤ ε)
    (hd : ∀ x ∈ K, |rate x (grad f x) - rate x (a x • ξ)| ≤ δ) :
    |cost f - rate z ξ| ≤ volume.real K * δ + ε := by
  have hi := local_integrable hk hu hf
  have hj : IntegrableOn (fun x => a x ^ 2) K := (size_integrable ha).integrableOn
  have ht : IntegrableOn (fun _ => δ) K := integrableOn_const hk.measure_lt_top.ne
  calc
    _ = |∫ x in K, rate x (grad f x) - a x^2 * rate z ξ| := by
      rw [integral_sub hi (hj.mul_const _),integral_mul_const,← size_on ha,hs,one_mul,cost_on hf]
    _ ≤ ∫ x in K, δ + a x^2 * ε := by
      apply abs_integral_le_integral_abs.trans
      apply setIntegral_mono_on (hi.sub (hj.mul_const _)).abs (ht.add (hj.mul_const _)) hk.measurableSet
      intro x hx
      refine (abs_sub_le _ (rate x (a x • ξ)) _).trans (add_le_add (hd x hx) ?_)
      rw [rate_smul,← mul_sub,abs_mul,abs_of_nonneg (sq_nonneg _)]
      exact mul_le_mul_of_nonneg_left (hz x hx) (sq_nonneg _)
    _ = _ := by
      rw [integral_add ht (hj.mul_const _),integral_mul_const,← size_on ha,hs,one_mul,
        setIntegral_const,smul_eq_mul]

theorem uniform_rate (hk : IsCompact K) (hu : K ⊆ liquid) (ξ : Plane) (_hb : 0 ≤ B)
    (hδ : 0 < δ) :
    ∃ r > (0:ℝ), ∀ x ∈ K, ∀ (c : ℝ), |c| ≤ B → ∀ (v : Plane), ‖v - c • ξ‖ ≤ r →
      |rate x v - rate x (c • ξ)| ≤ δ := by
  let S := Metric.closedBall (0:Plane) (B * ‖ξ‖ + 1)
  have hc : ContinuousOn (Function.uncurry rate) (K ×ˢ S) :=
    fun p hp => (rate_cont (hu hp.1) p.2).continuousWithinAt
  obtain ⟨r,hr,h⟩ := Metric.uniformContinuousOn_iff_le.mp
    ((hk.prod (isCompact_closedBall ..)).uniformContinuousOn_of_continuous hc) _ hδ
  refine ⟨min r 1,lt_min hr one_pos,fun x hx c hc v hv => ?_⟩
  have hb' : ‖c • ξ‖ ≤ B * ‖ξ‖ := by
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hc (norm_nonneg _)
  have hs : c • ξ ∈ S := by
    unfold S
    rw [Metric.mem_closedBall,dist_zero_right]
    exact hb'.trans (le_add_of_nonneg_right zero_le_one)
  have ht : v ∈ S := by
    unfold S
    rw [Metric.mem_closedBall,dist_zero_right]
    linarith only [norm_sub_norm_le v (c • ξ),hv.trans (min_le_right _ _),hb']
  rw [← Real.dist_eq]
  apply h (x,v) ⟨hx,ht⟩ (x,c • ξ) ⟨hx,hs⟩
  rw [Prod.dist_eq,dist_self,dist_eq_norm]
  exact max_le hr.le (hv.trans (min_le_left _ _))

theorem localized (hz : z ∈ liquid) (ξ : Plane) {V : Set Plane} (hv : V ∈ 𝓝 z)
    (he : 0 < ε) :
    ∃ f a : Plane → ℝ, Effective.Test (V ∩ liquid) f ∧ Effective.Test (V ∩ liquid) a ∧
      size a = 1 ∧ (∀ x, ‖grad f x - a x • ξ‖ ≤ ε) ∧ |cost f - rate z ξ| ≤ ε := by
  have hc : ContinuousAt (fun x => rate x ξ) z :=
    (rate_cont hz ξ).comp_of_eq (f := fun x => (x,ξ))
      (continuousAt_id.prodMk continuousAt_const) rfl
  obtain ⟨r,hr,hh⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem (inter_mem hv (open_liquid.mem_nhds hz))
      (Metric.tendsto_nhds.mp hc (ε/2) (half_pos he)))
  let φ : ContDiffBump z := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  let K := tsupport (⇑φ)
  have hk : IsCompact K := φ.hasCompactSupport
  have hv' : K ⊆ V ∩ liquid := φ.tsupport_eq.subset.trans (hh.trans Set.inter_subset_left)
  have hu := hv'.trans Set.inter_subset_right
  have hφ : Effective.Test K φ := ⟨φ.contDiff,φ.hasCompactSupport,Set.Subset.refl K⟩
  have hp : φ z ≠ 0 := by rw [φ.eventuallyEq_one.eq_of_nhds]; exact one_ne_zero
  obtain ⟨B,hB,hw⟩ := waves hφ hp ξ
  let δ := ε / 2 / (volume.real K + 1)
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨s,hs,h⟩ := uniform_rate hk hu ξ hB hδ
  obtain ⟨f,a,hf,ha,hsize,ha',hg⟩ := hw (min s ε) (lt_min hs he)
  refine ⟨f,a,hf.mono hv',ha.mono hv',hsize,
    fun x => (hg x).trans (min_le_right ..),?_⟩
  have hc₀ (x) (hx : x ∈ K) : |rate x ξ - rate z ξ| ≤ ε/2 := by
    rw [← Real.dist_eq]
    exact (hh (φ.tsupport_eq.subset hx)).2.le
  have hc₁ (x) (hx : x ∈ K) : |rate x (grad f x) - rate x (a x • ξ)| ≤ δ :=
    h x hx _ (ha' x) _ ((hg x).trans (min_le_left ..))
  apply (local_error hk hu hf ha hsize hc₀ hc₁).trans
  have hl : volume.real K * δ ≤ ε/2 :=
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hδ.le).trans_eq
      (mul_div_cancel₀ _ (by positivity : volume.real K + 1 ≠ 0))
  linarith only [hl]

end AlternatingHeight.Point.Cell.Cal
