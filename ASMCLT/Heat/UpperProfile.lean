module

public import ASMCLT.Heat.UpperPoint

@[expose] public section

noncomputable section
open ASM.Paper ASM.Paper.Surface Set MeasureTheory Filter
open scoped Topology Classical ContDiff
namespace AlternatingHeight.Heat.UpperVariance
open Radial Effective.Rigid

section
/-! Classical chain rule and uniform derivative estimate for the
regularized truncation. -/

namespace Recovery

variable {χ : Plane → ℝ} {u : Dir → Plane → ℝ} {t L : ℝ}

local notation "D" => Effective.grad axes

private theorem denom_grad (t : ℝ) (hu : ∀ i, ContDiff ℝ ∞ (u i)) (z : Plane) (j : Fin 2) :
    D (fun z => denom t (fun i => u i z)) z j =
      t^2 * ∑ i, 2 * u i z * D (u i) z j := by
  let f : Dir → Plane → ℝ := fun i => u i * u i
  have hd (i) (_ : i ∈ Finset.univ) : DifferentiableAt ℝ (f i) z :=
    ((hu i).mul (hu i)).differentiable (by simp) _
  have ha := DifferentiableAt.fun_sum hd
  unfold denom
  simp only [show ∀ i z, (u i z)^2 = u i z * u i z from fun i z => sq _]
  change fderiv ℝ (fun z => 1 + t^2 * ∑ i, f i z) z (axes j) = _
  rw [fderiv_const_add,fderiv_const_mul ha,fderiv_fun_sum hd,smul_apply,
    _root_.sum_apply,smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  change D (u i * u i) z j = _
  rw [Effective.grad_mul axes (hu i) (hu i)]
  ring

theorem trial_grad (t : ℝ) (hχ : Effective.Test punctured χ)
    (hu : ∀ i, ContDiff ℝ ∞ (u i)) (z : Plane) :
    D (trial t χ u) z = field t (fun i => u i z) (fun i => D (u i) z) (χ z) (D χ z) := by
  let d (z : Plane) := denom t (fun i => u i z)
  have hd : ContDiff ℝ ∞ d := by unfold d denom; fun_prop
  have hi : ContDiff ℝ ∞ (fun z => (d z)⁻¹) := hd.inv fun _ => (denom_pos ..).ne'
  have he : fderiv ℝ (fun z => (d z)⁻¹) z = (-(d z^2)⁻¹) • fderiv ℝ d z :=
    ((hasDerivAt_inv (show d z ≠ 0 from (denom_pos ..).ne')).comp_hasFDerivAt z
      (hd.differentiable (by simp) z).hasFDerivAt).fderiv
  ext j
  change D (χ * ((fun z => (d z)⁻¹)*u ref)) z j = _
  have hx := denom_grad t hu z j
  change fderiv ℝ d z (axes j) = _ at hx
  have hu₀ : ContDiff ℝ ∞ ((fun z => (d z)⁻¹)*u ref) := hi.mul (hu ref)
  rw [Effective.grad_mul axes hχ.1 hu₀,Effective.grad_mul axes hi (hu ref)]
  have hc : (∑ i, coeff t (fun i => u i z) ref i * D (u i) z j) =
      (d z)⁻¹^2 * t^2 * u ref z * ∑ i, 2 * u i z * D (u i) z j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold coeff theta d
    ring
  simp only [field,chain,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,Finset.sum_apply,
    smul_eq_mul,Pi.mul_apply,hc]
  simp only [Effective.grad,he,hx,smul_apply,smul_eq_mul,
    cut,theta,← inv_pow]
  unfold d
  ring

theorem chain_bound (t : ℝ) (a : Values) (b : Gradients) :
    ‖chain t a b‖ ≤ (1 + Fintype.card Dir * 2) * ‖b‖ := by
  rw [chain,add_mul,one_mul,mul_assoc]
  refine (norm_sub_le ..).trans (add_le_add ?_ ?_)
  · rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (theta_mem t a).1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (theta_mem t a).2).trans
      (norm_le_pi_norm b _)
  apply (norm_sum_le ..).trans
  calc
    _ ≤ ∑ _i : Dir, 2 * ‖b‖ := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [norm_smul,Real.norm_eq_abs]
      exact mul_le_mul (coeff_le ..) (norm_le_pi_norm b _) (norm_nonneg _) (by norm_num)
    _ = _ := by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

end Recovery
end

section
/-! Domination of the quadratic costs on a compact patch. -/

namespace Recovery
local notation "D" => Effective.grad axes
variable {K : Set Plane} {a : Plane → Values} {b : Plane → Gradients} {χ : Plane → ℝ} {t : ℝ}

theorem grad_cont {u : Plane → ℝ} (h : ContDiff ℝ ∞ u) : Continuous (D u) :=
  continuous_pi fun i => (h.continuous_fderiv (by simp)).clm_apply continuous_const

theorem matrix_cont : ContinuousOn (matrix Radial.stiffness) punctured := by
  exact continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun j =>
    (physical_model.analytic i j).continuousOn

theorem activity_cont (R : Reflection) : ContinuousOn (ρ R) punctured :=
  fun _ hz => (Side.continuous_activity _ hz.1).continuousWithinAt

theorem quad_cont : Continuous (fun x : (Fin 2 → Fin 2 → ℝ) × Vec =>
    Effective.quad x.1 x.2) := by
  unfold Effective.quad
  fun_prop

private theorem field_bound (ht : 0 < t) {c : ℝ} (hc : c ∈ Icc 0 1)
    (u : Values) (g : Gradients) (v : Vec) {G M : ℝ} (hG : 0 ≤ G)
    (hg : ∀ i j, (g i j)^2 ≤ G) (hv : ‖v‖ ≤ M) :
    ‖field t u g c v‖^2 ≤ 2 * (1 + Fintype.card Dir * 2)^2 * G + 2 * (1/t * M)^2 := by
  have hb : ‖g‖ ≤ √G := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg G)).2 fun i =>
      (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg G)).2 fun j => ?_
    rw [Real.norm_eq_abs]
    exact Real.abs_le_sqrt (hg i j)
  let L : ℝ := 1 + Fintype.card Dir * 2
  have h : ‖field t u g c v‖ ≤ L * √G + 1/t * M := by
    apply le_trans (norm_add_le ..)
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hc.1]
    refine add_le_add ((mul_le_of_le_one_left (norm_nonneg _) hc.2).trans
      ((chain_bound ..).trans (mul_le_mul_of_nonneg_left hb ?_)))
      (mul_le_mul (cut_le ht u) hv (norm_nonneg _) (by positivity))
    positivity
  apply le_trans (pow_le_pow_left₀ (norm_nonneg _) h 2)
  change _ ≤ 2 * L^2 * G + 2 * (1/t * M)^2
  nlinarith only [sq_nonneg (L*√G-1/t*M),
    congrArg (fun r => L^2*r) (Real.sq_sqrt hG)]

theorem local_bound (hk : IsCompact K) (hi : K ⊆ punctured) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ K, ∀ v : Vec, ‖ρ .id z ^ 2 * Q z v‖ ≤ C * ‖v‖^2 := by
  obtain ⟨B,hB⟩ := hk.exists_bound_of_continuousOn (matrix_cont.mono hi)
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn ((activity_cont .id).mono hi)
  refine ⟨|C|^2 * (2 * (2 * |B|)),by positivity,fun z hz v => ?_⟩
  rw [norm_mul, norm_pow, mul_assoc]
  refine mul_le_mul ((pow_le_pow_left₀ (norm_nonneg _) ((hC z hz).trans (le_abs_self _)) 2))
    ?_ (norm_nonneg _) (by positivity)
  unfold Q Effective.quad
  apply le_trans (norm_sum_le ..)
  calc
    _ ≤ ∑ _i : Fin 2, ∑ _j : Fin 2, |B| * (‖v‖ * ‖v‖) := by
      refine Finset.sum_le_sum fun i _ => (norm_sum_le ..).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [norm_mul,norm_mul]
      have hm := (norm_le_pi_norm (matrix Radial.stiffness z i) j).trans
        ((norm_le_pi_norm _ _).trans ((hB z hz).trans (le_abs_self _)))
      exact mul_le_mul hm (mul_le_mul (norm_le_pi_norm _ _) (norm_le_pi_norm _ _)
        (norm_nonneg _) (norm_nonneg _)) (by positivity) (abs_nonneg _)
    _ = _ := by simp only [Fin.sum_univ_two]; ring

theorem Approx.cost_limit (A : Approx (tsupport χ) a b)
    (ht : 0 < t) (hχ : Effective.Test punctured χ) (hc : ∀ z, χ z ∈ Icc 0 1) :
    Tendsto (fun n => ∫ z in tsupport χ, ρ .id z^2 * Q z (D (trial t χ (A.u n)) z))
      atTop (𝓝 (∫ z in tsupport χ, ρ .id z^2 * Q z (field t (a z) (b z) (χ z) (D χ z)))) := by
  have hk : IsCompact (tsupport χ) := hχ.2.1
  obtain ⟨C,hC,hB⟩ := local_bound hk hχ.2.2
  obtain ⟨M,hM⟩ := hk.exists_bound_of_continuousOn (grad_cont hχ.1).continuousOn
  let L : ℝ := 1 + Fintype.card Dir * 2
  refine tendsto_integral_of_dominated_convergence
    (fun z => C * (2 * L^2 * A.G z + 2 * (1/t * M)^2)) ?_ ?_ ?_ ?_
  · intro n
    have hg := grad_cont (trial_smooth t hχ (A.smooth n)).1
    exact ((((activity_cont _).mono hχ.2.2).pow 2).mul (quad_cont.comp_continuousOn
      ((matrix_cont.mono hχ.2.2).prodMk hg.continuousOn))).aestronglyMeasurable hk.measurableSet
  · exact ((A.integ.const_mul (2*L^2)).add
      (integrableOn_const (C:=2*(1/t*M)^2) hk.measure_lt_top.ne)).const_mul C
  · intro n
    filter_upwards [ae_restrict_mem hk.measurableSet,A.approx] with z hz h
    rw [trial_grad t hχ (A.smooth n)]
    exact (hB z hz _).trans (mul_le_mul_of_nonneg_left
      (field_bound ht (hc z) _ _ _ h.1 (h.2.1 n) (hM z hz)) hC)
  · filter_upwards [A.approx] with z h
    simp only [fun n => trial_grad t hχ (A.smooth n)]
    have hv := ((field_cont t (χ z) (D χ z)).tendsto (a z,b z)).comp
      (h.2.2.1.prodMk_nhds h.2.2.2)
    have hq := ((Q_cont z).tendsto _).comp hv
    exact hq.const_mul (ρ .id z^2)

theorem Approx.linear_limit (A : Approx (tsupport χ) a b) (f : Test)
    (ht : 0 < t) (hχ : Effective.Test punctured χ) :
    Tendsto (fun n => ∫ z in tsupport χ, extend f z * (ρ .id z * trial t χ (A.u n) z))
      atTop (𝓝 (∫ z in tsupport χ, extend f z * (ρ .id z * (χ z * cut t (a z))))) := by
  have hk : IsCompact (tsupport χ) := hχ.2.1
  have hf := (continuousOnExtend f).mono (hχ.2.2.trans (sdiff_subset.trans liquid_subset))
  have hr := (activity_cont .id).mono hχ.2.2
  refine tendsto_integral_of_dominated_convergence
    (fun z => ‖extend f z * (ρ .id z * χ z)‖ * (1/t)) ?_ ?_ ?_ ?_
  · intro n
    exact (hf.mul (hr.mul (trial_smooth t hχ (A.smooth n)).1.continuous.continuousOn)
      ).aestronglyMeasurable hk.measurableSet
  · exact ((hf.mul (hr.mul hχ.1.continuous.continuousOn)).norm.integrableOn_compact hk).mul_const _
  · intro n
    filter_upwards with z
    rw [trial,← mul_assoc (ρ .id z),← mul_assoc,norm_mul,Real.norm_eq_abs (cut _ _)]
    exact mul_le_mul_of_nonneg_left (cut_le ht _) (norm_nonneg _)
  · filter_upwards [A.approx] with z h
    have hq := ((cut_cont t).tendsto (a z)).comp h.2.2.1
    exact ((hq.const_mul (χ z)).const_mul (ρ .id z)).const_mul (extend f z)

theorem Approx.ground (A : Approx (tsupport χ) a b) (f : Test)
    (ht : 0 < t) (hχ : Effective.Test punctured χ) (hc : ∀ z, χ z ∈ Icc 0 1) :
    2 * (∫ z in tsupport χ, extend f z * (ρ .id z * (χ z * cut t (a z)))) -
      (∫ z in tsupport χ, ρ .id z ^ 2 * Q z (field t (a z) (b z) (χ z) (D χ z)))
      ≤ dirichlet f := by
  apply le_of_tendsto (((A.linear_limit f ht hχ).const_mul 2).sub (A.cost_limit ht hχ hc))
  filter_upwards with n
  have he (z) (hz : z ∉ tsupport χ) : trial t χ (A.u n) z = 0 := by
    simp [trial,image_eq_zero_of_notMem_tsupport hz]
  have hg (z) (hz : z ∉ tsupport χ) :
      ρ .id z^2 * Q z (D (trial t χ (A.u n)) z) = 0 := by
    rw [trial_grad t hχ (A.smooth n)]
    simp [field,Effective.grad,image_eq_zero_of_notMem_tsupport hz,
      fderiv_of_notMem_tsupport ℝ hz,Q,Effective.quad]
  change 2 * (∫ z in tsupport χ, extend f z * (ρ .id z * trial t χ (A.u n) z)) -
    (∫ z in tsupport χ, ρ .id z ^ 2 * Q z (D (trial t χ (A.u n)) z)) ≤ dirichlet f
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero
    (f := fun z => extend f z * (ρ .id z * trial t χ (A.u n) z))
    (fun z hz => by rw [he z hz,mul_zero,mul_zero]),
    setIntegral_eq_integral_of_forall_compl_eq_zero hg,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero
      (s := punctured) (fun z hz => hg z (mt (@hχ.2.2 z) hz))]
  exact smooth_ground f (trial_smooth t hχ (A.smooth n))

end Recovery
end

end AlternatingHeight.Heat.UpperVariance

end

noncomputable section
/-! Bound a compactly supported approximation by the full adjusted
energy and a common cutoff cost. -/

open ASM.Paper ASM.Paper.Surface Set MeasureTheory Filter

namespace AlternatingHeight.Heat.UpperVariance
open Radial Effective.Rigid

namespace Recovery
variable {U : Plane → ℝ} {b : Plane → Gradients} {E : ℝ}
    {t ε : ℝ} {χ : Plane → ℝ}

private theorem cutoff_integ (hχ : Effective.Test punctured χ) :
    IntegrableOn (fun z => μ z ^ 2 * Q z (Effective.grad axes χ z)) punctured := by
  apply Integrable.integrableOn
  apply (integrableOn_iff_integrable_of_support_subset (s := tsupport χ) ?_).mp
  · have hc (R : Reflection) : ContinuousOn (ρ R) punctured :=
      fun _ hz => (Side.continuous_activity _ hz.1).continuousWithinAt
    have hm : ContinuousOn μ punctured :=
      ((hc .id).inf (hc .row)).inf ((hc .col).inf (hc .half))
    have hM : ContinuousOn (Radial.matrix Radial.stiffness) punctured :=
      continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun j =>
        (physical_model.analytic i j).continuousOn
    have hg : Continuous (Effective.grad axes χ) :=
      continuous_pi fun i => (hχ.1.continuous_fderiv (by simp)).clm_apply continuous_const
    have hq : Continuous (fun x : (Fin 2 → Fin 2 → ℝ) × Vec => Effective.quad x.1 x.2) := by
      unfold Effective.quad
      fun_prop
    exact (((hm.pow 2).mul (hq.comp_continuousOn (hM.prodMk hg.continuousOn))).mono
      hχ.2.2).integrableOn_compact hχ.2.1
  intro z hz
  by_contra h
  have he : fderiv ℝ χ z = 0 :=
    image_eq_zero_of_notMem_tsupport (fun hx => h (tsupport_fderiv_subset ℝ hx))
  have hg : Effective.grad axes χ z = 0 := by ext i; simp [Effective.grad,he]
  exact hz (by simp [hg])

theorem family.integral_le (h : family U b E) (ht : 0 < t) (he : 0 < ε)
    (hχ : Effective.Test punctured χ) (hc : ∀ z, χ z ∈ Icc 0 1) :
    (∫ z in tsupport χ, ρ .id z ^ 2 * Q z
      (field t (values U z) (b z) (χ z) (Effective.grad axes χ z))) ≤
    (1+ε) * (∫ z in punctured, Q z (adjusted t (values U z) (weighted z (b z)))) +
    ((1+1/ε)*(1/t)^2) * (∫ z in punctured, μ z ^ 2 * Q z (Effective.grad axes χ z)) := by
  let F (z : Plane) := ρ .id z ^ 2 * Q z
    (field t (values U z) (b z) (χ z) (Effective.grad axes χ z))
  let H (z : Plane) := (1+ε)*Q z (adjusted t (values U z) (weighted z (b z))) +
    ((1+1/ε)*(1/t)^2) * (μ z ^ 2 * Q z (Effective.grad axes χ z))
  have hH : IntegrableOn H punctured :=
    ((h.integ t).const_mul _).add ((cutoff_integ hχ).const_mul _)
  have hn : 0 ≤ᵐ[volume.restrict punctured] H := by
    filter_upwards [ae_restrict_mem open_punctured.measurableSet] with z hz
    exact add_nonneg (mul_nonneg (by positivity) (Q_nonneg hz _))
      (mul_nonneg (by positivity) (mul_nonneg (sq_nonneg _) (Q_nonneg hz _)))
  apply le_trans (b := ∫ z in punctured, H z)
  · by_cases hi : IntegrableOn F (tsupport χ)
    · exact (setIntegral_mono_on hi (hH.mono_set hχ.2.2) (isClosed_tsupport χ).measurableSet
        (fun z hz => field_le (hχ.2.2 hz) ht he (hc z) U (b z) _)).trans
        (setIntegral_mono_set hH hn (Eventually.of_forall fun _ hz => hχ.2.2 hz))
    exact (integral_undef hi).trans_le (integral_nonneg_of_ae hn)
  unfold H
  rw [integral_add ((h.integ t).const_mul _) ((cutoff_integ hχ).const_mul _),
    integral_const_mul,integral_const_mul]

end Recovery
end AlternatingHeight.Heat.UpperVariance

end

noncomputable section
/-! In the orientation where the two transformed slopes are both
at least one half, the elementary intensity bound costs at most
twice the distance of the slope to the nearest wall. -/

open ASM.Paper ASM.Paper.Surface
open Set Filter
open scoped Topology

namespace AlternatingHeight.Heat.UpperVariance
open Radial Effective.Rigid.Jet

local notation "a₀" => ASM.Paper.alpha

private theorem orientation (p : Plane) :
    ∃ R ∈ Reflection.rules, R.slope p = (1-(fold p).1,1-(fold p).2) := by
  rcases le_total p.1 (1-p.1) with h|h <;> rcases le_total p.2 (1-p.2) with k|k
  · exact ⟨.half,by simp [Reflection.rules],by simp [fold,Reflection.slope,min_eq_left h,min_eq_left k]⟩
  · exact ⟨.col,by simp [Reflection.rules],by simp [fold,Reflection.slope,min_eq_left h,min_eq_right k]⟩
  · exact ⟨.row,by simp [Reflection.rules],by simp [fold,Reflection.slope,min_eq_right h,min_eq_left k]⟩
  exact ⟨.id,by simp [Reflection.rules],by simp [fold,Reflection.slope,min_eq_right h,min_eq_right k]⟩

theorem μ_depth {z : Plane} (hz : z ∈ punctured) :
    μ z ≤ 2 * depth (grad candidate z) := by
  let p := grad candidate z
  obtain ⟨R,hR,he⟩ := orientation p
  have hp := SmoothGrid.liquid_regular hz.1
  have h := R.slope_mem hp.2.2
  refine (μ_le hR z).trans ?_
  rw [ρ,Torus.side_activity R hp]
  refine (Torus.intensity_bounds h).2.trans ?_
  let s := Torus.scale (R.slope p)
  have hs : s ≤ depth p := by
    simp only [s,Torus.scale,he,sub_sub_cancel,depth]
    exact min_le_left _ _
  have hn : 0 ≤ s := le_min (le_min (sub_nonneg.mpr h.1.2.le) (sub_nonneg.mpr h.2.2.le))
    (add_nonneg h.1.1.le h.2.1.le)
  have ht : depth p ≤ min (R.slope p).1 (R.slope p).2 := by
    have ha (u : ℝ) : min u (1-u) ≤ 1-min u (1-u) := by
      linarith [min_le_left u (1-u),min_le_right u (1-u)]
    rw [he]
    exact min_le_min (ha _) (ha _)
  rw [two_mul]
  refine add_le_add hs (le_trans ?_ hs)
  rw [div_le_iff₀ (lt_min h.1.1 h.2.1),sq]
  exact mul_le_mul_of_nonneg_left (hs.trans ht) hn

theorem μ_bound : ∃ C : ℝ, 0 < C ∧ ∀ p ∈ cylinder,
    μ (physical p) ≤ C * min p.2 1 := by
  obtain ⟨_,C,_,hC,h⟩ := depth_comparison
  have hu (p) (hp : p ∈ Radial.strip) : depth (Radial.sigma p) ≤ C * min p.2 1 := by
    rw [sigma_strip hp]
    exact (h _ hp).2
  refine ⟨2*C,by positivity,fun p hp => ?_⟩
  apply (μ_depth (physical_maps hp)).trans
  rw [physical_grad hp,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ two_pos.le
  refine sweep (P := fun q => depth (Radial.sigma q) ≤ C * min q.2 1) hu ?_ ?_ hp
  · intro q hq hs
    have hd : Continuous depth := by unfold depth fold; fun_prop
    have ht : Tendsto (fun t : ℝ => (t,q.2)) (𝓝[<] q.1) (𝓝 q) :=
      tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id.prodMk_nhds tendsto_const_nhds)
    apply le_of_tendsto ((hd.continuousAt.comp
      (sigma_analytic q hq.2).continuousAt).tendsto.comp ht)
    filter_upwards [Ioo_mem_nhdsLT (show -a₀ < q.1 by rw [hs]; linarith [pa])] with t ht'
    exact hu _ ⟨hq.2,ht'.1,ht'.2.trans_eq hs⟩
  intro p _
  rw [sigma_next]
  simp [advance,spin,depth,fold,min_comm]

end AlternatingHeight.Heat.UpperVariance

end

noncomputable section
/-! The radial variable is single-valued in physical coordinates,
including the midlines. Analyticity then follows by local inversion. -/

open ASM.Paper ASM.Paper.Bethe ASM.Paper.Surface ASM.Paper.Stationary
open Set Filter
open scoped Topology

namespace AlternatingHeight.Heat.UpperVariance
open Radial Effective.Rigid.Jet

local notation "a₀" => ASM.Paper.alpha

def order (z : Plane) : Plane :=
  (max (fold z).1 (fold z).2, min (fold z).1 (fold z).2)

def radius (z : Plane) :=
  let x := order z
  if x.1 = 1/2 then width (AlternatingHeight.grad candidate x).1 0 else (forward x).2

variable {z p q : Plane}

private theorem radius_strip (hp : p ∈ Radial.strip) : radius (physical p) = p.2 := by
  have h (q) (hq : q ∈ Radial.strip) : (physical q).1 < 1/2 ∧ (physical q).2 < 1/2 ∧
      (forward (physical q)).2 = q.2 := by
    rw [physical_strip hq,nw_inverse hq]
    exact ⟨(nw_maps hq).2.1,(nw_maps hq).2.2.2.1,rfl⟩
  obtain ⟨h₁,h₂,he⟩ := h p hp
  have hf : fold (physical p) = physical p := by
    rw [fold,min_eq_left (by linarith),min_eq_left (by linarith)]
  have ho : (order (physical p)).1 ≠ 1/2 := by
    rw [order,hf]
    exact (max_lt h₁ h₂).ne
  simp only [radius,ite_eq_right ho]
  simp only [order,hf]
  rcases le_total (physical p).2 (physical p).1 with hh|hh
  · rw [max_eq_left hh,min_eq_right hh]
    exact he
  rw [max_eq_right hh,min_eq_left hh]
  have hr : Radial.reverse p ∈ Radial.strip := ⟨hp.1,neg_lt_neg hp.2.2,neg_lt.mp hp.2.1⟩
  have ht := (h _ hr).2.2
  rw [physical_reverse_strip hp] at ht
  exact ht

theorem radius_chart (hp : p ∈ cylinder) : radius (physical p) = p.2 := by
  refine sweep (P := fun p => radius (physical p) = p.2) (fun _ => radius_strip) ?_ ?_ hp
  · rintro ⟨t,b⟩ h ht
    change t = a₀ at ht
    subst t
    have hb : 0 < b := h.2
    have he := physical_grad (show (a₀,b) ∈ cylinder from hb)
    rw [sigma_seam h rfl,physical_seam hb] at he
    have ho : order (1/2,mid b) = (1/2,mid b) := by
      have hu := (mid_mem hb).2
      simp only [order,fold,min_self,show (1:ℝ)-1/2 = 1/2 by norm_num,min_eq_left (show mid b ≤ 1-mid b by linarith),
        max_eq_left hu.le,min_eq_right hu.le]
    simp only [physical_seam hb,radius,ho,ite_true,he]
    exact width_eq (by rw [abs_zero]; positivity) hb rfl
  intro q hq
  have ho : order (1-(physical q).2,(physical q).1) = order (physical q) := by
    simp [order,fold,min_comm,max_comm]
  rw [physical_next hq,show (advance q).2 = q.2 by simp [advance]]
  simp only [radius,ho]

theorem radius_pos (hz : z ∈ punctured) : 0 < radius z := by
  obtain ⟨p,hp,rfl⟩ := physical_onto hz
  rw [radius_chart hp]
  exact hp

theorem radius_analytic : AnalyticOnNhd ℝ radius punctured := by
  apply source_analytic
  intro p hp
  apply (analyticAt_snd (𝕜 := ℝ) (p := p)).congr
  filter_upwards [cylinder_open.mem_nhds hp] with q hq
  exact (radius_chart hq).symm

end AlternatingHeight.Heat.UpperVariance

end

noncomputable section
/-! Four injective parameter rectangles cover each closed radial belt. -/

open ASM.Paper Set Filter
open scoped Topology

namespace AlternatingHeight.Heat.UpperVariance
open Radial Effective.Rigid.Jet

local notation "a₀" => ASM.Paper.alpha

def panel (a b : ℝ) := Icc (-a₀) a₀ ×ˢ Icc a b
def offset (k : ℕ) : Plane := (k*(2*a₀),0)
def chart (k : ℕ) (p : Plane) := physical (p + offset k)
def belt (a b : ℝ) := ⋃ k : Fin 4, chart k '' panel a b

variable {a b : ℝ} {p q z : Plane}

theorem shifted (k : ℕ) (hp : p ∈ cylinder) : p + offset k ∈ cylinder := by
  change 0 < p.2+0
  simpa using (show 0 < p.2 from hp)

theorem chart_zero (p : Plane) : chart 0 p = physical p := by rw [chart,show offset 0 = 0 by ext <;> simp [offset],add_zero]

theorem chart_next (k : ℕ) (hp : p ∈ cylinder) : chart (k+1) p = spin.symm (chart k p) := by
  have he : p + offset (k+1) = advance (p + offset k) := by ext <;> simp [offset,advance]; ring
  rw [chart,he,physical_next (shifted k hp)]
  rfl

theorem panel_sub (ha : 0 < a) : panel a b ⊆ cylinder := fun _ h => ha.trans_le h.2.1

theorem compact_panel (a b : ℝ) : IsCompact (panel a b) := isCompact_Icc.prod isCompact_Icc

private theorem seam_only (hp : p ∈ cylinder) (h : p.1 ∈ Icc (-a₀) a₀) :
    ((physical p).1 = 1/2 ↔ p.1 = a₀) ∧ ((physical p).2 = 1/2 ↔ p.1 = -a₀) := by
  obtain ⟨t,r⟩ := p
  change t ∈ Icc _ _ at h
  have hr : 0 < r := hp
  rcases h.1.eq_or_lt with ht|ht
  · subst t
    simp only [physical_opposite hr]
    simp only [(mid_mem hr).2.ne, show -a₀ ≠ a₀ by linarith [pa],iff_self,and_self]
  rcases h.2.eq_or_lt with he|he
  · subst t
    simp only [physical_seam hr]
    simp only [(mid_mem hr).2.ne,show a₀ ≠ -a₀ by linarith [pa],iff_self,and_self]
  have hu : (t,r) ∈ Radial.strip := ⟨hp,ht,he⟩
  have hv := nw_quarter (nw_maps hu)
  rw [physical_strip hu]
  simp only [hv.1.2.ne,hv.2.2.ne,ht.ne',he.ne,iff_self,and_self]

theorem chart_inj (k : ℕ) (ha : 0 < a) : InjOn (chart k) (panel a b) := by
  intro p hp q hq
  have hp' := panel_sub ha hp
  have hq' := panel_sub ha hq
  induction k with
  | succ k ih => simpa only [chart_next k hp',chart_next k hq',spin.symm.injective.eq_iff] using ih
  | zero =>
    rw [chart_zero,chart_zero]
    intro he
    have ht := seam_only hp' hp.1
    rw [he] at ht
    have hu := seam_only hq' hq.1
    have hh := congrArg radius he
    rw [radius_chart hp',radius_chart hq'] at hh
    rcases hp.1.1.eq_or_lt with h|h
    · exact Prod.ext (h.symm.trans (hu.2.mp (ht.2.mpr h.symm)).symm) hh
    rcases hp.1.2.eq_or_lt with h'|h'
    · exact Prod.ext (h'.trans (hu.1.mp (ht.1.mpr h')).symm) hh
    have h₁ : p ∈ Radial.strip := ⟨hp',h,h'⟩
    have h₂ : q ∈ Radial.strip := ⟨hq',
      lt_of_le_of_ne hq.1.1 (fun e => h.ne' (ht.2.mp (hu.2.mpr e.symm))),
      lt_of_le_of_ne hq.1.2 (fun e => h'.ne (ht.1.mp (hu.1.mpr e)))⟩
    rw [physical_strip h₁,physical_strip h₂] at he
    exact (nw_inverse h₁).symm.trans ((congrArg forward he).trans (nw_inverse h₂))

theorem compact_sector (k : ℕ) (ha : 0 < a) : IsCompact (chart k '' panel a b) :=
  (compact_panel a b).image_of_continuousOn fun _ hp =>
    ((physical_analytic _ (shifted k (panel_sub ha hp))).continuousAt.comp (f := fun x => x + offset k)
      (continuousAt_id.add continuousAt_const)).continuousWithinAt

theorem compact_belt (ha : 0 < a) : IsCompact (belt a b) :=
  isCompact_iUnion fun k => compact_sector k ha

theorem belt_sub (ha : 0 < a) : belt a b ⊆ punctured := by
  intro z hz
  obtain ⟨k,p,hp,rfl⟩ := mem_iUnion.mp hz
  exact physical_maps (shifted k (panel_sub ha hp))

private theorem rotated (ha : 0 < a) : spin.symm z ∈ belt a b ↔ z ∈ belt a b := by
  have h (k : Fin 4) {q} (hq : q ∈ panel a b) : chart (↑(k+1) : ℕ) q = spin.symm (chart k q) := by
    have ht := panel_sub ha hq
    fin_cases k
    · exact chart_next 0 ht
    · exact chart_next 1 ht
    · exact chart_next 2 ht
    change chart 0 q = spin.symm (chart 3 q)
    rw [chart_next 2 ht,chart_next 1 ht,chart_next 0 ht]
    simp [spin]
  constructor
  · intro hz
    obtain ⟨k,q,hq,he⟩ := mem_iUnion.mp hz
    refine mem_iUnion.mpr ⟨k-1,q,hq,spin.symm.injective ?_⟩
    rwa [← h _ hq,sub_add_cancel]
  intro hz
  obtain ⟨k,q,hq,rfl⟩ := mem_iUnion.mp hz
  exact mem_iUnion.mpr ⟨k+1,q,hq,h k hq⟩

theorem mem_belt (ha : 0 < a) (hz : z ∈ punctured) (hr : radius z ∈ Icc a b) :
    z ∈ belt a b := by
  obtain ⟨p,hp,rfl⟩ := physical_onto hz
  rw [radius_chart hp] at hr
  refine sweep (P := fun q => q.2 ∈ Icc a b → physical q ∈ belt a b) ?_ ?_ ?_ hp hr
  · exact fun q hq h => mem_iUnion.mpr ⟨0,q,⟨Ioo_subset_Icc_self hq.2,h⟩,chart_zero q⟩
  · intro q hq ht h
    exact mem_iUnion.mpr ⟨0,q,⟨by rw [ht]; exact right_mem_Icc.mpr (by linarith [pa]),h⟩,chart_zero q⟩
  intro q hq
  have he : physical (advance q) = spin.symm (physical q) := physical_next hq
  rw [he,rotated ha,show (advance q).2 = q.2 by simp [advance]]

end AlternatingHeight.Heat.UpperVariance

end

noncomputable section
/-! An integral with a bounded pullback over one radial belt. -/

open ASM.Paper Set MeasureTheory
open scoped Topology

namespace AlternatingHeight.Heat.UpperVariance
open Radial Effective.Rigid.Jet

local notation "a₀" => ASM.Paper.alpha

variable {a b C : ℝ} {f : Plane → ℝ}

theorem cover_bound {ι : Type} [Fintype ι] {A : ι → Set Plane} {S : Set Plane}
    (hi : IntegrableOn f S) (hs : MeasurableSet S) (hp : ∀ z ∈ S, 0 ≤ f z)
    (hm : ∀ i, MeasurableSet (A i)) (ha : ∀ i, A i ⊆ S)
    (hc : ∀ z ∈ S, f z ≠ 0 → ∃ i, z ∈ A i) :
    (∫ z in S, f z) ≤ ∑ i, ∫ z in A i, f z := by
  have hj (i) (_ : i ∈ Finset.univ) : Integrable ((A i).indicator f) (volume.restrict S) :=
    hi.indicator (hm i)
  calc
    _ ≤ ∫ z in S, ∑ i, (A i).indicator f z := by
      apply setIntegral_mono_on hi (integrable_finsetSum _ hj) hs
      intro z hz
      have hn (i) (_ : i ∈ Finset.univ) : 0 ≤ (A i).indicator f z := by
        by_cases h : z ∈ A i
        · rw [indicator_of_mem h]; exact hp z hz
        rw [indicator_of_notMem h]
      by_cases he : f z = 0
      · exact he.trans_le (Finset.sum_nonneg hn)
      obtain ⟨i,h⟩ := hc z hz he
      exact (indicator_of_mem h f).symm.trans_le (Finset.single_le_sum hn (Finset.mem_univ i))
    _ = _ := by
      rw [integral_finsetSum _ hj]
      exact Finset.sum_congr rfl fun i _ => by
        rw [setIntegral_indicator (hm i),inter_eq_right.mpr (ha i)]

private theorem panel_area (ha : 0 < a) : volume.real (panel a (2*a)) = 2*a₀*a := by
  rw [panel,Measure.volume_eq_prod,measureReal_def,Measure.prod_prod,ENNReal.toReal_mul,
    ← measureReal_def,← measureReal_def,Real.volume_real_Icc_of_le (neg_le_self pa.le),
    Real.volume_real_Icc_of_le (show a ≤ 2*a by linarith)]
  ring

theorem belt_bound (ha : 0 < a) (hi : IntegrableOn f punctured)
    (hp : ∀ z ∈ punctured, 0 ≤ f z)
    (hc : ∀ q ∈ Effective.Rigid.Jet.cylinder, q.2 ∈ Icc a (2*a) → (fderiv ℝ physical q).det * f (physical q) ≤ C) :
    (∫ z in belt a (2*a), f z) ≤ 8*a₀*a*C := by
  let S := panel a (2*a)
  have hs := (compact_panel a (2*a)).measurableSet
  have hu (k : Fin 4) : chart k '' S ⊆ belt a (2*a) := subset_iUnion (fun k : Fin 4 => chart k '' S) k
  have h (k : Fin 4) : (∫ z in chart k '' S, f z) ≤ 2*a₀*a*C := by
    let D (p : Plane) := fderiv ℝ physical (p + offset k)
    have hd (p) (hm : p ∈ S) : HasFDerivWithinAt (chart k) (D p) S p :=
      ((hasFDerivAt_comp_add_right _).mpr
        (physical_analytic _ (shifted k (panel_sub ha hm))).differentiableAt.hasFDerivAt).hasFDerivWithinAt
    have hf := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hs hd
      (chart_inj _ ha) f).mp (hi.mono_set ((hu k).trans (belt_sub ha)))
    have hg : IntegrableOn (fun _ => C) S :=
      integrableOn_const (compact_panel _ _).measure_lt_top.ne
    rw [integral_image_eq_integral_abs_det_fderiv_smul volume hs hd (chart_inj _ ha) f]
    refine (setIntegral_mono_on hf hg hs ?_).trans_eq ?_
    · intro p hm
      have hq := shifted k (panel_sub ha hm)
      rw [smul_eq_mul,abs_of_pos (physical_det hq)]
      exact hc _ hq (by simpa [offset] using hm.2)
    rw [setIntegral_const,panel_area ha,smul_eq_mul]
  refine (cover_bound (A := fun k : Fin 4 => chart k '' S) (hi.mono_set (belt_sub ha))
    (compact_belt ha).measurableSet (fun z hz => hp z (belt_sub ha hz))
    (fun k => (compact_sector _ ha).measurableSet) hu (fun _ hz _ => mem_iUnion.mp hz)).trans ?_
  refine (Finset.sum_le_sum fun k _ => h k).trans_eq ?_
  simp
  ring

end AlternatingHeight.Heat.UpperVariance

end

noncomputable section
/-! A radial bump with transitions on two disjoint dyadic intervals. -/

open Set
open scoped ContDiff

namespace AlternatingHeight.Heat.UpperVariance
open Effective.Rigid.Jet

def ramp : Gate := ⟨1,2,by norm_num⟩
def profile (a b t : ℝ) := ramp.step (t/a) - ramp.step (t/b)

variable {a b t M : ℝ}

theorem ramp_bound : ∃ M : ℝ, 0 < M ∧ ∀ x, |deriv ramp.step x| ≤ M := by
  have h : Continuous (deriv ramp.step) := ramp.smooth.continuous_deriv (by decide)
  obtain ⟨M,hM⟩ := (isCompact_Icc (a := (1:ℝ)) (b := 2)).exists_bound_of_continuousOn
    h.continuousOn
  refine ⟨max M 1,lt_of_lt_of_le one_pos (le_max_right ..),fun x => ?_⟩
  by_cases hx : deriv ramp.step x = 0
  · rw [hx,abs_zero]; exact zero_le_one.trans (le_max_right ..)
  rw [← Real.norm_eq_abs]
  exact (hM _ (Ioo_subset_Icc_self (ramp.band_of_ne hx))).trans (le_max_left ..)

private theorem ramp_smooth : ContDiff ℝ ∞ ramp.step :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)

theorem profile_smooth (a b : ℝ) : ContDiff ℝ ∞ (profile a b) :=
  (ramp_smooth.comp (contDiff_id.div_const a)).sub (ramp_smooth.comp (contDiff_id.div_const b))

variable (ha : 0 < a) (hab : 2*a ≤ b)
include ha hab

theorem profile_bounds (t : ℝ) (ht : 0 < t) : profile a b t ∈ Icc (0:ℝ) 1 := by
  refine ⟨sub_nonneg.mpr ?_,(sub_le_self _ (ramp.range _).1).trans (ramp.range _).2⟩
  apply Real.smoothTransition.monotone
  exact div_le_div_of_nonneg_right
    (sub_le_sub_right (div_le_div_of_nonneg_left ht.le ha (by linarith)) _)
    (sub_nonneg.mpr ramp.lt.le)

theorem profile_one (ht : t ∈ Icc (2*a) b) : profile a b t = 1 := by
  rw [profile,ramp.high ((le_div_iff₀ ha).mpr ht.1),
    ramp.low ((div_le_one (show 0 < b by linarith)).mpr ht.2),sub_zero]

theorem profile_mem (ht : profile a b t ≠ 0) : t ∈ Icc a (2*b) := by
  have hb : 0 < b := by linarith
  constructor
  · refine le_of_not_gt fun h => ht ?_
    rw [profile,ramp.low ((div_le_one ha).mpr h.le),
      ramp.low ((div_le_one hb).mpr (by linarith)),sub_self]
  refine le_of_not_gt fun h => ht ?_
  rw [profile,ramp.high ((le_div_iff₀ ha).mpr (show 2*a ≤ t by linarith)),
    ramp.high ((le_div_iff₀ hb).mpr h.le),sub_self]

omit ha hab in
private theorem profile_d (t : ℝ) :
    deriv (profile a b) t = deriv ramp.step (t/a)/a - deriv ramp.step (t/b)/b := by
  have h (r : ℝ) : HasDerivAt (fun t => ramp.step (t/r)) (deriv ramp.step (t/r)/r) t := by
    simpa only [Function.comp_def,id_eq,mul_one_div] using
      ((ramp.smooth.differentiable (by decide) _).hasDerivAt.comp t
        ((hasDerivAt_id t).div_const r))
  exact ((h a).sub (h b)).deriv

omit ha hab in
private theorem ramp_mem {r : ℝ} (hr : 0 < r) (h : deriv ramp.step (t/r) ≠ 0) :
    t ∈ Ioo r (2*r) := by
  have hh := ramp.band_of_ne h
  exact ⟨(one_lt_div hr).mp hh.1,(div_lt_iff₀ hr).mp hh.2⟩

theorem profile_d_mem (ht : deriv (profile a b) t ≠ 0) :
    t ∈ Icc a (2*a) ∨ t ∈ Icc b (2*b) := by
  by_cases h : deriv ramp.step (t/a) = 0
  · right
    exact Ioo_subset_Icc_self (ramp_mem (by linarith) (fun he => ht (by rw [profile_d,h,he]; simp)))
  exact .inl (Ioo_subset_Icc_self (ramp_mem ha h))

theorem profile_d_low (hM : ∀ x, |deriv ramp.step x| ≤ M) (ht : t ∈ Icc a (2*a)) :
    |deriv (profile a b) t| ≤ M/a := by
  have h : deriv ramp.step (t/b) = 0 := by
    by_contra hh
    exact (ht.2.trans hab).not_gt (ramp_mem (by linarith) hh).1
  rw [profile_d,h,zero_div,sub_zero,abs_div,abs_of_pos ha]
  exact div_le_div_of_nonneg_right (hM _) ha.le

theorem profile_d_high (hM : ∀ x, |deriv ramp.step x| ≤ M) (ht : t ∈ Icc b (2*b)) :
    |deriv (profile a b) t| ≤ M/b := by
  have hb : 0 < b := by linarith
  have h : deriv ramp.step (t/a) = 0 := by
    by_contra hh
    exact (hab.trans ht.1).not_gt (ramp_mem ha hh).2
  rw [profile_d,h,zero_div,zero_sub,abs_neg,abs_div,abs_of_pos hb]
  exact div_le_div_of_nonneg_right (hM _) hb.le

end AlternatingHeight.Heat.UpperVariance
