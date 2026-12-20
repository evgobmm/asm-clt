module

public import ASMCLT.Heat.UpperProfile

@[expose] public section

noncomputable section
/-! The pullback energy of a smooth compact radial test is exactly
the conductivity times the square of its radial derivative. -/

open Set Filter
open scoped Topology ContDiff Classical

namespace AlternatingHeight.Heat.UpperVariance
open Radial Effective.Rigid Effective.Rigid.Jet

def cutoff (a b : ℝ) := punctured.indicator (profile a b ∘ radius)

def cost (a b : ℝ) (z : Plane) := μ z ^ 2 * Effective.quad (matrix Radial.stiffness z)
  (Effective.grad axes (cutoff a b) z)

variable {a b : ℝ} {p z : Plane} (ha : 0 < a) (hab : 2*a ≤ b)
include ha hab

theorem cutoff_test : Effective.Test punctured (cutoff a b) := by
  have hk : tsupport (cutoff a b) ⊆ belt a (2*b) := by
    refine closure_minimal ?_ (compact_belt ha).isClosed
    intro z hz
    by_cases hx : z ∈ punctured
    · apply mem_belt ha hx
      exact profile_mem ha hab fun h => hz ((indicator_of_mem hx _).trans h)
    exact (hz (indicator_of_notMem hx _)).elim
  have hs := hk.trans (belt_sub ha)
  refine ⟨contDiff_iff_contDiffAt.mpr ?_,
    (compact_belt ha).of_isClosed_subset (isClosed_tsupport _) hk,hs⟩
  intro z
  by_cases hx : z ∈ punctured
  · apply ((profile_smooth a b).contDiffAt.comp z
      (radius_analytic z hx).contDiffAt).congr_of_eventuallyEq
    filter_upwards [open_punctured.mem_nhds hx] with w hw
    exact indicator_of_mem hw _
  have ht : z ∉ tsupport (cutoff a b) := fun h => hx (hs h)
  apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
  filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds ht] with x hx
  exact image_eq_zero_of_notMem_tsupport hx

theorem cutoff_range (z : Plane) : cutoff a b z ∈ Icc (0:ℝ) 1 := by
  by_cases hz : z ∈ punctured
  · rw [cutoff,indicator_of_mem hz]
    exact profile_bounds ha hab _ (radius_pos hz)
  rw [cutoff,indicator_of_notMem hz]
  exact left_mem_Icc.mpr zero_le_one

theorem cost_pull (hp : p ∈ cylinder) :
    (fderiv ℝ physical p).det * cost a b (physical p) =
      rho p * (μ (physical p) * |deriv (profile a b) p.2|)^2 := by
  let v : Plane → ℝ := profile a b ∘ Prod.snd
  have hh : cutoff a b ∘ physical =ᶠ[𝓝 p] v := by
    filter_upwards [cylinder_open.mem_nhds hp] with q hq
    simp only [cutoff,v,Function.comp_apply,indicator_of_mem (show physical q ∈ punctured from physical_maps hq),radius_chart hq]
  have hd := (physical_analytic _ hp).differentiableAt
  have hc := (cutoff_test ha hab).1.differentiable (by simp) (physical p)
  have hm : Isothermal (Radial.stiffness (physical p)) (fderiv ℝ physical p) (rho p) := by
    rw [Radial.stiffness,physical_grad hp]
    exact physical_metric hp
  have ht := pull_action (flux axes (matrix Radial.stiffness) (cutoff a b)) hd hc hh
  unfold action at ht
  rw [pull_flux (B := Radial.stiffness) (Φ := physical) (ρ := rho) hm hd hc hh] at ht
  have hv : fderiv ℝ v p =
      deriv (profile a b) p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ :=
    (((profile_smooth a b).differentiable (by simp) _).hasDerivAt.comp_hasFDerivAt
      p hasFDerivAt_snd).fderiv
  rw [mul_pow,sq_abs]
  simp only [cost,Effective.quad,Fin.sum_univ_two,current,flux,d,Effective.grad,hv,
    axes,Module.Basis.finTwoProd_zero,Module.Basis.finTwoProd_one,smul_apply,smul_eq_mul,
    show ∀ z, ContinuousLinearMap.snd ℝ ℝ ℝ z = z.2 by intro; rfl] at ht ⊢
  linear_combination -(μ (physical p))^2 * ht

theorem cost_nonneg (z : Plane) (hz : z ∈ punctured) : 0 ≤ cost a b z := by
  obtain ⟨p,hp,rfl⟩ := physical_onto hz
  apply nonneg_of_mul_nonneg_right _ (physical_det hp)
  rw [cost_pull ha hab hp]
  exact mul_nonneg (conductivity.pos _ hp).le (sq_nonneg _)

theorem cost_mem (hz : z ∈ punctured) (hc : cost a b z ≠ 0) :
    z ∈ belt a (2*a) ∨ z ∈ belt b (2*b) := by
  obtain ⟨p,hp,rfl⟩ := physical_onto hz
  have hd : deriv (profile a b) p.2 ≠ 0 := by
    intro h
    apply (mul_ne_zero (physical_det hp).ne' hc)
    rw [cost_pull ha hab hp,h]
    simp
  apply (profile_d_mem ha hab hd).imp
  · exact fun h => mem_belt ha hz (by rw [radius_chart hp]; exact h)
  exact fun h => mem_belt (by linarith) hz (by rw [radius_chart hp]; exact h)

end AlternatingHeight.Heat.UpperVariance

end

noncomputable section
/-! The minimum activity has zero weighted capacity at both ends.
The lower transition costs O(a), and the upper costs O(1/b). -/

open ASM.Paper Set MeasureTheory

namespace AlternatingHeight.Heat.UpperVariance
open Radial

local notation "a₀" => ASM.Paper.alpha

private theorem capacity : ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ a b : ℝ, 0 < a → 2*a ≤ b →
    (∫ z in punctured, cost a b z) ≤ A*a + B/b := by
  obtain ⟨C,hC,hμ⟩ := μ_bound
  obtain ⟨M,hM,hr⟩ := ramp_bound
  have hh := pa
  refine ⟨8*a₀*(Real.pi*(2*C*M)^2),8*a₀*(Real.pi*(C*M)^2),by positivity,by positivity,
    fun a b ha hab => ?_⟩
  have hb : 0 < b := by linarith
  by_cases hi : IntegrableOn (cost a b) punctured
  swap
  · rw [integral_undef hi]
    positivity
  have hp := cost_nonneg ha hab
  have h₁ : (∫ z in belt a (2*a), cost a b z) ≤ 8*a₀*a*(Real.pi*(2*C*M)^2) := by
    apply belt_bound ha hi hp
    intro q hq ht
    rw [cost_pull ha hab hq]
    have hn := (μ_pos (physical_maps hq)).le
    refine mul_le_mul (weight_bounds (show 0 < q.2 from hq).le).2
      (pow_le_pow_left₀ (by positivity) ?_ 2) (sq_nonneg _) Real.pi_pos.le
    have hm := (hμ q hq).trans (mul_le_mul_of_nonneg_left ((min_le_left ..).trans ht.2) hC.le)
    exact (mul_le_mul hm (profile_d_low ha hab hr ht) (abs_nonneg _) (by positivity)).trans_eq
      (by field_simp)
  have h₂ : (∫ z in belt b (2*b), cost a b z) ≤ 8*a₀*b*(Real.pi*(C*M/b)^2) := by
    apply belt_bound hb hi hp
    intro q hq ht
    rw [cost_pull ha hab hq]
    have hn := (μ_pos (physical_maps hq)).le
    refine mul_le_mul (weight_bounds (show 0 < q.2 from hq).le).2
      (pow_le_pow_left₀ (by positivity) ?_ 2) (sq_nonneg _) Real.pi_pos.le
    have hm := (hμ q hq).trans (mul_le_of_le_one_right hC.le (min_le_right ..))
    exact (mul_le_mul hm (profile_d_high ha hab hr ht) (abs_nonneg _) hC.le).trans_eq
      (by ring)
  let S (i : Bool) := if i then belt a (2*a) else belt b (2*b)
  have hs (i) : MeasurableSet (S i) := by
    cases i
    · exact (compact_belt hb).measurableSet
    exact (compact_belt ha).measurableSet
  have hu (i) : S i ⊆ punctured := by
    cases i
    · exact belt_sub hb
    exact belt_sub ha
  refine (cover_bound hi open_punctured.measurableSet hp hs hu ?_).trans ?_
  · intro z hz he
    rcases cost_mem ha hab hz he with h|h
    · exact ⟨true,h⟩
    exact ⟨false,h⟩
  rw [Fintype.sum_bool]
  exact (add_le_add h₁ h₂).trans_eq (by field_simp)

theorem common_cutoff (K : Set Plane) (hK : IsCompact K) (hs : K ⊆ punctured)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ χ : Plane → ℝ, Effective.Test punctured χ ∧ (∀ z, χ z ∈ Icc 0 1) ∧
      EqOn χ 1 K ∧ (∫ z in punctured, μ z ^ 2 * Effective.quad (matrix Radial.stiffness z)
        (Effective.grad axes χ z)) ≤ ε := by
  obtain ⟨A,B,hA,hB,h⟩ := capacity
  let T := insert (1:ℝ) (radius '' K)
  have hk : IsCompact T :=
    (hK.image_of_continuousOn (radius_analytic.continuousOn.mono hs)).insert _
  obtain ⟨x,hx,hl⟩ := hk.exists_isMinOn (insert_nonempty ..) continuousOn_id
  obtain ⟨y,_,hu⟩ := hk.exists_isMaxOn (insert_nonempty ..) continuousOn_id
  have hx' : 0 < x := by
    rcases hx with rfl | ⟨z,hz,rfl⟩
    · exact one_pos
    exact radius_pos (hs hz)
  let a := min (x/2) (ε/2/A)
  let b := max (max (2*a) y) (B/(ε/2))
  have ha : 0 < a := by unfold a; positivity
  have hab : 2*a ≤ b := (le_max_left ..).trans (le_max_left ..)
  have hb : 0 < b := by linarith
  refine ⟨cutoff a b,cutoff_test ha hab,cutoff_range ha hab,?_,(h a b ha hab).trans ?_⟩
  · intro z hz
    have ht : radius z ∈ T := mem_insert_of_mem _ (mem_image_of_mem _ hz)
    rw [cutoff,indicator_of_mem (hs hz),Function.comp_apply]
    have hm : a ≤ x/2 := min_le_left ..
    exact profile_one ha hab ⟨(show 2*a ≤ x by linarith).trans (hl ht),
      (show radius z ≤ y from hu ht).trans ((le_max_right ..).trans (le_max_left ..))⟩
  have h₁ : A*a ≤ ε/2 := (le_div_iff₀' hA).mp (min_le_right ..)
  have h₂ : B/b ≤ ε/2 := (div_le_iff₀ hb).mpr ((div_le_iff₀' (half_pos hε)).mp (le_max_right ..))
  exact (add_le_add h₁ h₂).trans_eq (add_halves _)

end AlternatingHeight.Heat.UpperVariance

end

noncomputable section
/-! Recovery of the Dirichlet variational principle from four local readings.
Approximate simultaneously, cut off with respect to the minimum activity,
then remove the joint truncation. -/

open ASM.Paper ASM.Paper.Surface Set MeasureTheory Filter
open scoped Topology Classical ContDiff

namespace AlternatingHeight.Heat.UpperVariance
open Radial Effective.Rigid

namespace Recovery
variable {b : Plane → Gradients} {χ : Plane → ℝ} {t : ℝ}

variable {U : Plane → ℝ} {E : ℝ}

private theorem linear_eq (f : Test) (hf : tsupport (extend f) ⊆ punctured)
    (h1 : EqOn χ 1 (tsupport (extend f))) (t : ℝ) (U : Plane → ℝ) :
    (∫ z in tsupport χ, extend f z * (ρ .id z * (χ z * cut t (values U z)))) =
      ∫ z, extend f z * U z * theta t (values U z) := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun z hz => by simp [image_eq_zero_of_notMem_tsupport hz])]
  apply integral_congr_ae
  filter_upwards with z
  by_cases hz : z ∈ tsupport (extend f)
  · rw [show χ z = 1 from h1 hz,one_mul,ρ_cut (hf hz),mul_assoc]
  · simp [image_eq_zero_of_notMem_tsupport hz]

private theorem remove_cut {A B C t : ℝ}
    (h : ∀ ε : ℝ, 0 < ε →
      A - ((1+ε)*B + ((1+1/ε)*(1/t)^2)*ε^2) ≤ C) : A - B ≤ C := by
  have hl : Continuous (fun ε : ℝ => A - ((1+ε)*B + (1/t)^2*(ε^2+ε))) := by fun_prop
  have hp := (hl.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  simp only [show (0:ℝ)^2=0 by norm_num,add_zero,mul_zero,one_mul] at hp
  apply le_of_tendsto hp
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε' : 0 < ε := hε
  rw [show (1/t)^2*(ε^2+ε) = ((1+1/ε)*(1/t)^2)*ε^2 by
    rw [mul_comm (1+1/ε),mul_assoc]; congr 1
    field_simp]
  exact h ε hε'

private theorem family.truncated (h : family U b E) (f : Test)
    (hf : tsupport (extend f) ⊆ punctured) (ht : 0 < t) :
    2 * (∫ z, extend f z * U z * theta t (values U z)) -
      (∫ z in punctured, Q z (adjusted t (values U z) (weighted z (b z)))) ≤ dirichlet f := by
  apply remove_cut (t := t)
  intro ε he
  have hk := compact_square.of_isClosed_subset (isClosed_tsupport (extend f))
    (hf.trans (sdiff_subset.trans liquid_subset))
  obtain ⟨χ,hχ,hc,h1,hd⟩ := common_cutoff _ hk hf (pow_pos he 2)
  obtain ⟨A⟩ := h.approx hχ.2.1 hχ.2.2
  have hg := A.ground f ht hχ hc
  rw [linear_eq f hf h1] at hg
  exact le_trans (sub_le_sub_left ((h.integral_le ht he hχ hc).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hd (by positivity)))) _) hg

theorem family.recover (h : family U b E) (f : Test)
    (hu : Integrable (fun z => extend f z * U z))
    (hf : tsupport (extend f) ⊆ punctured) :
    2 * (∫ z, extend f z * U z) - E ≤ dirichlet f := by
  refine (sub_le_sub_left (h ref).bound _).trans ?_
  apply le_of_tendsto (((h.linear f hu hf).const_mul 2).sub h.limit)
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact h.truncated f hf ht

end Recovery

open Recovery

theorem recovery (f : Test) {U : Plane → ℝ} {E : ℝ}
    (hu : Integrable (fun z => extend f z * U z))
    (hf : tsupport (extend f) ⊆ punctured)
    (hr : ∀ R ∈ Reflection.rules, ∃ V, Reading punctured (ρ R) U V E) :
    2 * (∫ z, extend f z * U z) - E ≤ dirichlet f := by
  choose V hV using fun i : Dir => hr i.val i.property
  have h : family U (fun z i => V i z) E := hV
  exact h.recover f hu hf

end AlternatingHeight.Heat.UpperVariance
