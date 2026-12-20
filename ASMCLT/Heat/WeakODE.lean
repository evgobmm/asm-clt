module

public import ASMCLT.Heat.RecoveryWedge
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Support
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

@[expose] public section

noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ContDiff
namespace AlternatingHeight.Heat.Effective.WeakODE

section
/-! Compact tests on the positive half-line. A test is a derivative
of another test if its integral vanishes. -/

abbrev U := Ioi (0:ℝ)

variable {f g σ : ℝ → ℝ}

theorem diff (hf : Test U f) : Test U (deriv f) :=
  ⟨(contDiff_infty_iff_deriv.mp hf.1).2,hf.2.1.deriv,tsupport_deriv_subset.trans hf.2.2⟩

theorem analytic_mul (hσ : AnalyticOnNhd ℝ σ U) (hf : Test U f) : Test U (σ*f) := by
  refine ⟨contDiff_iff_contDiffAt.mpr ?_,hf.2.1.mul_left,tsupport_mul_subset_right.trans hf.2.2⟩
  intro z
  by_cases hz : z ∈ tsupport f
  · exact (hσ z (hf.2.2 hz)).contDiffAt.mul hf.1.contDiffAt
  apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
  filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds hz] with x hx
  simp [show f x = 0 from image_eq_zero_of_notMem_tsupport hx]

theorem comb (hf : Test U f) (hg : Test U g) (b : ℝ) : Test U (fun x => f x - b*g x) :=
  hf.sub (analytic_mul (σ := fun _ => b) (fun _ _ => analyticAt_const) hg)

theorem enclose (hf : Test U f) :
    ∃ a b : ℝ, 0 < a ∧ a ≤ b ∧ tsupport f ⊆ Ioo a b := by
  let K := insert 1 (tsupport f)
  have hk : IsCompact K := IsCompact.insert hf.2.1 1
  have hn : K.Nonempty := ⟨1,mem_insert ..⟩
  obtain ⟨a,ha,hm⟩ := hk.exists_isMinOn hn continuous_id.continuousOn
  obtain ⟨b,hb,hl⟩ := hk.exists_isMaxOn hn continuous_id.continuousOn
  have ha' : 0 < a := (insert_subset (show (1:ℝ) ∈ U from (zero_lt_one : (0:ℝ)<1)) hf.2.2) ha
  have he : a ≤ b := hm hb
  refine ⟨a/2,b+1,half_pos ha',by linarith,?_⟩
  intro x hx
  have hx' : x ∈ K := mem_insert_of_mem 1 hx
  exact ⟨(half_lt_self ha').trans_le (hm hx'),lt_of_le_of_lt (hl hx') (lt_add_one _)⟩

theorem primitive_test (hf : Test U f) (hz : ∫ x, f x = 0) :
    ∃ F : ℝ → ℝ, Test U F ∧ deriv F = f := by
  obtain ⟨a,b,ha,hab,hs⟩ := enclose hf
  let F (x : ℝ) := ∫ y in a..x, f y
  have hc := hf.1.continuous
  have hd (x : ℝ) : HasDerivAt F (f x) x :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable ..)
      (hc.stronglyMeasurableAtFilter ..) hc.continuousAt
  have he : deriv F = f := funext fun x => (hd x).deriv
  have hm : (∫ y in a..b, f y) = 0 := by
    rw [intervalIntegral.integral_of_le hab,integral_Ioc_eq_integral_Ioo,
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx =>
        image_eq_zero_of_notMem_tsupport fun h => hx (hs h)),hz]
  have hu : tsupport F ⊆ Icc a b := by
    apply closure_minimal _ isClosed_Icc
    intro x hx
    change F x ≠ 0 at hx
    have van {c d : ℝ} (hcd : c ≤ d) (h : d ≤ a ∨ b ≤ c) : (∫ y in c..d, f y) = 0 := by
      refine Eq.trans (intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) ?_)
        intervalIntegral.integral_zero
      rw [uIcc_of_le hcd]
      exact fun y hy => image_eq_zero_of_notMem_tsupport fun ht =>
        (h.elim (fun e => not_lt_of_ge (hy.2.trans e) (hs ht).1)
          (fun e => not_lt_of_ge (e.trans hy.1) (hs ht).2))
    constructor
    · by_contra! h
      exact hx (by unfold F; rw [intervalIntegral.integral_symm,van h.le (Or.inl le_rfl),neg_zero])
    by_contra! h
    apply hx
    unfold F
    rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable a b)
      (hc.intervalIntegrable b x),hm,van h.le (Or.inr le_rfl),zero_add]
  refine ⟨F,⟨contDiff_infty_iff_deriv.mpr ⟨fun x => (hd x).differentiableAt,he.symm ▸ hf.1⟩,
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) hu,fun x hx => ha.trans_le (hu hx).1⟩,he⟩
end

section
/-! Integrating continuous data against tests on the positive half-line.
The derivative identity needs differentiability only on the test support. -/

variable {u v f g : ℝ → ℝ}

def eval (u f : ℝ → ℝ) := ∫ x, u x * f x

theorem integrable (hu : ContinuousOn u U) (hf : Test U f) :
    Integrable (fun x => u x * f x) := by
  apply (integrableOn_iff_integrable_of_support_subset (s := tsupport f) ?_).mp
  · exact ((hu.mono hf.2.2).mul hf.1.continuous.continuousOn).integrableOn_compact
      hf.2.1
  intro x hx
  exact subset_tsupport f (right_ne_zero_of_mul hx)

theorem eval_comb (hu : ContinuousOn u U) (hf : Test U f) (hg : Test U g) (b : ℝ) :
    eval u (fun x => f x - b*g x) = eval u f - b*eval u g := by
  simp only [eval,mul_sub,mul_left_comm (u _) b]
  rw [integral_sub (integrable hu hf) ((integrable hu hg).const_mul _),integral_const_mul]

theorem eq_zero (hu : ContinuousOn u U) (h : ∀ f, Test U f → eval u f = 0) :
    ∀ x ∈ U, u x = 0 := by
  have he : u =ᵐ[volume.restrict U] (fun _ => 0) := by
    refine (ae_restrict_iff' measurableSet_Ioi).mpr
      (isOpen_Ioi.ae_eq_zero_of_integral_contDiff_smul_eq_zero
        (hu.locallyIntegrableOn measurableSet_Ioi) ?_)
    intro f hc hs ht
    simpa only [smul_eq_mul,mul_comm,eval] using h f ⟨hc,hs,ht⟩
  exact fun _ hx => Measure.eqOn_open_of_ae_eq he isOpen_Ioi hu continuousOn_const hx

theorem nonzero_test : ∃ g : ℝ → ℝ, Test U g ∧ (∫ x, g x) ≠ 0 := by
  by_contra! h
  have hh : ∀ x ∈ U, (1:ℝ) = 0 := eq_zero (u := fun _ => 1) continuousOn_const
    (fun f hf => by simpa [eval] using h f hf)
  exact one_ne_zero (hh 1 (zero_lt_one : (0:ℝ) < 1))

theorem constant_action (T : (ℝ → ℝ) → ℝ)
    (hl : ∀ f g, Test U f → Test U g → ∀ b : ℝ, T (fun x => f x - b*g x) = T f - b*T g)
    (hd : ∀ f, Test U f → T (deriv f) = 0) :
    ∃ c : ℝ, ∀ f, Test U f → T f = c * ∫ x, f x := by
  obtain ⟨g,hg,hi⟩ := nonzero_test
  refine ⟨T g / (∫ x, g x),fun f hf => ?_⟩
  let b := (∫ x, f x)/(∫ x, g x)
  have hz : (∫ x, f x - b*g x) = 0 := by
    rw [integral_sub (hf.1.continuous.integrable_of_hasCompactSupport hf.2.1)
      ((hg.1.continuous.integrable_of_hasCompactSupport hg.2.1).const_mul b),
      integral_const_mul]
    unfold b
    rw [div_mul_cancel₀ _ hi,sub_self]
  obtain ⟨F,hF,he⟩ := primitive_test (comb hf hg b) hz
  have h := hd F hF
  rw [he,hl f g hf hg] at h
  rw [sub_eq_zero.mp h]
  unfold b
  ring

theorem primitive (hv : ContinuousOn v U) :
    ∃ V : ℝ → ℝ, ∀ x ∈ U, HasDerivAt V (v x) x := by
  refine ⟨fun x => ∫ y in (1:ℝ)..x, v y,fun x hx => ?_⟩
  have hs : Set.uIcc (1:ℝ) x ⊆ U :=
    fun y hy => lt_of_lt_of_le (lt_min zero_lt_one hx) hy.1
  exact intervalIntegral.integral_hasDerivAt_right (hv.mono hs |>.intervalIntegrable)
    (hv.stronglyMeasurableAtFilter isOpen_Ioi x hx) (hv.continuousAt (isOpen_Ioi.mem_nhds hx))

theorem parts (hv : ContinuousOn v U) (hd : ∀ x ∈ U, HasDerivAt u (v x) x)
    (hf : Test U f) : eval u (deriv f) = -eval v f := by
  have hu : ContinuousOn u U := fun x hx => (hd x hx).continuousAt.continuousWithinAt
  have he : (fun x => deriv u x * f x) = fun x => v x * f x := by
    ext x
    by_cases hx : x ∈ tsupport f
    · rw [(hd x (hf.2.2 hx)).deriv]
    simp [image_eq_zero_of_notMem_tsupport hx]
  have hi : Integrable (fun x => deriv u x * f x) := by rw [he]; exact integrable hv hf
  unfold eval
  rw [← he]
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (v := (1:ℝ)) (f := u) (g := f)
    hi (integrable hu (diff hf)) (integrable hu hf)
    (fun x hx => (hd x (hf.2.2 hx)).differentiableAt) (fun x _ => hf.1.differentiable (by simp) x)

theorem constant (hu : ContinuousOn u U) (h : ∀ f, Test U f → eval u (deriv f) = 0) :
    ∃ c : ℝ, ∀ x ∈ U, u x = c := by
  obtain ⟨c,hc⟩ := constant_action (eval u) (fun _ _ hf hg => eval_comb hu hf hg) h
  have he : ∀ x ∈ U, u x - c = 0 := by
    refine eq_zero (u := fun x => u x - c) (hu.sub continuousOn_const) ?_
    intro f hf
    simp only [eval,sub_mul]
    rw [integral_sub (integrable hu hf)
      ((hf.1.continuous.integrable_of_hasCompactSupport hf.2.1).const_mul c),integral_const_mul]
    exact sub_eq_zero.mpr (hc f hf)
  exact ⟨c,fun x hx => sub_eq_zero.mp (he x hx)⟩

theorem has_deriv (hu : ContinuousOn u U) (hv : ContinuousOn v U)
    (h : ∀ f, Test U f → eval u (deriv f) = -eval v f) :
    ∀ x ∈ U, HasDerivAt u (v x) x := by
  obtain ⟨V,hV⟩ := primitive hv
  have hc : ContinuousOn V U := fun x hx => (hV x hx).continuousAt.continuousWithinAt
  obtain ⟨c,he⟩ := constant (u := fun x => u x - V x) (hu.sub hc) (by
    intro f hf
    simp only [eval,sub_mul]
    rw [integral_sub (integrable hu (diff hf)) (integrable hc (diff hf))]
    exact sub_eq_zero.mpr ((h f hf).trans (parts hv hV hf).symm))
  intro x hx
  apply ((hV x hx).add_const c).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
  exact (sub_eq_iff_eq_add'.mp (he y hy))
end

end AlternatingHeight.Heat.Effective.WeakODE

end

noncomputable section
/-! A continuous weak solution of the weighted second-order equation
on the half-line has a continuously differentiable flux. -/

open Set Filter MeasureTheory
open scoped Classical Topology ContDiff

namespace AlternatingHeight.Heat.Effective
namespace WeakODE

variable {σ Z Q : ℝ → ℝ}

private theorem deriv_comb {f g : ℝ → ℝ} (hf : Test U f) (hg : Test U g) (b : ℝ) :
    deriv (fun x => f x - b*g x) = fun x => deriv f x - b * deriv g x := by
  funext x
  exact (((hf.1.differentiable (by simp) x).hasDerivAt).sub
    (((hg.1.differentiable (by simp) x).hasDerivAt).const_mul b)).deriv

private theorem flux (hσ : AnalyticOnNhd ℝ σ U) (hz : ContinuousOn Z U)
    (hq : ContinuousOn Q U)
    (hw : ∀ f, Test U f → eval Z (deriv (σ * deriv f)) + eval Q (deriv f) = 0) :
    ∃ c : ℝ, ∀ g, Test U g → eval Z (deriv (σ*g)) + eval Q g = c * ∫ x, g x := by
  refine constant_action (fun g => eval Z (deriv (σ*g)) + eval Q g) ?_ hw
  intro f g hf hg b
  have he : σ * (fun x => f x - b*g x) = (fun x => (σ*f) x - b*(σ*g) x) := by
    funext x
    simp only [Pi.mul_apply]
    ring
  have hu := analytic_mul hσ hf
  have hv := analytic_mul hσ hg
  rw [he,deriv_comb hu hv,eval_comb hz (diff hu) (diff hv),eval_comb hq hf hg]
  ring

private theorem invert (hσ : AnalyticOnNhd ℝ σ U) (hp : ∀ x ∈ U, 0 < σ x)
    (hz : ContinuousOn Z U) (hq : ContinuousOn Q U) {c : ℝ}
    (hc : ∀ g, Test U g → eval Z (deriv (σ*g)) + eval Q g = c * ∫ x, g x) :
    ∀ x ∈ U, HasDerivAt Z ((σ x)⁻¹ * (Q x - c)) x := by
  have hu : AnalyticOnNhd ℝ (fun x => (σ x)⁻¹) U :=
    fun x hx => (hσ x hx).inv (hp x hx).ne'
  apply has_deriv hz (hu.continuousOn.mul (hq.sub continuousOn_const))
  intro f hf
  let g := (fun x => (σ x)⁻¹) * f
  have hg : Test U g := analytic_mul hu hf
  have he : σ * g = f := by
    ext x
    by_cases hx : x ∈ tsupport f
    · rw [Pi.mul_apply,show g x = (σ x)⁻¹ * f x from rfl,mul_inv_cancel_left₀ (hp _ (hf.2.2 hx)).ne']
    simp [g,image_eq_zero_of_notMem_tsupport hx]
  have ht := hc g hg
  rw [he] at ht
  have hm : eval (fun x => (σ x)⁻¹ * (Q x-c)) f = eval Q g - c * ∫ x, g x := by
    unfold eval
    rw [← integral_const_mul,← integral_sub (integrable hq hg)
      ((hg.1.continuous.integrable_of_hasCompactSupport hg.2.1).const_mul c)]
    apply integral_congr_ae
    filter_upwards with x
    simp only [g,Pi.mul_apply]
    ring
  change eval Z (deriv f) = -eval (fun x => (σ x)⁻¹ * (Q x-c)) f
  rw [hm]
  linarith only [ht]

end WeakODE

theorem weak_ode {σ Z : ℝ → ℝ} {r : ℝ}
    (hσ : AnalyticOnNhd ℝ σ (Ioi 0)) (hp : ∀ y > 0, 0 < σ y)
    (hz : ContinuousOn Z (Ioi 0))
    (hw : ∀ φ, Test (Ioi 0) φ →
      (∫ y, Z y * (deriv (σ * deriv φ) y - r^2 * σ y * φ y)) = 0) :
    ∃ W : ℝ → ℝ, ∀ y > 0,
      HasDerivAt Z ((σ y)⁻¹ * W y) y ∧ HasDerivAt W (r^2 * σ y * Z y) y := by
  let V (y : ℝ) := r^2 * σ y * Z y
  have hv : ContinuousOn V (Ioi 0) := (continuousOn_const.mul hσ.continuousOn).mul hz
  obtain ⟨Q,hQ⟩ := WeakODE.primitive hv
  have hc : ContinuousOn Q (Ioi 0) := fun y hy => (hQ y hy).continuousAt.continuousWithinAt
  have hs (φ) (hφ : Test (Ioi 0) φ) :
      WeakODE.eval Z (deriv (σ * deriv φ)) + WeakODE.eval Q (deriv φ) = 0 := by
    rw [WeakODE.parts hv hQ hφ,← sub_eq_add_neg]
    unfold WeakODE.eval
    rw [← integral_sub (WeakODE.integrable hz
      (WeakODE.diff (WeakODE.analytic_mul hσ (WeakODE.diff hφ)))) (WeakODE.integrable hv hφ)]
    refine Eq.trans (integral_congr_ae ?_) (hw φ hφ)
    filter_upwards with y
    unfold V
    ring
  obtain ⟨c,ht⟩ := WeakODE.flux hσ hz hc hs
  exact ⟨fun y => Q y - c, fun y hy =>
    ⟨WeakODE.invert hσ hp hz hc ht y hy,(hQ y hy).sub_const c⟩⟩

end AlternatingHeight.Heat.Effective
