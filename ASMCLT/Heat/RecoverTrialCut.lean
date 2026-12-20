module

public import ASMCLT.Heat.JetQuarter
public import ASMCLT.Heat.JetChart

@[expose] public section

noncomputable section
/-! The substitution by the mean activity is an exact isometry of
the Dirichlet energy on compact interior tests. -/

open ASM.Paper ASM.Paper.Surface ASM.Paper.Stationary
open Set Filter MeasureTheory Module
open scoped Topology ContDiff

namespace AlternatingHeight.Heat.Recover
open Effective.Rigid Radial

variable {m u g : Scalar} {Ω : Set Plane}

theorem ratio (hm : AnalyticOnNhd ℝ m Ω) (hp : ∀ z ∈ Ω, 0 < m z)
    (hu : Effective.Test Ω u) : ∃ g : Scalar, Effective.Test Ω g ∧ u = m*g := by
  have hs : tsupport (u/m) ⊆ tsupport u :=
    closure_mono fun _ h hh => h (by simp [hh])
  refine ⟨u/m,⟨contDiff_iff_contDiffAt.mpr ?_,hu.2.1.of_isClosed_subset
    (isClosed_tsupport _) hs, hs.trans hu.2.2⟩,?_⟩
  · intro z
    by_cases hz : z ∈ Ω
    · exact hu.1.contDiffAt.div (hm _ hz).contDiffAt (hp _ hz).ne'
    have h : z ∉ tsupport (u/m) := fun ht => hz (hu.2.2 (hs ht))
    exact (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
      (notMem_tsupport_iff_eventuallyEq.mp h)
  funext z
  by_cases hz : z ∈ Ω
  · exact (mul_div_cancel₀ _ (hp _ hz).ne').symm
  simp [hu.out hz]

private theorem matrix_product (B : Plane → Form) (f g : Scalar) (z : Plane) :
    Effective.dot (matrix B z) (Effective.grad axes f z) (Effective.grad axes g z) =
      B z (grad g z) (grad f z) := by
  have he : Effective.dot (matrix B z) (Effective.grad axes f z) (Effective.grad axes g z) =
      action axes (Effective.Rigid.flux axes (matrix B) g) f z := by
    simp only [action,Effective.Rigid.flux,d,Effective.dot,Fin.sum_univ_two]
    ring
  rw [he,action,Radial.flux_apply,Radial.flux_apply,ASM.Paper.Calibration.expand (B z (grad g z)) (grad f z)]
  simp only [axes,Basis.finTwoProd_zero,Basis.finTwoProd_one,d,Effective.grad,grad]
  ring

private theorem prod_grad {f g : Scalar} {z : Plane}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    grad (f*g) z = f z • grad g z + g z • grad f z := by
  unfold grad
  rw [fderiv_mul hf hg]
  rfl

local notation "B" => Radial.stiffness
local notation "A" => matrix B

private theorem split {z : Plane} (hz : z ∈ liquid) (hm : AnalyticAt ℝ m z)
    (hu : Effective.Test Ω u) (hg : Effective.Test Ω g) (he : u = m*g) :
    Effective.dot (weighted m A z) (Effective.grad axes g z) (Effective.grad axes g z) =
      density candidate entropy u z - action axes (Effective.Rigid.flux axes A m) (u*g) z := by
  have hA : Effective.dot (weighted m A z) (Effective.grad axes g z) (Effective.grad axes g z) =
      (m z)^2 * B z (grad g z) (grad g z) := by
    rw [← matrix_product]
    simp only [weighted,Effective.dot, Fin.sum_univ_two]
    ring
  have hG := hg.1.differentiable (by simp) z
  have hU := hu.1.differentiable (by simp) z
  have hD : grad u z = m z • grad g z + g z • grad m z := by
    rw [he,prod_grad hm.differentiableAt hG]
  have hS : B z (grad g z) (grad m z) = B z (grad m z) (grad g z) :=
    ((Tension.interior_C2 (SmoothGrid.liquid_regular hz).2.2).isSymmSndFDerivAt
      (by simp)).eq _ _
  have hB : action axes (Effective.Rigid.flux axes A m) (u*g) z = B z (grad m z) (grad (u*g) z) := by
    rw [← matrix_product]
    simp only [action,Effective.Rigid.flux,d,Effective.dot,Fin.sum_univ_two]
    ring
  rw [hA,hB,density,←Radial.stiffness_eq,prod_grad hU hG,hD]
  simp only [map_add,map_smul,add_apply,smul_apply,smul_eq_mul,hS,he,Pi.mul_apply]
  ring

private theorem local_flux (ho : IsOpen Ω) (hΩ : Ω ⊆ liquid)
    (hm : AnalyticOnNhd ℝ m Ω) : Local Ω (Effective.Rigid.flux axes A m) := by
  intro i
  simp only [Radial.flux_apply]
  apply ContinuousOn.locallyIntegrableOn _ ho.measurableSet
  intro z hz
  have hc := (hm z hz).fderiv.continuousAt
  have hG : ContinuousAt (grad m) z :=
    (hc.clm_apply continuousAt_const).prodMk (hc.clm_apply continuousAt_const)
  have hB : ContinuousAt B z :=
    (Tension.continuous_hessian (SmoothGrid.liquid_regular (hΩ hz)).2.2).comp
      (SmoothGrid.liquid_grad_continuous (hΩ hz))
  exact ((hB.clm_apply hG).clm_apply continuousAt_const).continuousWithinAt

theorem isometry (ho : IsOpen Ω) (hΩ : Ω ⊆ liquid)
    (hm : Effective.Rigid.Field axes Ω A m)
    (hu : Effective.Test Ω u) (hg : Effective.Test Ω g) (he : u = m*g) :
    Effective.integralForm (volume.restrict Ω) (weighted m A)
      (Effective.grad axes g) (Effective.grad axes g) = energy u := by
  have hφ := hu.mul hg.1
  have hi := density_integrable _ (show admissible u from (hu.mono hΩ))
  rw [surface_eq] at hi
  have hc := (local_flux ho hΩ hm.analytic).test (e := axes) hφ
  have hz := flux_free hm.harmonic _ hφ
  have hn : ∫ z in Ω, action axes (Effective.Rigid.flux axes A m) (u*g) z = 0 := by
    rw [← hz]
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro z hz
    simp [action,d,fun i => (hφ.grad axes i).out hz]

  have ht : energy u = ∫ z in Ω, density candidate entropy u z := by
    have ht : (volume.restrict liquid : Measure Plane).restrict Ω = volume.restrict Ω := by
      rw [Measure.restrict_restrict ho.measurableSet,inter_eq_self_of_subset_left hΩ]
    rw [← ht]
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro z hz
    have hD := fderiv_of_notMem_tsupport ℝ (mt (@hu.2.2 z) hz)
    simp [density,grad,hD,show ((0,0) : Plane) = 0 from rfl]
  calc
    _ = ∫ z in Ω, density candidate entropy u z - action axes (Effective.Rigid.flux axes A m) (u*g) z := by
      apply setIntegral_congr_fun ho.measurableSet
      exact fun z hz => split (hΩ hz) (hm.analytic z hz) hu hg he
    _ = _ := by rw [integral_sub (hi.mono_set hΩ) hc.integrableOn,hn,sub_zero,ht]

end AlternatingHeight.Heat.Recover

end

noncomputable section
/-! A point of the square has zero Dirichlet capacity. Rescaling
a fixed smooth bump has bounded cost. On nested scales where each
preceding bump is constant the costs add exactly. -/

open Set Filter MeasureTheory Metric
open scoped Topology NNReal ContDiff

namespace AlternatingHeight.Heat.Recover
variable {O : Plane}

private theorem small_bump (O : Plane) :
    ∃ C : ℝ, ∀ U ∈ 𝓝 O, ∃ χ : Plane → ℝ, ContDiff ℝ ∞ χ ∧
      HasCompactSupport χ ∧ (∀ z, χ z ∈ Icc (0:ℝ) 1) ∧ χ =ᶠ[𝓝 O] 1 ∧
      tsupport χ ⊆ U ∧ (∫ z in square, ‖grad χ z‖^2) ≤ C := by
  let η := mollifier 0
  have hη : ContDiff ℝ ∞ η := η.contDiff
  obtain ⟨A,hA⟩ := hη.lipschitzWith_of_hasCompactSupport η.hasCompactSupport (by simp)
  refine ⟨volume.real (ball (0:Plane) 1) * (A:ℝ)^2,fun U hU => ?_⟩
  obtain ⟨r,hr,hu⟩ := nhds_basis_closedBall.mem_iff.mp hU
  let T := fun z : Plane => r⁻¹ • (z-O)
  let χ := η ∘ T
  have hl : LipschitzWith (A * (‖r⁻¹‖₊ * 1)) χ := by
    apply hA.comp
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp only [T,dist_eq_norm,←smul_sub,sub_sub_sub_cancel_right,norm_smul,mul_one,coe_nnnorm]
    exact le_rfl
  have hs : tsupport χ ⊆ closedBall O r := by
    apply closure_minimal _ isClosed_closedBall
    intro z hz
    by_contra he
    have hh : r ≤ ‖z-O‖ := by
      rw [← dist_eq_norm]
      exact (not_le.mp he).le
    apply hz
    apply η.zero_of_le_dist
    unfold T
    rw [dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
    change 1/((0:ℕ)+1:ℝ) ≤ _
    norm_num
    rwa [le_inv_mul_iff₀ hr,mul_one]
  have hc : Continuous T := by unfold T; fun_prop
  have ht : ContDiff ℝ ∞ T := by unfold T; fun_prop
  refine ⟨χ,hη.comp ht,(isCompact_closedBall O r).of_isClosed_subset (isClosed_tsupport _) hs,
    fun _ => ⟨η.nonneg,η.le_one⟩,?_,hs.trans hu,?_⟩
  · have h0 : Tendsto T (𝓝 O) (𝓝 0) := hc.tendsto' _ _ (by simp [T])
    exact h0.eventually η.eventuallyEq_one

  let E := closedBall O r
  have hf : volume E ≠ ⊤ := (isCompact_closedBall O r).measure_lt_top.ne
  have he : volume.real E = r^2 * volume.real (ball (0:Plane) 1) := by
    rw [Measure.real,Measure.addHaar_closedBall volume O hr.le,ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity)]
    simp [Plane,Module.finrank_prod,Measure.real]
  have hi := Lip.integrable ⟨_,hl⟩ compact_square.measure_lt_top.ne
  have hj : IntegrableOn (E.indicator (fun _ => (A*r⁻¹)^2)) square :=
    ((integrableOn_const (C := ((A:ℝ)*r⁻¹)^2) hf).integrable_indicator
      measurableSet_closedBall).integrableOn
  apply le_trans (setIntegral_mono_on hi hj compact_square.measurableSet ?_)
  · rw [setIntegral_indicator measurableSet_closedBall,setIntegral_const,smul_eq_mul]
    apply (mul_le_mul_of_nonneg_right (measureReal_mono inter_subset_right hf) (sq_nonneg _)).trans
    rw [he]
    field_simp
    exact le_of_eq (by ring)
  intro z _
  by_cases hz : z ∈ E
  · rw [indicator_of_mem hz]
    have h := grad_le hl z
    rw [mul_one,NNReal.coe_mul,coe_nnnorm,Real.norm_eq_abs,abs_of_pos (by positivity)] at h
    exact pow_le_pow_left₀ (norm_nonneg _) h 2
  · have h : z ∉ tsupport χ := fun h => hz (hs h)
    simp [grad,fderiv_of_notMem_tsupport ℝ h,indicator_of_notMem hz]

private theorem stack (O : Plane) {U : Set Plane} (hU : U ∈ 𝓝 O) :
    ∃ C : ℝ, ∀ n : ℕ, ∃ χ : Plane → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
      (∀ z, χ z ∈ Icc (0:ℝ) n) ∧ χ =ᶠ[𝓝 O] (fun _ => (n:ℝ)) ∧
      tsupport χ ⊆ U ∧ (∫ z in square, ‖grad χ z‖^2) ≤ n*C := by
  obtain ⟨C,hC⟩ := small_bump O
  refine ⟨C,fun n => ?_⟩
  induction n with
  | zero =>
    refine ⟨0,contDiff_const,by simp [HasCompactSupport],by simp,by simp; exact EventuallyEq.rfl,by simp,?_⟩
    simp [grad]
  | succ n ih =>
    obtain ⟨f,hf,hk,hb,h0,hs,hi⟩ := ih
    have he : ∀ᶠ x in 𝓝 O, f =ᶠ[𝓝 x] (fun _ => (n:ℝ)) := h0.eventuallyEq_nhds
    obtain ⟨g,hg,hgk,hgb,hg0,hgs,hgi⟩ := hC _ (inter_mem hU he)
    refine ⟨f+g,hf.add hg,hk.add hgk,?_,?_,?_,?_⟩
    · intro z
      rw [Nat.cast_succ,Pi.add_apply]
      exact ⟨add_nonneg (hb z).1 (hgb z).1,add_le_add (hb z).2 (hgb z).2⟩
    · filter_upwards [h0,hg0] with z hz hz'
      simp [hz,hz']
    · exact (closure_mono (Function.support_add f g)).trans
        (by rw [closure_union]; exact union_subset hs (hgs.trans inter_subset_left))

    have hd (z : Plane) : ‖grad (f+g) z‖^2 = ‖grad f z‖^2 + ‖grad g z‖^2 := by
      unfold grad
      rw [fderiv_add (hf.differentiable (by simp) z) (hg.differentiable (by simp) z)]
      by_cases hz : z ∈ tsupport g
      · have ht : f =ᶠ[𝓝 z] fun _ => (n:ℝ) := (hgs hz).2
        simp [ht.fderiv_eq]
      simp [fderiv_of_notMem_tsupport ℝ hz]
    have hf' : Lip f := hf.lipschitzWith_of_hasCompactSupport hk (by simp)
    have hg' : Lip g := hg.lipschitzWith_of_hasCompactSupport hgk (by simp)
    have hsq := (compact_square.measure_lt_top (μ := volume)).ne
    simp_rw [hd]
    rw [integral_add (hf'.integrable hsq) (hg'.integrable hsq),Nat.cast_succ,add_mul,one_mul]
    exact add_le_add hi hgi

theorem cut (O : Plane) {U : Set Plane} (hU : U ∈ 𝓝 O) {ε : ℝ} (hε : 0 < ε) :
    ∃ χ : Plane → ℝ, ContDiff ℝ ∞ χ ∧ (∀ z, χ z ∈ Icc (0:ℝ) 1) ∧
      χ =ᶠ[𝓝 O] 0 ∧ (∀ z ∉ U, χ z = 1) ∧ (∫ z in square, ‖grad χ z‖^2) ≤ ε := by
  obtain ⟨C,hC⟩ := stack O hU
  obtain ⟨n,hn⟩ := exists_nat_gt (max 0 (C/ε))
  obtain ⟨hn',hc⟩ := max_lt_iff.mp hn
  obtain ⟨f,hf,_,hb,hz,hs,hi⟩ := hC n
  let χ := fun z => 1 - (n:ℝ)⁻¹ * f z
  refine ⟨χ,contDiff_const.sub (contDiff_const.mul hf),?_,?_,?_,?_⟩
  · intro z
    have he : (n:ℝ)⁻¹ * f z ≤ 1 :=
      (inv_mul_le_iff₀ hn').mpr (by rw [mul_one]; exact (hb z).2)
    exact ⟨sub_nonneg.mpr he,sub_le_self _ (mul_nonneg (by positivity) (hb z).1)⟩
  · filter_upwards [hz] with z h
    simp [χ,h,hn'.ne']
  · exact fun z h => by simp [χ,image_eq_zero_of_notMem_tsupport (mt (@hs z) h)]
  · have hd (z : Plane) : ‖grad χ z‖^2 = ((n:ℝ)⁻¹)^2 * ‖grad f z‖^2 := by
      have hg : grad χ z = (-(n:ℝ)⁻¹) • grad f z := by
        unfold grad χ
        rw [fderiv_const_sub, fderiv_const_mul (hf.differentiable (by simp) _)]
        simp
      rw [hg,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,neg_sq]
    simp_rw [hd]
    rw [integral_const_mul]
    apply (mul_le_mul_of_nonneg_left hi (sq_nonneg _)).trans
    have h := (div_lt_iff₀ hε).mp hc
    field_simp
    exact h.le

end AlternatingHeight.Heat.Recover

end

noncomputable section
/-! The continuum variational value is unchanged on removing one point. -/

open ASM.Paper ASM.Paper.Surface ASM.Paper.Stationary
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff

namespace AlternatingHeight.Heat.Recover

variable {u χ : Plane → ℝ} {s : ℝ}

private theorem step (p v w : Plane) {a : ℝ} (ha : a ∈ Icc (0:ℝ) 1)
    (hp : ∀ v, 0 ≤ energyAt p v) (hs : 0 < s) :
    energyAt p (a • v + w) ≤ (1+s) * energyAt p v + (1+s⁻¹) * energyAt p w := by
  have h := cross_bound hp (a • v) w hs
  have hw : energyAt p (a • v + w) =
      energyAt p (a • v) + cross p (a • v) w + energyAt p w := by
    simpa using energy_expand p (a • v) w 1
  have hv : energyAt p (a • v) ≤ energyAt p v := by
    have hq := mul_le_mul_of_nonneg_right (pow_le_one₀ ha.1 ha.2 (n := 2)) (hp v)
    simp only [energyAt,map_smul,smul_apply,smul_eq_mul] at *
    linarith
  rw [hw]
  rw [div_eq_mul_inv] at h
  linarith only [h,hv,mul_le_mul_of_nonneg_left hv hs.le]

private theorem product_grad (hχ : ContDiff ℝ ∞ χ) (hu : admissible u) (z : Plane) :
    grad (χ*u) z = χ z • grad u z + u z • grad χ z := by
  unfold grad
  rw [fderiv_mul (hχ.differentiable (by simp) _) (hu.1.differentiable (by simp) _)]
  rfl

private theorem product_estimate (hs : 0 < s) (hu : admissible u) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ χ : Plane → ℝ, ContDiff ℝ ∞ χ →
      (∀ z, χ z ∈ Icc (0:ℝ) 1) →
      energy (χ*u) ≤ (1+s) * energy u + C * (∫ z in square, ‖grad χ z‖^2) := by
  obtain ⟨b,c,hb,_,h⟩ := compact_dual hu.2.1 hu.2.2
  obtain ⟨B,hB⟩ := hu.1.continuous.bounded_above_of_compact_support hu.2.1
  let C := (1+s⁻¹) * (b * B^2)
  have hC : 0 ≤ C := by unfold C; positivity
  refine ⟨C,hC,fun χ hχ hq => ?_⟩
  have hG : Continuous (grad χ) :=
    let h' := hχ.continuous_fderiv (by simp)
    (h'.clm_apply continuous_const).prodMk (h'.clm_apply continuous_const)
  have hi : IntegrableOn (fun z => ‖grad χ z‖^2) square :=
    (hG.norm.pow 2).continuousOn.integrableOn_compact compact_square
  have hi' := hi.mono_set liquid_subset
  apply le_trans _ (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (setIntegral_mono_set hi (Eventually.of_forall (fun _ => sq_nonneg _))
      (Eventually.of_forall liquid_subset)) hC))

  have hχu : admissible (χ*u) :=
    ⟨hχ.mul hu.1,hu.2.1.mul_left,tsupport_mul_subset_right.trans hu.2.2⟩
  have hiu := density_integrable _ hu
  have hic := density_integrable _ hχu
  rw [surface_eq] at hiu hic
  unfold energy
  rw [← integral_const_mul,← integral_const_mul,
    ← integral_add (hiu.const_mul _) (hi'.const_mul _)]
  apply integral_mono_ae hic
    ((hiu.const_mul _).add (hi'.const_mul _))
  filter_upwards [regular_liquid] with z hz
  simp only [Pi.add_apply,density_eq,product_grad hχ hu]
  apply (step _ _ _ (hq z) (positive_form hz) hs).trans
  apply add_le_add le_rfl
  change _ ≤ (1+s⁻¹)*(b*B^2)*‖grad χ z‖^2
  rw [mul_assoc (1+s⁻¹) (b*B^2)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  by_cases ht : z ∈ tsupport u
  · apply ((h z ht hz).upper _).trans
    rw [norm_smul,mul_pow,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (hB z) _) hb.le) (sq_nonneg _)
  rw [image_eq_zero_of_notMem_tsupport ht,zero_smul,show energyAt (grad candidate z) 0 = 0 by simp [energyAt]]
  positivity

private theorem small_cost (hu : admissible u) {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ χ : Plane → ℝ, ContDiff ℝ ∞ χ →
      (∀ z, χ z ∈ Icc (0:ℝ) 1) → (∫ z in square, ‖grad χ z‖^2) ≤ δ →
      energy (χ*u) < energy u + ε := by
  have hl : Tendsto (fun s => (1+s) * energy u) (𝓝[>] (0:ℝ)) (𝓝 (energy u)) := by
    simpa using (show Continuous (fun s : ℝ => (1+s)*energy u) by fun_prop).continuousWithinAt
      (x := 0) (s := Ioi 0) |>.tendsto
  obtain ⟨s,hl,hs⟩ := ((hl.eventually_lt_const (lt_add_of_pos_right _ he)).and self_mem_nhdsWithin).exists
  obtain ⟨C,hC,h⟩ := product_estimate (show 0 < s from hs) hu
  have hd : Tendsto (fun δ => (1+s)*energy u + C*δ) (𝓝[>] (0:ℝ)) (𝓝 ((1+s)*energy u)) := by
    simpa using (show Continuous (fun δ : ℝ => (1+s)*energy u + C*δ) by fun_prop).continuousWithinAt
      (x := 0) (s := Ioi 0) |>.tendsto
  obtain ⟨δ,hd,hδ⟩ := ((hd.eventually_lt_const hl).and self_mem_nhdsWithin).exists
  exact ⟨δ,hδ,fun χ ht hb hi => lt_of_le_of_lt
    ((h χ ht hb).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hi hC))) hd⟩

theorem puncture (f : Test) (O : Plane) (hu : admissible u) {ε : ℝ} (he : 0 < ε) :
    ∃ v : Plane → ℝ, Effective.Test (liquid \ {O}) v ∧
      2 * force f u - energy u ≤ 2 * force f v - energy v + ε := by
  obtain ⟨δ,hδ,hc⟩ := small_cost hu (half_pos he)
  choose η h using fun n : ℕ => cut O (ball_mem_nhds _ (mollifier n).rOut_pos) hδ
  have hv (n : ℕ) : admissible (η n * u) :=
    ⟨(h n).1.mul hu.1,hu.2.1.mul_left,tsupport_mul_subset_right.trans hu.2.2⟩
  have hl : Tendsto (fun n => force f (η n * u)) atTop (𝓝 (force f u)) := by
    refine tendsto_integral_of_dominated_convergence _
      (fun n => (force_integrable f (hv n).1.continuous).aestronglyMeasurable)
      (force_integrable f hu.1.continuous).norm ?_ ?_
    · intro n
      filter_upwards with z
      change ‖extend f z * (η n z * u z)‖ ≤ ‖extend f z * u z‖
      rw [norm_mul,norm_mul,norm_mul]
      have hb := (h n).2.1 z
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      rw [Real.norm_eq_abs,abs_of_nonneg hb.1]
      exact mul_le_of_le_one_left (norm_nonneg _) hb.2
    · have ha : ∀ᵐ z ∂(volume : Measure Plane), z ≠ O := by
        rw [ae_iff]
        simp
      filter_upwards [ae_restrict_of_ae ha] with z hz
      apply tendsto_const_nhds.congr'
      filter_upwards [radius_zero.eventually_lt_const (dist_pos.mpr hz)] with n hn
      simp [(h n).2.2.2.1 z (show z ∉ ball O (mollifier n).rOut from not_lt.mpr hn.le)]

  obtain ⟨n,hn⟩ := (hl.eventually (lt_mem_nhds
    (show force f u - ε/4 < force f u by linarith))).exists
  have ht := hc (η n) (h n).1 (h n).2.1 (h n).2.2.2.2
  refine ⟨_,⟨(hv n).1,(hv n).2.1,?_⟩,by linarith⟩
  intro z hz
  refine ⟨(hv n).2.2 hz,?_⟩
  rintro (rfl : z = O)
  have hs : (η n * u) =ᶠ[𝓝 z] 0 := by
    filter_upwards [(h n).2.2.1] with x hx
    simp [hx]
  exact (notMem_tsupport_iff_eventuallyEq.mpr hs) hz

theorem near_value (f : Test) (O : Plane) {ε : ℝ} (he : 0 < ε) :
    ∃ v : Plane → ℝ, Effective.Test (liquid \ {O}) v ∧
      dirichlet f ≤ 2 * force f v - energy v + ε := by
  obtain ⟨_,⟨u,hu,rfl⟩,hl,_⟩ := (values_lub f).exists_between (sub_lt_self _ (half_pos he))
  rw [surface_eq] at hl
  change dirichlet f - ε / 2 < 2 * force f u - energy u at hl
  obtain ⟨v,hv,ht⟩ := puncture f O hu (half_pos he)
  exact ⟨v,hv,by linarith⟩

end AlternatingHeight.Heat.Recover
