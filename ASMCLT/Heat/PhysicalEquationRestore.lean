module

public import ASMCLT.Heat.PhysicalEquationOne

@[expose] public section

noncomputable section
/-! A smooth cutoff may be sampled along a mark when using exterior
localization. Only a vanishing mass difference at fixed time is needed. -/

open ASM.Paper.Surface Finset Filter Metric
open scoped Classical Topology

namespace AlternatingHeight.Heat

theorem Localized.change_mask {ι : Type*} {T : ι → Type*} [∀ i, Fintype (T i)]
    {l : Filter ι} {m F g f : ∀ i, T i → ℝ} {K : ∀ n, Module.End ℝ (T n → ℝ)} {B : ℝ}
    (h : Localized l m K F (1-g)) (hr : ∀ᶠ i in l, Reversible (m i) (K i))
    (hf : ∀ᶠ i in l, ∀ x, |F i x| ≤ B) (hd : MassClose l m f g) :
    Localized l m K F (1-f) := by
  let D (t : ℝ) (i : ι) := 2 * ((2*B/t)^2 * pair (m i) (f i - g i) (f i - g i))
  have ht : Tendsto (fun p : ℝ × ι => D p.1 p.2) (shortTime l) (𝓝 0) := by
    apply shortTime.limit (f := D) (g := fun _ => 0) tendsto_const_nhds
    intro t _
    unfold MassClose at hd
    simpa only [mul_zero] using (hd.const_mul ((2*B/t)^2)).const_mul 2
  refine h.approximation (C := 2) ht ?_
  filter_upwards [shortTime.pos,shortTime.size.eventually hr,shortTime.size.eventually hf]
    with p hp hn hb
  refine ⟨hn.sq_nonneg _,?_⟩
  let n := p.2
  let u := K n (res (K n) p.1 (F n))
  have h₁ (x) : |u x| ≤ 2*B/p.1 := (le_div_iff₀' hp).mpr (hn.grad_bound hp.le hb x)
  have h₂ := mul_l2 (fun x => (hn.mass_pos x).le) h₁ (f n - g n)
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left h₂ (by norm_num : (0:ℝ) ≤ 2)))
  simp only [localMass,pair,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro x _
  simp only [Pi.mul_apply,Pi.sub_apply,Pi.one_apply]
  rw [mul_left_comm 2 (m n x),mul_left_comm 2 (m n x),← mul_add]
  apply mul_le_mul_of_nonneg_left _ (hn.mass_pos x).le
  linarith only [sq_nonneg ((1-g n x)*u x + (f n x-g n x)*u x)]

namespace Edge
open Moves
variable {W : ∀ n, ASM n} {R : ∀ n, Rank (Board (sites n) (W n))}
    {U : Ultrafilter ℕ} {δ : ℝ} {f χ : Plane → ℝ} {Ω : Set Plane}
local notation "ℓ" => (U : Filter ℕ)
local notation "m₀" => fun n => scaledMass (R n)

theorem mask_close (hl : ℓ ≤ atTop) (h : ∀ᶠ n in ℓ, Bulk (R n) δ)
    (hf : Effective.Test liquid χ) :
    MassClose ℓ m₀ (labels R χ) (fun _ => sampleMark χ) := by
  obtain ⟨L,hL⟩ := hf.regular
  obtain ⟨A,C,c,hA,hC,_,ht⟩ := IsCompact_runs hf.2.1 (fun _ hx => SmoothGrid.liquid_regular (hf.2.2 hx))
  have hu : Tendsto (fun n : ℕ => 8 * (4*L^2) * budgetCost A (3+2) C c / (n:ℝ)^2) ℓ (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp
      (tendsto_natCast_atTop_atTop.mono_left hl))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · filter_upwards [rev_bulk hl h] with _ hn
    exact hn.sq_nonneg _
  filter_upwards [h,(eventually_gt_atTop 0).filter_mono hl,ht.filter_mono hl] with n hn hn' ht'
  let u := labels R χ n - sampleMark χ
  rw [le_div_iff₀' (by positivity)]
  refine le_trans (b := (normalizer (sites n) (W n) / (n:ℝ)^2) *
    ∑ e, (R n).graph.mass e * ((n:ℝ)*u e)^2) ?_
    (charge_bound hn' hA hC.le (by positivity) (fun p hp => ht' p hp (W n)) 3 _ ?_)
  · simp only [pair,scaledMass,Network.markWeight,Pi.smul_apply,smul_eq_mul,mul_sum]
    exact sum_le_sum fun e _ => le_of_eq (by unfold u; ring)
  intro e he
  have hy : u e ≠ 0 := fun hz => he (by simp [hz])
  obtain ⟨p,hp,hk⟩ : ∃ p ∈ e.support, meshPoint n p ∈ tsupport χ := by
    by_cases ha : sampled (R n) χ e = 0
    · refine ⟨e.anchor,e.anchor_mem,subset_tsupport _ ?_⟩
      intro hz
      exact hy (sub_eq_zero.mpr (ha.trans hz.symm))
    exact hn.toLocalRule.sample_support ⟨hf.1,hf.2.1,Set.Subset.rfl⟩ ha
  refine ⟨p,hp,hk,?_⟩
  have hs : (n:ℝ)*|u e| ≤ L * #e.support := by
    rw [← le_div_iff₀' (by positivity),mul_div_assoc]
    exact hn.toLocalRule.sample_diff hn' hL e.anchor_mem
  have hx : ((n:ℝ)*u e)^2 ≤ (L * #e.support)^2 :=
    sq_le_sq.mpr (by rw [abs_mul,Nat.abs_cast]; exact hs.trans (le_abs_self _))
  have hm : (R n).graph.mass e ≤ 4 * #e.support := by
    rw [Network.mass,hn.len]
    exact mul_le_mul_of_nonneg_right (hn.mult e) (by positivity)
  refine (mul_le_mul hm hx (sq_nonneg _) (by positivity)).trans ?_
  rw [show 4 * (#e.support:ℝ) * (L * #e.support)^2 = 4 * L^2 * (#e.support:ℝ)^3 by ring]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (length_budget hA hp) 3) (by positivity)

end Edge
end AlternatingHeight.Heat

end

noncomputable section
/-! Spatial cutoffs for a marked test and weak convergence of its
finite-product approximations. -/

open ASM.Paper.Surface Finset Filter MeasureTheory Module
open scoped Classical Topology

namespace AlternatingHeight.Heat

namespace Effective

variable {Ω Λ : Set Plane} {u f χ a : Plane → ℝ} {M : Plane → Fin 2 → Fin 2 → ℝ}
    {V : Plane → Fin 2 → ℝ}

local notation "e₂" => Basis.finTwoProd ℝ
local notation "μ" => volume.restrict Ω

theorem remove_cutoff (hf : Test Ω f) (ho : IsOpen Λ)
    (hu : tsupport f ⊆ Λ) (hc : ∀ x ∈ Λ, χ x = 1) :
    integralForm μ M (grad e₂ f) (prodField e₂ u V χ) = integralForm μ M (grad e₂ f) V := by
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  by_cases hx : x ∈ tsupport f
  · have hs : χ =ᶠ[𝓝 x] (fun _ => (1:ℝ)) := Eventually.mono (show ∀ᶠ y in 𝓝 x, y ∈ Λ from ho.mem_nhds (hu hx)) fun y hy => hc y hy
    have he : prodField e₂ u V χ x = V x := by
      ext i
      simp [prodField,grad,hs.fderiv_eq,hc _ (hu hx)]
    simp only [he]
  have ht : Test (tsupport f) f := ⟨hf.1,hf.2.1,Set.Subset.rfl⟩
  simp [dot,fun i => (ht.grad e₂ i).out hx]

theorem reads_of_error {ι : Type} {l : Filter ι} [l.NeBot]
    {T : ι → Type} [∀ i, Fintype (T i)] {m q : ∀ i, T i → ℝ}
    {v : (Plane → ℝ) →ₗ[ℝ] (∀ i, T i → ℝ)} {L : ℝ} {w : ℕ → Plane → ℝ}
    {Y : ℕ → ∀ i, T i → ℝ} (ha : Activity μ Ω a L l m v)
    (hm : ∀ᶠ n in l, ∀ x, 0 ≤ m n x)
    (hb : ∀ g, Test Ω g → ∃ B, ∀ᶠ n in l, ∀ x, |v g n x| ≤ B)
    (hr : Reading μ Ω a l m v q u) (hw : ∀ j, Reading μ Ω a l m v (Y j) (w j))
    (he : ∀ j, ∀ᶠ n in l, (∑ e, m n e * |q n e - Y j n e|) ≤ stepError j) :
    Reads μ Ω (along : Filter ℕ) a w u := by
  refine ⟨ha.mem,ha.pos,?_⟩
  intro g hg
  obtain ⟨B,hB⟩ := hb g hg
  have ht := stepError_limit.mul_const |B|
  rw [zero_mul] at ht
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [ht.eventually_lt_const hε] with j hj
  rw [dist_comm,Real.dist_eq]
  apply lt_of_le_of_lt _ hj
  apply le_of_tendsto ((hr g hg).sub (hw j g hg)).abs
  filter_upwards [hm,hB,he j] with n hn hn' he'
  rw [← pair_sub_left]
  refine (abs_sum_le_sum_abs ..).trans (le_trans ?_
    (mul_le_mul_of_nonneg_right he' (abs_nonneg _)))
  rw [sum_mul]
  apply sum_le_sum
  intro e _
  rw [abs_mul,abs_of_nonneg (hn _),abs_mul,Pi.sub_apply,mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    ((hn' _).trans (le_abs_self _)) (abs_nonneg _)) (hn _)

end Effective

namespace Edge
open Effective Moves
variable {W : ∀ n, ASM n} {R : ∀ n, Rank (Board (sites n) (W n))}
    {U : Ultrafilter ℕ} {δ L : ℝ} {Ω : Set Plane} {f g a : Plane → ℝ}
    {M : Plane → Fin 2 → Fin 2 → ℝ}

local notation "m₀" => fun n => scaledMass (R n)
local notation "A₀" => fun n => operator (R n)
local notation "ℓ" => (U : Filter ℕ)
local notation "μ" => volume.restrict Ω
local notation "ν" => volume.restrict AlternatingHeight.square
local notation "e₂" => Basis.finTwoProd ℝ

theorem cutoff_label (hl : ℓ ≤ atTop) (hδ : 0 < δ) (h : ∀ᶠ n in ℓ, Bulk (R n) δ)
    (ho : IsOpen Ω) (hu : Ω ⊆ liquid) (hf : Effective.Test Ω f) :
    ∃ (Λ : Set Plane) (χ : Plane → ℝ), IsOpen Λ ∧ tsupport f ⊆ Λ ∧ Effective.Test Ω χ ∧
      (∀ x ∈ Λ, χ x = 1) ∧ (∀ z, χ z ∈ Set.Icc (0:ℝ) 1) ∧
      Localized ℓ m₀ A₀ (labels R f) (1-labels R χ) := by
  obtain ⟨Λ,hΛ,hfΛ,hΛΩ,hk⟩ := exists_open_between_and_isCompact_closure hf.2.1 ho hf.2.2
  obtain ⟨χ,hχ,hc,hb⟩ := Effective.cutoff ho hk hΛΩ
  obtain ⟨B,_,hB⟩ := test_bound hf
  refine ⟨Λ,χ,hΛ,hfΛ,hχ,fun _ hx => hc _ (subset_closure hx),hb,?_⟩
  refine Localized.change_mask ?_ (rev_bulk hl h) (h.mono fun _ hn => hn.sample_abs hB)
    (mask_close hl h (hχ.mono hu))
  refine exterior_localized hl hδ h hf.2.1 hΛ hfΛ (fun _ hx =>
    SmoothGrid.liquid_regular (hu (hΛΩ (subset_closure hx)))) hB (subset_tsupport f) ?_
  refine Eventually.of_forall fun n e => ?_
  change |1-χ e.sitePoint| ≤ 1 ∧ (1-χ e.sitePoint ≠ 0 → e.sitePoint ∉ Λ)
  obtain ⟨h₁,h₂⟩ := hb e.sitePoint
  exact ⟨abs_le.mpr ⟨by linarith,by linarith⟩,fun hz hx =>
    hz (sub_eq_zero.mpr (hc _ (subset_closure hx)).symm)⟩

theorem eval_on (hM : Represents e₂ ν liquid M (physicalForm U R))
    (ho : IsOpen Ω) (hu : Ω ⊆ liquid) (hf : Effective.Test Ω f) (hg : Effective.Test Ω g) :
    physicalForm U R f g = integralForm μ M (Effective.grad e₂ f) (Effective.grad e₂ g) := by
  rw [← hM.eval f g (hf.mono hu) (hg.mono hu)]
  have ht : (ν).restrict Ω = μ := by
    rw [Measure.restrict_restrict ho.measurableSet,
      Set.inter_eq_self_of_subset_left (hu.trans liquid_subset)]
  rw [← ht]
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  simp [dot,fun i => (hf.grad e₂ i).out hx]

theorem physical_trials (hl : ℓ ≤ atTop) (h : ∀ᶠ n in ℓ, Bulk (R n) δ)
    (ho : IsOpen Ω) (hu : Ω ⊆ liquid) (ha : Activity μ Ω a L ℓ m₀ (labels R))
    (hM : Represents e₂ ν liquid M (physicalForm U R)) :
    TrialLabels e₂ μ Ω M ℓ m₀ A₀ (labels R) := by
  have hr (z) (hz : z ∈ Ω) := SmoothGrid.liquid_regular (hu hz)
  refine ⟨fun _ => label_bound hl h hr,fun _ => ha.mass,fun _ _ => mass_close hl h hr,?_⟩
  intro f g hf hg
  rw [show mixed e₂ μ M f g = physicalForm U R f g from (eval_on hM ho hu hf hg).symm]
  exact label_both hl h hr hf hg

end Edge
end AlternatingHeight.Heat
