module

public import ASMCLT.Heat.UpperMeasure
public import ASMCLT.Heat.RecoverTrial
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum

@[expose] public section

noncomputable section
/-! The exact interpolation and the sampled mesh have asymptotically
equal variance, by the gap inequality and uniform nodal error. -/

open ASM.Paper.Surface Finset Filter
open scoped Classical Topology

namespace AlternatingHeight.Heat.UpperVariance
open Moves Edge Board

variable {n : ℕ} (W : ASM n)
local notation "V" => Board (sites n) W
local notation "R" => Board.rank (sites n) W
local notation "μ" => fun _ : V => normalizer (sites n) W

private theorem gradient_bound (hn : 0 < n) {A : ℝ} {X : V → ℝ} (hx : ∑ x, X x = 0)
    (hd : ∀ e, |(R).graph.D ((n:ℝ)^2) X e| ≤ A) : pair μ X X ≤ 36864 * A^2 := by
  have h : pair μ X X ≤
      9216 * (R).graph.nu ((n:ℝ)^2) ((R).graph.D ((n:ℝ)^2) X) ((R).graph.D ((n:ℝ)^2) X) := by
    rw [(R).graph.nu_energy (by positivity),← mul_div_assoc,← mul_assoc]
    simp only [pair,normalizer,← sum_div,← sq,← div_eq_inv_mul]
    exact div_le_div_of_nonneg_right (Board.gap X hx) (by positivity)
  have hu := (R).graph.nu_le_mass (sq_nonneg (n:ℝ)) hd
  have hm := mul_le_mul_of_nonneg_left (Board.totalMass_le W) (sq_nonneg A)
  linarith only [h,hu,hm]

private theorem gap_error (hn : 0 < n) (f : Test) {ε : ℝ} (he : 0 < ε)
    (ha : ∀ p ∈ sites n, |node n f p - extend f (meshPoint n p)| ≤ ε) :
    |variance n f - meshCov W (extend f) (extend f)| ≤ 36864 * ε * (2 * ‖f‖) := by
  let X : V → ℝ := observable f
  let Y := meshScore W (extend f)
  have hx : ∑ x, X x = 0 := observable_sum W f
  have hy : ∑ x, Y x = 0 := meshScore_sum W (extend f)
  have heq : variance n f = pair μ X X := by
    rw [variance_eq W]
    simp only [pair,normalizer,← sum_div,← sq,← div_eq_inv_mul,X]
  have hu : pair μ (X-Y) (X-Y) ≤ 36864 * ε^2 := by
    apply gradient_bound W hn (by simp only [Pi.sub_apply,sum_sub_distrib,hx,hy,sub_zero])
    intro e
    obtain ⟨p,d,l,h⟩ := e.chain.straight
    rw [map_sub,Pi.sub_apply]
    unfold X Y
    rw [D_observable,meshScore_D R _ hn,sampled,d_average _ rfl _ _ h,d_average _ rfl _ _ h,
      ← sub_div,← sum_sub_distrib,abs_div,Nat.abs_cast,div_le_iff₀ (by exact_mod_cast h.pos)]
    exact (abs_sum_le_sum_abs ..).trans
      ((sum_le_sum (fun _ hq => ha _ (h.segment_subset hq))).trans_eq (by
        rw [sum_const,h.dir.card_segment,nsmul_eq_mul,mul_comm]))

  have hv : pair μ (X+Y) (X+Y) ≤ 36864 * (2*‖f‖)^2 := by
    apply gradient_bound W hn (by simp only [Pi.add_apply,sum_add_distrib,hx,hy,add_zero])
    intro e
    rw [map_add,Pi.add_apply,two_mul]
    unfold X Y
    rw [meshScore_D R _ hn]
    apply (abs_add_le ..).trans
    refine add_le_add (D_bound R rfl f e) (d_bound R rfl ?_ e)
    intro p hp
    simp only [Function.comp_apply,extend,dite_eq_left (node_location hp)]
    exact (Real.norm_eq_abs _).symm.trans_le (f.norm_coe_le_norm _)
  rw [heq,show meshCov W (extend f) (extend f) = pair μ Y Y from rfl]
  have hi : pair μ X X - pair μ Y Y = pair μ (X-Y) (X+Y) := by
    rw [pair_add,pair_sub_left,pair_sub_left,pair_comm _ Y X]
    ring
  rw [hi]
  have hm : ∀ x, (0:ℝ) ≤ (μ) x := fun _ => (normalizer_pos _ _).le
  have hh := (pair_sq_le hm (X-Y) (X+Y)).trans
    (mul_le_mul hu hv (pair_nonneg hm _) (by positivity))
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs]
  exact hh.trans_eq (by ring)

theorem variance_meshCov (W : ∀ n, ASM n) (f : Test) :
    Tendsto (fun n => variance n f - meshCov (W n) (extend f) (extend f)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have ht : Tendsto (fun r : ℝ => 36864 * r * (2*‖f‖)) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((tendsto_nhdsWithin_of_tendsto_nhds
      (a := (0:ℝ)) (s := Set.Ioi 0) tendsto_id).const_mul 36864).mul_const (2*‖f‖)
  obtain ⟨r,hr,hh⟩ := ((ht.eventually_lt_const hε).and self_mem_nhdsWithin).exists
  filter_upwards [eventually_gt_atTop 0,node_approx f (show 0 < r from hh)] with n hn ha
  rw [Real.dist_eq,sub_zero]
  exact (gap_error _ hn f hh ha).trans_lt hr

end AlternatingHeight.Heat.UpperVariance

end

noncomputable section
/-! The variance limit yields a single unnormalized reading. Its four
Sobolev quotients satisfy energy bounds with the variance itself as
right hand side. -/

open ASM.Paper.Surface Set Filter MeasureTheory
open scoped Topology Classical

namespace AlternatingHeight.Heat.UpperVariance
open Edge Moves Radial

variable {W : ∀ n, ASM n} {U : Ultrafilter ℕ} {f : Test}

local notation "ℓ" => (U : Filter ℕ)

private theorem continuous_interior (hf : InteriorPositive f) : Continuous (extend f) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  by_cases hz : z ∈ tsupport (extend f)
  · exact (continuousOnExtend f).continuousAt
      (Filter.mem_of_superset (open_liquid.mem_nhds (hf.2.2 hz).1) liquid_subset)
  have he : extend f =ᶠ[𝓝 z] fun _ => 0 := by
    filter_upwards [(isClosed_tsupport (extend f)).isOpen_compl.eventually_mem hz] with y hy
    exact image_eq_zero_of_notMem_tsupport hy
  exact continuousAt_const.congr he.symm

theorem read (hl : ℓ ≤ atTop) (h : Sparse.Prediction U W 1) (hf : InteriorPositive f) :
    ∃ (E : ℝ) (F : Plane → ℝ), Tendsto (fun n => variance n f) ℓ (𝓝 E) ∧
      Integrable (fun z => extend f z * F z) ∧ (∫ z, extend f z * F z) = E ∧
      ∀ R ∈ Reflection.rules, ∃ V, Reading punctured (Side.rule R).activity F V E := by
  have hb (z : Plane) : |extend f z| ≤ ‖f‖ := by
    by_cases hz : z ∈ square
    · simpa [extend,hz] using f.norm_coe_le_norm ⟨z,hz⟩
    simp [extend,hz]
  let E := covLimit U W (extend f) (extend f)
  have hE : Tendsto (fun n => meshCov (W n) (extend f) (extend f)) ℓ (𝓝 E) := by
    apply bounded_ultralimit (a := 0) (b := 36864 * (6 * ‖f‖^2))
    filter_upwards [(eventually_gt_atTop 0).filter_mono hl] with n hn
    exact ⟨meshCov_nonneg _ _,meshCov_le _ hn hb⟩
  obtain ⟨F,V,hF,hV⟩ := four hl h hb hE
  obtain ⟨hi,hf'⟩ := hF.load hl hE (continuous_interior hf) hf.2.1 (hf.2.2.trans sdiff_subset) hb
  refine ⟨E,F,?_,hi,hf',?_⟩
  · simpa only [sub_add_cancel,zero_add] using
      ((variance_meshCov W f).mono_left hl).add hE
  intro R hR
  exact side_limit R hR (fun _ hδ hδ' => mix hl h hb hE hF R hδ hδ') ⟨V,hV⟩

theorem oneSquare (W : ∀ n, ASM n)
    (h : ∀ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ atTop → Sparse.Prediction U W 1)
    (f : Test) : OneSquare f := by
  apply oneSquare_of_matrix W f full_field (fun _ hz => full_pos hz.1) (Filter.EventuallyEq.rfl)
  intro U hl
  obtain ⟨M,hM,hA⟩ := h U hl
  refine ⟨M,hM,?_⟩
  filter_upwards [hA] with z hz
  funext i j
  exact (hz i j).trans (by rw [one_mul]; rfl)

/-- Reduction to continuum recovery for the common field. -/
theorem global_of_recovery (W : ∀ n, ASM n)
    (h : ∀ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ atTop → Sparse.Prediction U W 1)
    (hr : ∀ (f : Test) {F : Plane → ℝ} {E : ℝ}, Integrable (fun z => extend f z * F z) →
      tsupport (extend f) ⊆ punctured →
      (∀ R ∈ Reflection.rules, ∃ V, Reading punctured (Side.rule R).activity F V E) →
      2 * (∫ z, extend f z * F z) - E ≤ dirichlet f) : GlobalFluctuations := by
  refine global_of_interior ?_ (oneSquare W h)
  intro f hf ε hε
  apply mem_iff_ultrafilter.mpr
  intro U hl
  obtain ⟨E,F,ht,hi,hF,hV⟩ := read hl (h U hl) hf
  have hu := hr f hi hf.2.2 hV
  rw [hF,two_mul,add_sub_cancel_right] at hu
  have he := ht.eventually_lt_const (hu.trans_lt (lt_add_of_pos_right _ hε))
  exact he.mono fun _ hn => hn.le

end AlternatingHeight.Heat.UpperVariance

end

noncomputable section
open MeasureTheory Set Filter Metric ContinuousLinearMap
open scoped Topology ContDiff Convolution ENNReal
namespace AlternatingHeight.Heat.UpperVariance

section
/-! Almost everywhere convergence of L² contractions is strong. The
parallelogram identity gives a pointwise truncation dominated by u². -/

theorem strong_of_ae {u : Plane → ℝ} {v : ℕ → Plane → ℝ}
    (hu : MemLp u 2) (hv : ∀ n, MemLp (v n) 2)
    (hc : ∀ n, (∫ z, v n z ^ 2) ≤ ∫ z, u z ^ 2)
    (ha : ∀ᵐ z, Tendsto (fun n => v n z) atTop (𝓝 (u z))) :
    Tendsto (fun n => eLpNorm (fun z => v n z - u z) 2 volume) atTop (𝓝 0) := by
  let b (z : Plane) := 4*(u z)^2
  let w (n : ℕ) (z : Plane) := min (b z) ((v n z + u z)^2)
  have hb : Integrable b := hu.integrable_sq.const_mul 4
  have hw (n : ℕ) : Integrable (w n) :=
    hb.inf (((hv n).add hu).integrable_sq)
  have ht : Tendsto (fun n => ∫ z, w n z) atTop (𝓝 (∫ z, b z)) := by
    apply tendsto_integral_of_dominated_convergence b
    · exact fun n => (hw n).aestronglyMeasurable
    · exact hb
    · intro n
      filter_upwards with z
      rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ w n z by unfold w b; positivity)]
      exact min_le_left _ _
    filter_upwards [ha] with z hz
    have hx := (tendsto_const_nhds (x := b z)).min ((hz.add_const (u z)).pow 2)
    rwa [show (u z + u z)^2 = b z by unfold b; ring,min_self] at hx
  have hd (n : ℕ) : MemLp (fun z => v n z - u z) 2 := (hv n).sub hu
  have hs : Tendsto (fun n => ∫ z, (v n z - u z)^2) atTop (𝓝 0) := by
    have ht' := (tendsto_const_nhds (x := ∫ z, b z)).sub ht
    rw [sub_self] at ht'
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht'
      (fun _ => integral_nonneg fun _ => sq_nonneg _) fun n => ?_
    rw [le_sub_iff_add_le,← integral_add (hd n).integrable_sq (hw n)]
    have he := ((hv n).integrable_sq.const_mul 2).add (hu.integrable_sq.const_mul 2)
    refine (integral_mono ((hd n).integrable_sq.add (hw n)) he ?_).trans ?_
    · intro z
      simp only [Pi.add_apply]
      linarith only [show w n z ≤ (v n z+u z)^2 from min_le_right ..]
    · unfold b
      simp only [Pi.add_apply]
      rw [integral_add ((hv n).integrable_sq.const_mul 2) (hu.integrable_sq.const_mul 2),
        integral_const_mul,integral_const_mul,integral_const_mul]
      linarith only [hc n]
  have h := (ENNReal.continuous_ofReal.tendsto _).comp hs.sqrt
  rw [Real.sqrt_zero,ENNReal.ofReal_zero] at h
  apply h.congr
  intro n
  rw [← ofReal_lpNorm (hd n),lpNorm_eq_integral_norm_rpow_toReal
    (by norm_num) (by norm_num) (hd n).aestronglyMeasurable]
  norm_num [Function.comp_apply,Real.norm_eq_abs,Real.sqrt_eq_rpow,one_div]
end

section
/-! Convolution by the normalized bump is an L² contraction. -/

variable {u : Plane → ℝ} (φ : ContDiffBump (0 : Plane))

theorem square_smooth (hu : Integrable u) (hs : Integrable (fun z => u z ^ 2)) (x : Plane) :
    smooth φ u x ^ 2 ≤ smooth φ (fun z => u z ^ 2) x := by
  let a := smooth φ u x
  let w := φ.normed volume
  have h₁ : Integrable (fun t => w t * u (x-t)) :=
    φ.hasCompactSupport_normed.convolutionExists_left (lsmul ℝ ℝ)
      φ.continuous_normed hu.locallyIntegrable x
  have h₂ : Integrable (fun t => w t * (u (x-t))^2) :=
    φ.hasCompactSupport_normed.convolutionExists_left (lsmul ℝ ℝ)
      φ.continuous_normed hs.locallyIntegrable x
  have h₃ : Integrable w := φ.integrable_normed
  have he := integral_mono (h₁.const_mul (2*a)) (h₂.add (h₃.const_mul (a^2)))
    (fun t => show 2*a*(w t * u (x-t)) ≤ w t * u (x-t)^2 + a^2*w t by
      linarith only [mul_nonneg (show 0 ≤ w t from φ.nonneg_normed _) (sq_nonneg (u (x-t)-a))])
  simp only [Pi.add_apply] at he
  rw [integral_const_mul,integral_add h₂ (h₃.const_mul _),integral_const_mul,
    show (∫ t, w t) = 1 from φ.integral_normed] at he
  change 2*a*a ≤ smooth φ (fun z => u z ^ 2) x + a^2*1 at he
  change a^2 ≤ _
  linarith only [he]

theorem smooth_contract (hu : Integrable u) (hs : MemLp u 2) :
    MemLp (smooth φ u) 2 ∧ (∫ z, smooth φ u z ^ 2) ≤ ∫ z, u z ^ 2 := by
  have hc : Continuous (smooth φ u) :=
    φ.hasCompactSupport_normed.continuous_convolution_left (lsmul ℝ ℝ)
      φ.continuous_normed hu.locallyIntegrable
  have hi : Integrable (smooth φ (fun z => u z ^ 2)) :=
    φ.integrable_normed.integrable_convolution (lsmul ℝ ℝ) hs.integrable_sq
  have ht : Integrable (fun z => smooth φ u z ^ 2) := by
    refine hi.mono' ((hc.pow 2).aestronglyMeasurable) ?_
    filter_upwards with z
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact square_smooth φ hu hs.integrable_sq z
  refine ⟨(memLp_two_iff_integrable_sq hc.aestronglyMeasurable).mpr ht,
    (integral_mono ht hi (square_smooth φ hu hs.integrable_sq)).trans_eq ?_⟩
  rw [smooth,integral_convolution (lsmul ℝ ℝ) φ.integrable_normed hs.integrable_sq,
    φ.integral_normed,lsmul_apply,one_smul]

theorem smooth_ae (hu : Integrable u) :
    ∀ᵐ z, Tendsto (fun n => smooth (mollifier n) u z) atTop (𝓝 (u z)) := by
  have hm : ∀ᶠ n in atTop, (mollifier n).rOut ≤ 2 * (mollifier n).rIn :=
    Eventually.of_forall fun n => by simp [mollifier]; linarith
  exact ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
    radius_zero hm hu.locallyIntegrable

theorem smooth_strong (hu : Integrable u) (hs : MemLp u 2) :
    Tendsto (fun n => eLpNorm (fun z => smooth (mollifier n) u z - u z) 2 volume)
      atTop (𝓝 0) :=
  strong_of_ae hs (fun n => (smooth_contract (mollifier n) hu hs).1)
    (fun n => (smooth_contract (mollifier n) hu hs).2) (smooth_ae hu)
end

section
/-! Local strong approximation of a reading by smooth functions. -/

open Radial

theorem Reading.approximate {U ρ : Plane → ℝ} {V : Plane → Fin 2 → ℝ} {E : ℝ}
    (hr : Reading punctured ρ U V E) {K : Set Plane} (hk : IsCompact K) (hi : K ⊆ punctured) :
    ∃ u : ℕ → Plane → ℝ, (∀ n, ContDiff ℝ ∞ (u n)) ∧
      (∀ᵐ z ∂volume.restrict K, Tendsto (fun n => u n z) atTop (𝓝 ((U/ρ) z))) ∧
      (∀ i, Tendsto (fun n => eLpNorm (fun z => Effective.grad axes (u n) z i - V z i)
        2 (volume.restrict K)) atTop (𝓝 0)) := by
  obtain ⟨Ω,ho,hK,hΩ,hc⟩ := exists_open_between_and_isCompact_closure hk open_punctured hi
  have : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by
      rw [Measure.restrict_apply_univ]
      exact (measure_mono subset_closure).trans_lt hc.measure_lt_top⟩
  have hs := hr.localSob Ω ho hc hΩ
  have hu : Integrable (Ω.indicator (U/ρ)) :=
    (integrable_indicator_iff ho.measurableSet).mpr (hs.value.integrable (by norm_num))
  refine ⟨fun n => smooth (mollifier n) (Ω.indicator (U/ρ)),?_,?_,?_⟩
  · exact fun n => (mollifier n).hasCompactSupport_normed.contDiff_convolution_left
      (lsmul ℝ ℝ) (mollifier n).contDiff_normed hu.locallyIntegrable
  · filter_upwards [ae_restrict_mem hk.measurableSet,ae_restrict_of_ae (smooth_ae hu)]
      with z hz ht
    rwa [indicator_of_mem (hK hz)] at ht
  intro i
  let v := Ω.indicator (fun z => V z i)
  have hv : Integrable v := (integrable_indicator_iff ho.measurableSet).mpr
    ((hs.field i).integrable (by norm_num))
  have hv' : MemLp v 2 :=
    (memLp_indicator_iff_restrict ho.measurableSet.nullMeasurableSet).mpr (hs.field i)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (smooth_strong hv hv')
    (Eventually.of_forall fun _ => bot_le) ?_
  obtain ⟨δ,hδ,hδ'⟩ := hk.exists_cthickening_subset_open ho hK
  filter_upwards [radius_zero.eventually_lt_const hδ] with n hn
  refine le_trans (le_of_eq ?_) (eLpNorm_mono_measure _ (Measure.restrict_le_self
    (s := K) (μ := volume)))
  apply eLpNorm_congr_ae
  filter_upwards [ae_restrict_mem hk.measurableSet] with z hz
  have hx : closedBall z (mollifier n).rOut ⊆ Ω := by
    intro y hy
    exact hδ' (mem_cthickening_of_dist_le _ _ _ _ hz ((mem_closedBall.mp hy).trans hn.le))
  exact congrArg₂ (· - ·) (smooth_weak _ ho hs hu z hx i)
    (indicator_of_mem (hK hz) (fun z => V z i)).symm
end

end AlternatingHeight.Heat.UpperVariance

end

noncomputable section
/-! An integrable quadratic envelope along a simultaneous subsequence. -/

open MeasureTheory Filter Finset
open scoped Topology ENNReal

namespace AlternatingHeight.Heat.UpperVariance

theorem dom_subseq {I : Type} [Fintype I] {ν : Measure Plane} {v : ℕ → I → Plane → ℝ}
    {V : I → Plane → ℝ} (hv : ∀ n i, MemLp (v n i) 2 ν) (hV : ∀ i, MemLp (V i) 2 ν)
    (ht : ∀ i, Tendsto (fun n => eLpNorm (fun z => v n i z - V i z) 2 ν) atTop (𝓝 0)) :
    ∃ σ : ℕ → ℕ, Tendsto σ atTop atTop ∧ ∃ G : Plane → ℝ, Integrable G ν ∧
      ∀ᵐ z ∂ν, 0 ≤ G z ∧ (∀ n i, (v (σ n) i z)^2 ≤ G z) ∧
        ∀ i, Tendsto (fun n => v (σ n) i z) atTop (𝓝 (V i z)) := by
  have he (n : ℕ) : ∀ᶠ j in atTop, ∀ i, eLpNorm (v j i - V i) 2 ν <
      ENNReal.ofReal ((1/2:ℝ)^n) :=
    eventually_all.mpr fun i => (ht i).eventually_lt_const (ENNReal.ofReal_pos.mpr (by positivity))
  choose σ hs using fun n => ((eventually_ge_atTop n).and (he n)).exists
  let w (n : ℕ) (i : I) := v (σ n) i - V i
  have hw (n i) : MemLp (w n i) 2 ν := (hv _ i).sub (hV i)
  let y (i : I) (n : ℕ) := (hw n i).norm.toLp _
  have hy (i) : ∑' n, ‖y i n‖ₑ ≠ ∞ := by
    refine ne_of_lt (lt_of_le_of_lt ?_ summable_geometric_two.tsum_ofReal_lt_top)
    apply ENNReal.tsum_le_tsum
    intro n
    simpa only [y,Lp.enorm_toLp,eLpNorm_norm _ (hw n i).aestronglyMeasurable]
      using (show eLpNorm (w n i) 2 ν ≤ ENNReal.ofReal ((1/2:ℝ)^n) from ((hs n).2 i).le)
  let H (i : I) := ∑' n, y i n

  have hh : ∀ᵐ z ∂ν, ∀ i, HasSum (fun n => ‖w n i z‖) (H i z) := by
    apply ae_all_iff.mpr
    intro i
    have hx : ∀ᵐ z ∂ν, ∀ n, y i n z = ‖w n i z‖ :=
      ae_all_iff.mpr fun n => (hw n i).norm.coeFn_toLp
    filter_upwards [hx,Lp.hasSum_coeFn_tsum (hy i)] with z hz ht
    simpa only [hz,H] using ht
  let G := fun z => ∑ i, (‖V i z‖ + H i z)^2
  have hi : Integrable G ν := integrable_finsetSum _ fun i _ =>
    ((hV i).norm.add (Lp.memLp (H i))).integrable_sq
  refine ⟨σ,tendsto_atTop_mono (fun n => (hs n).1) tendsto_id,G,hi,?_⟩
  filter_upwards [hh] with z hz
  refine ⟨sum_nonneg (fun _ _ => sq_nonneg _),?_,?_⟩
  · intro n i
    have hl : ‖v (σ n) i z - V i z‖ ≤ H i z := by
      rw [← (hz i).tsum_eq]
      exact (hz i).summable.le_tsum n fun _ _ => norm_nonneg _
    refine le_trans ?_ (single_le_sum (f := fun i => (‖V i z‖ + H i z)^2)
      (fun _ _ => sq_nonneg _) (mem_univ i))
    rw [← sq_abs,← Real.norm_eq_abs]
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_le_norm_add_norm_sub' _ _).trans
      (add_le_add le_rfl hl)) _
  intro i
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (hz i).summable.tendsto_atTop_zero

end AlternatingHeight.Heat.UpperVariance

end

noncomputable section
/-! Data of simultaneous local H¹ approximations of the four readings. -/

open ASM.Paper ASM.Paper.Surface Set MeasureTheory Filter
open scoped Topology Classical ContDiff

namespace AlternatingHeight.Heat.UpperVariance
open Radial Effective.Rigid

namespace Recovery

def values (U : Plane → ℝ) (z : Plane) (i : Dir) := (U / ρ i.val) z

def weighted (z : Plane) (b : Gradients) (i : Dir) := ρ i.val z • b i

def family (U : Plane → ℝ) (b : Plane → Gradients) (E : ℝ) : Prop :=
  ∀ i : Dir, Reading punctured (ρ i.val) U (fun z => b z i) E

structure Approx (K : Set Plane) (a : Plane → Values) (b : Plane → Gradients) where
  u : ℕ → Dir → Plane → ℝ
  smooth : ∀ n i, ContDiff ℝ ∞ (u n i)
  G : Plane → ℝ
  integ : Integrable G (volume.restrict K)
  approx : ∀ᵐ z ∂volume.restrict K, 0 ≤ G z ∧
    (∀ n i j, (Effective.grad axes (u n i) z j)^2 ≤ G z) ∧
    Tendsto (fun n i => u n i z) atTop (𝓝 (a z)) ∧
    Tendsto (fun n i => Effective.grad axes (u n i) z) atTop (𝓝 (b z))

end Recovery
end AlternatingHeight.Heat.UpperVariance

end

noncomputable section
/-! Simultaneous local approximation for the four readings. -/

open Set MeasureTheory Filter
open scoped Topology Classical ContDiff

namespace AlternatingHeight.Heat.UpperVariance.Recovery
open Radial

theorem family.approx {U : Plane → ℝ} {b : Plane → Gradients} {E : ℝ}
    (h : family U b E) {K : Set Plane} (hk : IsCompact K) (hi : K ⊆ punctured) :
    Nonempty (Approx K (values U) b) := by
  choose u hu ha ht using fun i => (h i).approximate hk hi
  let v (n : ℕ) (p : Dir × Fin 2) (z : Plane) :=
    Effective.grad axes (u p.1 n) z p.2
  let V (p : Dir × Fin 2) (z : Plane) := b z p.1 p.2
  have hv (n p) : MemLp (v n p) 2 (volume.restrict K) := by
    have hc : Continuous (v n p) :=
      ((hu p.1 n).continuous_fderiv (by simp)).clm_apply continuous_const
    exact (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).mpr
      ((hc.pow 2).continuousOn.integrableOn_compact hk)
  have hV (p) : MemLp (V p) 2 (volume.restrict K) :=
    ((h p.1).on_compact hk hi).field p.2
  obtain ⟨σ,hs,G,hG,hg⟩ := dom_subseq hv hV (fun p => ht p.1 p.2)
  refine ⟨⟨fun n i => u i (σ n),fun n i => hu i (σ n),G,hG,?_⟩⟩
  filter_upwards [hg,ae_all_iff.mpr ha] with z hz h'
  exact ⟨hz.1,fun n i j => hz.2.1 n (i,j),
    tendsto_pi_nhds.mpr fun i => (h' i).comp hs,
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => hz.2.2 (i,j)⟩

end AlternatingHeight.Heat.UpperVariance.Recovery

end

noncomputable section
/-! The joint truncation converges in the linear term of the
variational functional. -/

open ASM.Paper ASM.Paper.Surface Set MeasureTheory Filter
open scoped Topology

namespace AlternatingHeight.Heat.UpperVariance.Recovery
open Radial

variable {U : Plane → ℝ} {b : Plane → Gradients} {E : ℝ}

theorem family.linear (h : family U b E) (f : Test)
    (hu : Integrable (fun z => extend f z * U z)) (hf : tsupport (extend f) ⊆ punctured) :
    Tendsto (fun t : ℝ => ∫ z, (extend f z * U z) * theta t (values U z))
      (𝓝[>] 0) (𝓝 (∫ z, extend f z * U z)) := by
  have ha : AEMeasurable (values U) (volume.restrict punctured) :=
    aemeasurable_pi_iff.mpr fun i => (h i).meas.1.aemeasurable
  refine tendsto_integral_filter_of_dominated_convergence
    (fun z => ‖extend f z * U z‖) ?_ ?_ hu.norm ?_
  · filter_upwards with t
    have ht := (aestronglyMeasurable_indicator_iff open_punctured.measurableSet).mpr
      ((theta_cont t).measurable.comp_aemeasurable ha).aestronglyMeasurable
    apply (hu.aestronglyMeasurable.mul ht).congr
    filter_upwards with z
    by_cases hz : z ∈ punctured
    · rw [Pi.mul_apply,indicator_of_mem hz]
      rfl
    have he : extend f z = 0 := image_eq_zero_of_notMem_tsupport (fun hx => hz (hf hx))
    simp [he]
  · filter_upwards with t
    filter_upwards with z
    rw [norm_mul,Real.norm_of_nonneg (theta_mem t (values U z)).1]
    exact mul_le_of_le_one_right (norm_nonneg _) (theta_mem ..).2
  filter_upwards with z
  have ht : Continuous (fun t => theta t (values U z)) :=
    (show Continuous (fun t => denom t (values U z)) by unfold denom; fun_prop).inv₀
      fun _ => (denom_pos ..).ne'
  simpa [theta,denom] using (ht.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto.const_mul
    (extend f z * U z)

end AlternatingHeight.Heat.UpperVariance.Recovery

end

noncomputable section
/-! The variational upper bound for smooth tests weighted by one activity. -/

open ASM.Paper ASM.Paper.Surface ASM.Paper.Stationary
open Set Filter MeasureTheory

namespace AlternatingHeight.Heat.UpperVariance
open Radial Effective.Rigid

theorem smooth_ground (f : Test) {u : Plane → ℝ} (hu : Effective.Test punctured u) :
    2 * (∫ z, extend f z * (ρ .id z * u z)) -
      (∫ z in punctured, ρ .id z ^ 2 * Effective.quad (matrix Radial.stiffness z)
        (Effective.grad axes u z)) ≤ dirichlet f := by
  have hw : Effective.Test punctured (ρ .id * u) := by
    rw [mul_comm]
    exact test_mul hu flat_field.analytic
  have hv : Effective.Test liquid (ρ .id * u) := hw.mono sdiff_subset
  have hi : (∫ z in punctured, ρ .id z ^ 2 * Effective.quad (matrix Radial.stiffness z)
        (Effective.grad axes u z)) = energy (ρ .id * u) := by
    rw [← Recover.isometry open_punctured sdiff_subset flat_field hw hu rfl]
    apply integral_congr_ae
    filter_upwards with z
    simp only [Effective.quad,Effective.dot,weighted,ρ,Fin.sum_univ_two]
    ring
  rw [hi]
  refine (values_lub f).1 ⟨ρ .id * u,hv,?_⟩
  rw [surface_eq,setIntegral_eq_integral_of_forall_compl_eq_zero
    (f := fun z => extend f z * (ρ .id * u) z)
    (fun z hz => by rw [hv.out hz,mul_zero])]
  rfl

end AlternatingHeight.Heat.UpperVariance

end

noncomputable section
/-! Elementary inequalities for the physical quadratic form, in
particular a domination independent of the truncation parameter. -/

open ASM.Paper ASM.Paper.Surface Set MeasureTheory Filter
open scoped Topology Classical ContDiff

namespace AlternatingHeight.Heat.UpperVariance
open Radial Effective.Rigid

namespace Recovery

def Q (z : Plane) (v : Vec) := Effective.quad (matrix Radial.stiffness z) v

variable {z : Plane} {t : ℝ}

theorem Q_nonneg (hz : z ∈ punctured) (v : Vec) : 0 ≤ Q z v := by
  let M := matrix Radial.stiffness z
  have h := physical_model.pos z hz
  have ht : 0 < basisMat M := h.det_pos
  have hs : M 1 0 = M 0 1 := h.symm
  change 0 ≤ Effective.quad M v
  apply nonneg_of_mul_nonneg_right _ (show 0 < M 0 0 from h.fst)
  simp only [Effective.quad,Fin.sum_univ_two,hs]
  simp only [basisMat,det,hs] at ht
  nlinarith only [sq_nonneg (M 0 0*v 0 + M 0 1*v 1),mul_nonneg ht.le (sq_nonneg (v 1))]

theorem Q_cont (z : Plane) : Continuous (Q z) := by
  unfold Q Effective.quad
  fun_prop

theorem Q_smul (z : Plane) (a : ℝ) (u : Vec) : Q z (a • u) = a^2 * Q z u := by
  simp only [Q,Effective.quad,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

@[simp] theorem Q_zero (z : Plane) : Q z 0 = 0 := by simp [Q,Effective.quad]

theorem Q_add (hz : z ∈ punctured) (ht : 0 < t) (u v : Vec) :
    Q z (u + v) ≤ (1+t)*Q z u + (1+1/t)*Q z v := by
  have he : t * ((1+t)*Q z u + (1+1/t)*Q z v - Q z (u+v)) = Q z (t • u - v) := by
    simp only [Q,Effective.quad,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,
      smul_eq_mul,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by field_simp; ring
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right (he.trans_ge (Q_nonneg hz _)) ht)

theorem Q_sum (hz : z ∈ punctured) (V : Gradients) :
    Q z (∑ i, V i) ≤ Fintype.card Dir * ∑ i, Q z (V i) := by
  let A := matrix Radial.stiffness z
  have hs : ∀ i j, A i j = A j i := by
    intro i j
    have hh : A 1 0 = A 0 1 := (physical_model.pos z hz).symm
    fin_cases i <;> fin_cases j <;> simp [hh]
  have hi (i j : Dir) :
      Effective.dot A (V i) (V j) ≤ (Q z (V i) + Q z (V j))/2 := by
    have ht : 0 ≤ Effective.quad A (V j - V i) := Q_nonneg hz _
    rw [Effective.quad_sub hs] at ht
    change _ ≤ (Effective.quad A (V i) + Effective.quad A (V j))/2
    linarith
  calc
    _ = ∑ i, ∑ j, Effective.dot A (V i) (V j) := Effective.quad_sum hs V
    _ ≤ ∑ i, ∑ j, (Q z (V i) + Q z (V j))/2 :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hi i j
    _ = _ := by
      simp only [← Finset.sum_div,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
        nsmul_eq_mul,← Finset.mul_sum]
      ring

def adjusted (t : ℝ) (a : Values) (V : Gradients) :=
  theta t a • V ref - ∑ i, coeff t a i i • V i

theorem adjusted_bound (hz : z ∈ punctured) (t : ℝ) (a : Values) (V : Gradients) :
    Q z (adjusted t a V) ≤
      2 * Q z (V ref) + 2 * (Fintype.card Dir * (4 * ∑ i, Q z (V i))) := by
  rw [adjusted,sub_eq_add_neg]
  apply (Q_add hz one_pos ..).trans
  norm_num only [one_div,inv_one,one_add_one_eq_two]
  rw [Q_smul,← neg_one_smul ℝ (∑ i, coeff t a i i • V i),Q_smul]
  norm_num
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    (mul_le_mul_of_nonneg_left ((Q_sum hz _).trans ?_) (by norm_num))
  · exact mul_le_of_le_one_left (Q_nonneg hz _) (pow_le_one₀ (theta_mem t a).1 (theta_mem t a).2)
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Q_smul]
  have hc := pow_le_pow_left₀ (abs_nonneg _) (coeff_le t a i i) 2
  norm_num at hc
  exact mul_le_mul_of_nonneg_right hc (Q_nonneg hz _)

end Recovery
end AlternatingHeight.Heat.UpperVariance

end

noncomputable section
/-! Dominated convergence for the jointly truncated readings after
the local activity has been factored out of the quadratic form. -/

open ASM.Paper ASM.Paper.Surface Set MeasureTheory Filter
open scoped Topology Classical

namespace AlternatingHeight.Heat.UpperVariance
open Radial Effective.Rigid

namespace Recovery
variable {U : Plane → ℝ} {b : Plane → Gradients} {E : ℝ}

local notation "ν" => volume.restrict punctured

private theorem family.meas (h : family U b E) (t : ℝ) :
    AEStronglyMeasurable (fun z => Q z (adjusted t (values U z) (weighted z (b z)))) ν := by
  have ha : AEMeasurable (values U) ν :=
    aemeasurable_pi_iff.mpr fun i => (h i).meas.1.aemeasurable
  have hv : AEMeasurable (fun z => weighted z (b z)) ν := by
    refine aemeasurable_pi_iff.mpr fun i => aemeasurable_pi_iff.mpr fun j => ?_
    have hr : AEStronglyMeasurable (ρ i.val) ν :=
      ContinuousOn.aestronglyMeasurable
        (fun _ hz => (Side.continuous_activity _ hz.1).continuousWithinAt)
        open_punctured.measurableSet
    exact (hr.mul ((h i).meas.2 j)).aemeasurable
  have hM : AEMeasurable (Radial.matrix Radial.stiffness) ν :=
    aemeasurable_pi_iff.mpr fun i => aemeasurable_pi_iff.mpr fun j =>
      ((physical_model.analytic i j).continuousOn.aestronglyMeasurable
        open_punctured.measurableSet).aemeasurable
  have hc : Continuous (fun x : Values × Gradients × (Fin 2 → Fin 2 → ℝ) =>
      Effective.quad x.2.2 (adjusted t x.1 x.2.1)) := by
    have ht := theta_cont t
    unfold Effective.quad adjusted coeff
    fun_prop
  exact (hc.measurable.comp_aemeasurable (ha.prodMk (hv.prodMk hM))).aestronglyMeasurable

private def major (b : Plane → Gradients) (z : Plane) :=
  2 * Q z (weighted z (b z) ref) +
    2 * (Fintype.card Dir * (4 * ∑ i, Q z (weighted z (b z) i)))

private theorem family.major_integrable (h : family U b E) : Integrable (major b) ν := by
  have hi (i : Dir) : Integrable (fun z => Q z (weighted z (b z) i)) ν := by
    simp only [weighted,Q_smul]
    exact (h i).finite
  exact ((hi ref).const_mul 2).add
    ((((integrable_finsetSum _ (fun i _ => hi i)).const_mul 4).const_mul _).const_mul 2)

private theorem major_le (b : Plane → Gradients) (U : Plane → ℝ) (t : ℝ) :
    ∀ᵐ z ∂ν, ‖Q z (adjusted t (values U z) (weighted z (b z)))‖ ≤ major b z := by
  filter_upwards [ae_restrict_mem open_punctured.measurableSet] with z hz
  rw [Real.norm_eq_abs,abs_of_nonneg (Q_nonneg hz _)]
  exact adjusted_bound hz t (values U z) (weighted z (b z))

theorem family.integ (h : family U b E) (t : ℝ) :
    IntegrableOn (fun z => Q z (adjusted t (values U z) (weighted z (b z)))) punctured :=
  h.major_integrable.mono' (h.meas t) (major_le b U t)

theorem family.limit (h : family U b E) :
    Tendsto (fun t : ℝ => ∫ z in punctured, Q z (adjusted t (values U z) (weighted z (b z))))
      (𝓝[>] 0) (𝓝 (∫ z in punctured, ρ .id z ^ 2 * Q z (b z ref))) := by
  refine tendsto_integral_filter_of_dominated_convergence (major b)
    (Eventually.of_forall h.meas) (Eventually.of_forall (major_le b U)) h.major_integrable ?_
  filter_upwards with z
  have ht : Continuous (fun t => theta t (values U z)) :=
    (show Continuous (fun t => denom t (values U z)) by unfold denom; fun_prop).inv₀
      fun _ => (denom_pos ..).ne'
  have hc : Continuous (fun t => adjusted t (values U z) (weighted z (b z))) := by
    unfold adjusted coeff
    fun_prop
  have h0 : adjusted 0 (values U z) (weighted z (b z)) = ρ .id z • b z ref := by
    simp [adjusted,coeff,theta,denom,weighted,ref]
  have hh := (((Q_cont z).comp hc).tendsto 0).mono_left
    (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  simpa only [Function.comp_def,h0,Q_smul] using hh

end Recovery
end AlternatingHeight.Heat.UpperVariance

end

noncomputable section
/-! Algebraic recovery of a single weighted gradient. The simultaneous
truncation bounds the error at a cutoff by the smallest activity. -/

open ASM.Paper ASM.Paper.Surface Set

namespace AlternatingHeight.Heat.UpperVariance
open Radial Effective.Rigid

namespace Recovery
variable {z : Plane} {t ε c : ℝ}

private theorem values_mul (hz : z ∈ punctured) (U : Plane → ℝ) (i : Dir) :
    ρ i.val z * values U z i = U z := by
  have hp : 0 < ρ i.val z := Side.activity_pos i.val hz.1
  exact mul_div_cancel₀ _ hp.ne'

theorem ρ_cut (hz : z ∈ punctured) (t : ℝ) (U : Plane → ℝ) :
    ρ .id z * cut t (values U z) = U z * theta t (values U z) := by
  change ρ ref.val z * (theta t (values U z) * values U z ref) = _
  rw [mul_comm (theta ..),← mul_assoc,values_mul hz]

private theorem cut_min (hz : z ∈ punctured) (ht : 0 < t) (U : Plane → ℝ) :
    |ρ .id z * cut t (values U z)| ≤ 1/t * μ z := by
  have h (R : Reflection) (hR : R ∈ Reflection.rules) :
      |ρ .id z * cut t (values U z)| ≤ 1/t * ρ R z := by
    let i : Dir := ⟨R,hR⟩
    rw [ρ_cut hz,show U z * theta t (values U z) =
        (theta t (values U z) * values U z i) * ρ R z by
      rw [mul_assoc,mul_comm (values ..),values_mul hz U i,mul_comm],
      abs_mul,abs_of_pos (show 0 < ρ R z from Side.activity_pos R hz.1)]
    refine mul_le_mul_of_nonneg_right ?_ (Side.activity_pos R hz.1).le
    rw [le_div_iff₀ ht]
    conv_lhs => rhs; rw [← abs_of_pos ht]
    rw [← abs_mul,mul_assoc,mul_comm (values ..)]
    exact coord t _ _
  have hp : 0 ≤ 1/t := by positivity
  simp only [μ,mul_min_of_nonneg _ _ hp,le_min_iff]
  exact ⟨⟨h .id (by simp [Reflection.rules]),h .row (by simp [Reflection.rules])⟩,
    h .col (by simp [Reflection.rules]),h .half (by simp [Reflection.rules])⟩

private theorem weighted_chain (hz : z ∈ punctured) (t : ℝ) (U : Plane → ℝ)
    (b : Gradients) :
    ρ .id z • chain t (values U z) b = adjusted t (values U z) (weighted z b) := by
  have he (i : Dir) : ρ ref.val z * coeff t (values U z) ref i =
      coeff t (values U z) i i * ρ i.val z := by
    unfold coeff
    linear_combination 2 * (theta t (values U z))^2 * t^2 * values U z i *
      (values_mul hz U ref - values_mul hz U i)
  rw [chain,smul_sub,Finset.smul_sum,adjusted,smul_comm (ρ .id z)]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [weighted,smul_smul,smul_smul]
  exact congrArg (· • b i) (he i)

theorem field_le (hz : z ∈ punctured) (ht : 0 < t) (he : 0 < ε) (hc : c ∈ Icc 0 1)
    (U : Plane → ℝ) (b : Gradients) (v : Vec) :
    ρ .id z ^ 2 * Q z (field t (values U z) b c v) ≤
      (1+ε) * Q z (adjusted t (values U z) (weighted z b)) +
      ((1+1/ε) * (1/t)^2) * (μ z ^ 2 * Q z v) := by
  rw [← Q_smul,field,smul_add,smul_comm (ρ .id z) c,weighted_chain hz,smul_smul]
  apply (Q_add hz he ..).trans
  rw [Q_smul,Q_smul]
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ (by positivity)) ?_
  · exact mul_le_of_le_one_left (Q_nonneg hz _) (pow_le_one₀ hc.1 hc.2)
  have hh := pow_le_pow_left₀ (abs_nonneg _) (cut_min hz ht U) 2
  rw [sq_abs,mul_pow (1/t)] at hh
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hh (Q_nonneg hz v))
    (show 0 ≤ 1 + 1/ε by positivity)).trans_eq (by ring)

end Recovery
end AlternatingHeight.Heat.UpperVariance
