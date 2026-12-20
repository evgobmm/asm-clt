module

public import ASMCLT.Heat.Outer
public import ASMCLT.Heat.JetModel
public import ASMCLT.Heat.SparseTailMarks
public import Mathlib.Geometry.Manifold.SmoothApprox

@[expose] public section

noncomputable section
/-! Local Sobolev data and a global energy bound for a common
unnormalized reading U, expressed relative to a positive activity. -/

open Set MeasureTheory

namespace AlternatingHeight.Heat.UpperVariance

structure Reading (Ω : Set Plane) (ρ U : Plane → ℝ) (V : Plane → Fin 2 → ℝ) (E : ℝ) : Prop where
  localSob : ∀ K : Set Plane, IsOpen K → IsCompact (closure K) → closure K ⊆ Ω →
    Effective.Sobolev Radial.axes (volume.restrict K) K (U/ρ) V
  finite : IntegrableOn (fun z => ρ z ^ 2 *
    Effective.quad (Radial.matrix Radial.stiffness z) (V z)) Ω
  bound : (∫ z in Ω, ρ z ^ 2 *
    Effective.quad (Radial.matrix Radial.stiffness z) (V z)) ≤ E

end AlternatingHeight.Heat.UpperVariance

end

noncomputable section
/-! Recover the unsmoothed reading and the full energy bound from
the marked Poisson solve for a mesh observable. -/

open ASM.Paper.Surface Set Filter MeasureTheory
open scoped Topology Classical

namespace AlternatingHeight.Heat.UpperVariance
open Edge Moves Radial

variable {W : ∀ n, ASM n} {R : ∀ n, Rank (Board (sites n) (W n))}
    {U : Ultrafilter ℕ} {f m ρ : Plane → ℝ} {δ B E : ℝ}
    {M : Effective.Rigid.Tensor}

local notation "ℓ" => (U : Filter ℕ)
local notation "ν" => volume.restrict AlternatingHeight.square
local notation "m₀" => fun n => scaledMass (R n)
local notation "K₀" => fun n => operator (R n)

/-- This unnormalized reading can be compared across different ranks. -/
structure Response (U : Ultrafilter ℕ) (W : ∀ n, ASM n) (f F : Plane → ℝ) : Prop where
  mem : ∀ K : Set Plane, IsOpen K → IsCompact (closure K) → closure K ⊆ liquid →
    MemLp F 2 (volume.restrict K)
  read : ∀ φ, Effective.Test liquid φ →
    Tendsto (fun n => meshCov (W n) f φ) (U : Filter ℕ) (𝓝 (∫ z, φ z * F z))

private theorem solve (hl : ℓ ≤ atTop) (hδ : 0 < δ) (h : ∀ᶠ n in ℓ, Bulk (R n) δ)
    (hb : ∀ x, |f x| ≤ B) :
    ∃ q : ∀ n, Edge (Board (sites n) (W n)) → ℝ,
      (∀ᶠ n in ℓ, (R n).graph.div (q n) = meshScore (W n) f) ∧
      (∀ᶠ n in ℓ, pair (m₀ n) (q n) (q n) ≤ 36864 / δ * (36864 * (6 * B^2))) ∧
      (∀ᶠ n in ℓ, pair (m₀ n) (q n) (K₀ n (q n)) ≤ meshCov (W n) f f) := by
  let ok (n : ℕ) := Bulk (R n) δ ∧ 0 < n
  let q (n : ℕ) := if hi : ok n then (hi.1.solve hδ hi.2 f).choose else 0
  have hx : ∀ᶠ n in ℓ, (R n).graph.div (q n) = meshScore (W n) f ∧
      pair (m₀ n) (q n) (q n) ≤ 36864 / δ * (36864 * (6 * B^2)) ∧
      pair (m₀ n) (q n) (K₀ n (q n)) ≤ meshCov (W n) f f := by
    filter_upwards [h.and ((eventually_gt_atTop 0).filter_mono hl)] with n hn
    have hi : ok n := hn
    simp only [q,dite_eq_left hi]
    obtain ⟨hd,he,hm⟩ := (hi.1.solve hδ hi.2 f).choose_spec
    rw [he,← meshCov_eq hi.2 hd] at hm ⊢
    exact ⟨hd,hm.trans (mul_le_mul_of_nonneg_left (meshCov_le _ hi.2 hb) (by positivity)),le_rfl⟩
  exact ⟨q,hx.mono fun _ i => i.1,hx.mono fun _ i => i.2.1,hx.mono fun _ i => i.2.2⟩

theorem sob_congr {K : Set Plane} {u v : Plane → ℝ} {V : Plane → Fin 2 → ℝ}
    (hu : Effective.Sobolev axes (volume.restrict K) K u V)
    (he : u =ᵐ[volume.restrict K] v) : Effective.Sobolev axes (volume.restrict K) K v V := by
  refine ⟨hu.value.ae_eq he,hu.field,?_⟩
  intro φ hφ i
  rw [integral_congr_ae (he.symm.mono fun z hz => congrArg (Effective.grad axes φ z i * ·) hz)]
  exact hu.parts φ hφ i

private theorem expense {V : Plane → Fin 2 → ℝ}
    (hM : ∀ᵐ z ∂volume.restrict punctured, ∀ i j,
      M z i j = ρ z ^ 2 * Radial.matrix Radial.stiffness z i j)
    (hi : IntegrableOn (fun z => Effective.quad (M z) (V z)) liquid ν)
    (hb : (∫ z in liquid, Effective.quad (M z) (V z) ∂ν) ≤ E) :
    IntegrableOn (fun z => ρ z ^ 2 * Effective.quad (Radial.matrix Radial.stiffness z) (V z)) punctured ∧
      (∫ z in punctured, ρ z ^ 2 * Effective.quad (Radial.matrix Radial.stiffness z) (V z)) ≤ E := by
  have he : (ν).restrict liquid = volume.restrict punctured := by
    rw [Measure.restrict_restrict_of_subset liquid_subset]
    apply Measure.restrict_congr_set
    have hn : ∀ᵐ z : Plane, z ≠ (1/2,1/2) := by apply ae_iff.mpr; simp
    filter_upwards [hn] with z hz
    simp only [punctured,Set.mem_sdiff,mem_singleton_iff,hz,not_false_eq_true,and_true]
  have hq : (fun z => Effective.quad (M z) (V z)) =ᵐ[volume.restrict punctured]
      fun z => ρ z ^ 2 * Effective.quad (Radial.matrix Radial.stiffness z) (V z) := by
    filter_upwards [hM] with z hz
    simp only [Effective.quad,hz,Finset.mul_sum,mul_assoc]
  unfold IntegrableOn at hi
  rw [he] at hi hb
  exact ⟨hi.congr hq,(integral_congr_ae hq).symm.trans_le hb⟩

set_option maxHeartbeats 800000 in
theorem response (hl : ℓ ≤ atTop) (hδ : 0 < δ) (h : ∀ᶠ n in ℓ, Bulk (R n) δ)
    (hb : ∀ x, |f x| ≤ B) (hE : Tendsto (fun n => meshCov (W n) f f) ℓ (𝓝 E))
    (hM : Effective.Represents axes ν liquid M (physicalForm U R))
    (hp : ∀ Ω : Set Plane, IsOpen Ω → IsCompact (closure Ω) → closure Ω ⊆ liquid →
      Effective.Patch axes ν Ω m M (physicalForm U R) ℓ m₀ K₀ (labels R))
    (hm : ∀ z ∈ liquid, m z = ρ z)
    (hA : ∀ᵐ z ∂volume.restrict punctured, ∀ i j,
      M z i j = ρ z ^ 2 * Radial.matrix Radial.stiffness z i j) :
    ∃ F V, Response U W f F ∧ Reading punctured ρ F V E := by
  let : IsFiniteMeasure ν :=
    ⟨by rw [Measure.restrict_apply_univ]; exact compact_square.measure_lt_top⟩
  obtain ⟨s,ho,hs,hΩ,hk⟩ := liquid_exhaustion
  have hlinks : ∀ᶠ n in ℓ, Links (m₀ n) (K₀ n) (scaledLink (R n)) (scaledKill (R n)) :=
    (h.and ((eventually_gt_atTop 0).filter_mono hl)).mono fun _ h' => h'.1.links h'.2
  obtain ⟨q,hq,hl2,he⟩ := solve hl hδ h hb
  obtain ⟨u,V,hV,hr,_,hi,hi'⟩ := hM.full_energy ho hs hΩ (fun i => (hk i).1)
    (fun i => (hk i).2) (fun i => hp _ (ho i) (hk i).1 (hk i).2) hlinks hl2 he hE
  have hlocal (K : Set Plane) (hc : IsCompact (closure K)) (hu : closure K ⊆ liquid) :
      MemLp m ⊤ (volume.restrict K) ∧ (∀ᵐ z ∂volume.restrict K, 0 < m z) ∧
      Effective.Sobolev axes (volume.restrict K) K u V := by
    obtain ⟨i,hsi⟩ := hc.elim_directed_cover s ho (hΩ ▸ hu) hs.directed_le
    have hKs : K ⊆ s i := subset_closure.trans hsi
    have hle := Measure.restrict_mono hKs (le_refl ν)
    rw [← Measure.restrict_restrict_of_subset (μ := volume)
      ((subset_closure.trans hu).trans liquid_subset)]
    exact ⟨(hV i).weight.mono_measure hle,ae_mono hle (hV i).pos,(hV i).sob.restrict hKs⟩
  obtain ⟨hi,hi'⟩ := expense hA hi hi'
  refine ⟨fun z => u z * m z,V,⟨?_,?_⟩,⟨?_,hi,hi'⟩⟩
  · intro K _ hc hu
    obtain ⟨h1,_,h3⟩ := hlocal K hc hu
    exact h3.value.mul h1
  · intro φ hφ
    have hx := hr _ hφ
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun z hz => by simp [hφ.out (fun h => hz (liquid_subset h))])] at hx
    simp_rw [← mul_assoc,mul_right_comm (φ _) (u _) (m _)]
    apply hx.congr'
    filter_upwards [(eventually_gt_atTop 0).filter_mono hl,hq] with n hn hq'
    exact (meshCov_eq hn hq' φ).symm
  · intro K hK hc hu
    have hK' := hu.trans (show punctured ⊆ liquid from sdiff_subset)
    obtain ⟨_,h2,h3⟩ := hlocal K hc hK'
    apply sob_congr h3
    filter_upwards [h2,ae_restrict_mem hK.measurableSet] with z hz hz'
    simp only [Pi.div_apply,← hm z (hK' (subset_closure hz')),mul_div_cancel_right₀ _ hz.ne']

end AlternatingHeight.Heat.UpperVariance

end

noncomputable section
/-! Identify the continuous score pairing by smooth approximation
with unchanged support. -/

open ASM.Paper.Surface Set Filter MeasureTheory
open scoped Topology ContDiff Classical

namespace AlternatingHeight.Heat.UpperVariance
open Edge Moves

variable {W : ∀ n, ASM n} {U : Ultrafilter ℕ} {f g F : Plane → ℝ}
    {E B ε : ℝ}

local notation "ℓ" => (U : Filter ℕ)

private theorem Response.compare (h : Response U W f F) (hl : ℓ ≤ atTop)
    (hE : Tendsto (fun n => meshCov (W n) f f) ℓ (𝓝 E)) (hg : Effective.Test liquid g)
    (he : ∀ x, |f x - g x| ≤ ε) : (E - ∫ z, g z * F z)^2 ≤ E * (36864 * (6 * ε^2)) := by
  apply le_of_tendsto_of_tendsto ((hE.sub (h.read _ hg)).pow 2) (hE.mul_const _)
  filter_upwards [(eventually_gt_atTop 0).filter_mono hl] with n hn
  let R := fun n => Board.rank (sites n) (W n)
  obtain ⟨q,hq,_,_⟩ := (bulk_four (W n)).solve one_pos hn f
  have hx : meshCov (W n) f f - meshCov (W n) f g = meshCov (W n) f (f-g) := by
    simp only [meshCov_eq hn hq]
    change pair _ q (labels R f n) - pair _ q (labels R g n) = pair _ q (labels R (f-g) n)
    rw [map_sub,Pi.sub_apply,pair_sub]
  rw [hx]
  exact (pair_sq_le (fun _ => (normalizer_pos _ _).le) _ _).trans
    (mul_le_mul_of_nonneg_left (meshCov_le _ hn he) (meshCov_nonneg _ _))

theorem Response.load (h : Response U W f F) (hl : ℓ ≤ atTop)
    (hE : Tendsto (fun n => meshCov (W n) f f) ℓ (𝓝 E))
    (hf : Continuous f) (hc : HasCompactSupport f) (hu : tsupport f ⊆ liquid)
    (hb : ∀ z, |f z| ≤ B) :
    Integrable (fun z => f z * F z) ∧ (∫ z, f z * F z) = E := by
  obtain ⟨K,ho,hK,hs,hk⟩ := exists_open_between_and_isCompact_closure hc open_liquid hu
  let : IsFiniteMeasure (volume.restrict K) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (measure_mono subset_closure).trans_lt hk.measure_lt_top⟩
  have hm := h.mem K ho hk hs
  have hi : MemLp f 2 (volume.restrict K) := MemLp.of_bound hf.aestronglyMeasurable B
    (.of_forall fun z => (Real.norm_eq_abs _).trans_le (hb z))
  constructor
  · apply (integrableOn_iff_integrable_of_support_subset (s := K) ?_).mp
    · exact hi.integrable_mul hm
    intro z hz
    exact hK (subset_tsupport f (left_ne_zero_of_mul hz))
  obtain ⟨r,_,hr,ht⟩ : ∃ r, StrictAnti r ∧ (∀ n : ℕ, r n ∈ Ioo 0 (1:ℝ)) ∧
      Tendsto r atTop (𝓝 0) := exists_seq_strictAnti_tendsto' zero_lt_one
  choose g hg hε hsub using fun n => hf.exists_contDiff_approx ⊤
    (ε := fun _ => r n) continuous_const (fun _ => (hr n).1)
  have hd (n z) : |f z - g n z| ≤ r n := by
    rw [← Real.dist_eq,dist_comm]
    exact (hε n z).le
  have htest (n) : Effective.Test K (g n) :=
    ⟨hg n,hc.of_isClosed_subset (isClosed_tsupport _) (closure_mono (hsub n)),
      (closure_mono (hsub n)).trans hK⟩
  have hg' : Tendsto (fun n => ∫ z, g n z * F z) atTop (𝓝 (∫ z, f z * F z)) := by
    have he (n) : (∫ z, g n z * F z) = ∫ z in K, g n z * F z :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun z hz => by simp [(htest n).out hz])).symm
    simp_rw [he]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
      (s := K) (f := fun z => f z * F z)
      (fun z hz => by simp [image_eq_zero_of_notMem_tsupport (fun h => hz (hK h))])]
    apply tendsto_integral_of_dominated_convergence (fun z => (B+1)*‖F z‖)
    · exact fun n => ((hg n).continuous.aestronglyMeasurable.mul hm.aestronglyMeasurable)
    · exact (hm.integrable (by norm_num)).norm.const_mul _
    · intro n
      filter_upwards with z
      rw [norm_mul]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      rw [Real.norm_eq_abs]
      have h₁ := abs_sub_abs_le_abs_sub (g n z) (f z)
      rw [abs_sub_comm] at h₁
      linarith only [h₁,hb z,hd n z,(hr n).2]
    filter_upwards with z
    have hx : Tendsto (fun n => g n z) atTop (𝓝 (f z)) := by
      apply Metric.tendsto_nhds.mpr
      intro ε hε'
      exact (ht.eventually_lt_const hε').mono fun n hn => (hε n z).trans hn
    exact hx.mul_const (F z)
  have ht' := (((ht.pow 2).const_mul 6).const_mul 36864).const_mul E
  have hx := le_of_tendsto_of_tendsto ((tendsto_const_nhds.sub hg').pow 2) ht'
    (Eventually.of_forall fun n => h.compare hl hE
      ((htest n).mono (subset_closure.trans hs)) (hd n))
  norm_num at hx
  nlinarith only [hx]

end AlternatingHeight.Heat.UpperVariance

end

noncomputable section
/-! All physical graphs read the same field. Changes of activity
are accounted for in the Sobolev quotient. -/

open ASM.Paper.Surface Set Filter MeasureTheory
open scoped Topology Classical

namespace AlternatingHeight.Heat.UpperVariance
open Edge Moves Radial

variable {W : ∀ n, ASM n} {U : Ultrafilter ℕ} {f F G m : Plane → ℝ}
    {E B δ : ℝ} {V : Plane → Fin 2 → ℝ}

local notation "ℓ" => (U : Filter ℕ)

theorem Response.transfer (hF : Response U W f F) (hG : Response U W f G)
    (h : Reading punctured m G V E) : Reading punctured m F V E := by
  refine ⟨?_,h.finite,h.bound⟩
  intro K ho hk hu
  have hL : closure K ⊆ liquid := hu.trans sdiff_subset
  let : IsFiniteMeasure (volume.restrict K) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (measure_mono subset_closure).trans_lt hk.measure_lt_top⟩
  have he : ∀ᵐ z ∂volume.restrict K, z ∈ K → G z - F z = 0 := by
    have hm := hG.mem K ho hk hL
    have hn := hF.mem K ho hk hL
    apply Effective.ae_zero_of_tests (f := fun z => G z - F z) ho
      ((hm.sub hn).integrable (by norm_num))
    intro φ hφ
    have h1 : Integrable (fun z => φ z * G z) (volume.restrict K) := hφ.mem.integrable_mul hm
    have h2 : Integrable (fun z => φ z * F z) (volume.restrict K) := hφ.mem.integrable_mul hn
    simp only [mul_sub,integral_sub h1 h2]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => by simp [hφ.out hz]),
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => by simp [hφ.out hz])]
    have hφ' := hφ.mono (subset_closure.trans hL)
    exact sub_eq_zero.mpr (tendsto_nhds_unique (hG.read _ hφ') (hF.read _ hφ'))
  apply sob_congr (h.localSob K ho hk hu)
  filter_upwards [he,ae_restrict_mem ho.measurableSet] with z hz hz'
  simp only [Pi.div_apply,sub_eq_zero.mp (hz hz')]

private theorem ae_punctured {P : Plane → Prop}
    (h : ∀ K : Set Plane, IsOpen K → IsCompact (closure K) → closure K ⊆ liquid →
      ∀ᵐ z ∂volume.restrict K, P z) : ∀ᵐ z ∂volume.restrict punctured, P z := by
  obtain ⟨s,ho,_,hΩ,hk⟩ := liquid_exhaustion
  have he : ∀ᵐ z : Plane, ∀ i, z ∈ s i → P z :=
    ae_all_iff.mpr fun i => (ae_restrict_iff' (ho i).measurableSet).mp
      (h _ (ho i) (hk i).1 (hk i).2)
  apply (ae_restrict_iff' open_punctured.measurableSet).mpr
  filter_upwards [he] with z hz hz'
  obtain ⟨i,hi⟩ := mem_iUnion.mp (show z ∈ ⋃ i, s i from hΩ ▸ hz'.1)
  exact hz i hi

theorem four (hl : ℓ ≤ atTop) (h : Sparse.Prediction U W 1)
    (hb : ∀ x, |f x| ≤ B) (hE : Tendsto (fun n => meshCov (W n) f f) ℓ (𝓝 E)) :
    ∃ F V, Response U W f F ∧ Reading punctured MassLaw.four.activity F V E := by
  obtain ⟨M,hM,hA⟩ := h
  refine response hl one_pos (Eventually.of_forall fun n => bulk_four (W n)) hb hE hM
    (m := MassLaw.four.activity) ?_ (fun _ _ => rfl) ?_
  · exact fun _ ho hk hu => patch_four W hl ho hk hu
      (approx_four (W := W) hl (subset_closure.trans hu)) hM
  · simpa only [one_mul,punctured] using hA

theorem mix (hl : ℓ ≤ atTop) (h : Sparse.Prediction U W 1)
    (hb : ∀ x, |f x| ≤ B) (hE : Tendsto (fun n => meshCov (W n) f f) ℓ (𝓝 E))
    (hF : Response U W f F) (T : Reflection) (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    ∃ V, Reading punctured (fun z => δ * MassLaw.four.activity z + (Side.rule T).activity z)
      F V E := by
  obtain ⟨M,hM,hA⟩ := h
  have hR := Eventually.of_forall (f := ℓ) fun n => bulk_mix (W n) T hδ hδ'
  obtain ⟨N,hN⟩ := represents hl hδ hR
  let m := fun z => δ * MassLaw.four.activity z + (Side.rule T).activity z
  have hB : ∀ᵐ z ∂volume.restrict punctured, ∀ i j, N z i j =
      m z ^ 2 * Radial.matrix Radial.stiffness z i j := by
    have he := ae_punctured fun K ho hk hu =>
      (calibration W T hδ hδ' hl hM hN ho hk hu).2.2
    filter_upwards [he,hA,ae_restrict_mem open_punctured.measurableSet] with z hz hm hu i j
    obtain ⟨b,_,hb',hfour⟩ := MassLaw.four.bounds (isCompact_singleton (x := z))
      (singleton_subset_iff.mpr hu.1)
    have hp := hb'.trans_le (hfour z rfl).1
    rw [hz i j,hm i j,MassLaw.mix_activity T hδ.le hu.1]
    dsimp [m]
    field_simp
  obtain ⟨G,V,hG,hV⟩ := response hl hδ hR hb hE hN (m := (MassLaw.mix T.allowed δ hδ.le).activity)
    (fun _ ho hk hu => patch_mix W T hδ hδ' hl ho hk hu
      (approx_mix W T hδ hδ' hl (subset_closure.trans hu)) hN)
    (fun _ hz => MassLaw.mix_activity T hδ.le hz) hB
  exact ⟨V,hF.transfer hG hV⟩

end AlternatingHeight.Heat.UpperVariance

end

noncomputable section
/-! A smooth change of the reference activity gives the same
unnormalized reading. The resulting local gradient is unique. -/

open ASM.Paper ASM.Paper.Surface Filter Set MeasureTheory
open scoped Topology ContDiff

namespace AlternatingHeight.Heat.UpperVariance
open Radial

variable {U a b : Plane → ℝ} {V W : Plane → Fin 2 → ℝ} {E : ℝ} {K : Set Plane}

def Local (u : Plane → ℝ) (V : Plane → Fin 2 → ℝ) : Prop :=
  ∀ K : Set Plane, IsOpen K → IsCompact (closure K) → closure K ⊆ punctured →
    Effective.Sobolev axes (volume.restrict K) K u V

private theorem congr_sob (ho : IsOpen K)
    (ha : Effective.Sobolev axes (volume.restrict K) K a V)
    (hu : EqOn a b K) (hv : EqOn V W K) :
    Effective.Sobolev axes (volume.restrict K) K b W := by
  have he : ∀ᵐ z ∂volume.restrict K, z ∈ K := ae_restrict_mem ho.measurableSet
  have h₁ : a =ᵐ[volume.restrict K] b := he.mono fun _ hz => hu hz
  have h₂ : V =ᵐ[volume.restrict K] W := he.mono fun _ hz => hv hz
  refine ⟨ha.value.ae_eq h₁,fun i => (ha.field i).ae_eq (h₂.mono fun z h => congrFun h i),?_⟩
  intro φ hφ i
  refine (integral_congr_ae ?_).trans ((ha.parts φ hφ i).trans (congrArg Neg.neg
    (integral_congr_ae ?_)))
  · filter_upwards [h₂] with z hz
    rw [hz]
  filter_upwards [h₁] with z hz
  rw [hz]

private theorem smooth_multiplier (hk : IsCompact (closure K))
    (hK : closure K ⊆ punctured) (hb : AnalyticOnNhd ℝ b punctured) :
    ∃ Λ g, IsOpen Λ ∧ IsCompact (closure Λ) ∧ closure Λ ⊆ punctured ∧ K ⊆ Λ ∧
      Effective.Test Λ g ∧ EqOn g b K := by
  obtain ⟨Λ,hΛ,h₁,h₂,h₃⟩ := exists_open_between_and_isCompact_closure hk open_punctured hK
  obtain ⟨χ,hχ,hχ₁,-⟩ := Effective.cutoff hΛ hk h₁
  have hs : tsupport (χ*b) ⊆ tsupport χ := closure_mono fun z hz h => hz (by simp [h])
  refine ⟨Λ,χ*b,hΛ,h₃,h₂,subset_closure.trans h₁,
    ⟨contDiff_iff_contDiffAt.mpr ?_,hχ.2.1.of_isClosed_subset (isClosed_tsupport _) hs,
    hs.trans hχ.2.2⟩,fun z hz => ?_⟩
  · intro z
    by_cases hz : z ∈ punctured
    · exact hχ.1.contDiffAt.mul (hb z hz).contDiffAt
    have h : z ∉ tsupport (χ*b) := fun ht => hz (h₂ (subset_closure (hχ.2.2 (hs ht))))
    exact (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
      (notMem_tsupport_iff_eventuallyEq.mp h)
  simp [hχ₁ z (subset_closure hz)]

theorem Reading.change (h : Reading punctured a U V E) (ha : ∀ z ∈ punctured, 0 < a z)
    (hb : AnalyticOnNhd ℝ (a/b) punctured) :
    Local (U/b) (Effective.prodField axes (U/a) V (a/b)) := by
  intro K ho hk hK
  obtain ⟨Λ,g,hΛ,hc,hi,hs,hg,he⟩ := smooth_multiplier hk hK hb
  have : IsFiniteMeasure (volume.restrict Λ) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (measure_mono subset_closure).trans_lt hc.measure_lt_top⟩
  apply congr_sob ho (((h.localSob Λ hΛ hc hi).mul hg).restrict hs)
  · intro z hz
    rw [Pi.mul_apply,he hz,Pi.div_apply,Pi.div_apply,Pi.div_apply]
    field_simp [(ha z (hK (subset_closure hz))).ne']
  intro z hz
  have hd : g =ᶠ[𝓝 z] a / b := Eventually.mono (ho.mem_nhds hz) fun _ hy => he hy
  have hgrad : Effective.grad axes g z = Effective.grad axes (a / b) z := by
    ext i; exact congrArg (fun F : Plane →L[ℝ] ℝ => F (axes i)) hd.fderiv_eq
  simp only [Effective.prodField,hgrad,he hz]

theorem Local.unique (h : Local U V) (h' : Local U W) :
    V =ᵐ[volume.restrict punctured] W := by
  obtain ⟨F,hc,hf,he,_⟩ := open_punctured.exists_iUnion_isClosed
  rw [← he]
  apply (ae_restrict_iUnion_iff _ _).mpr
  intro i
  have hk := compact_square.of_isClosed_subset (hc i)
    ((hf i).trans (fun _ hz => liquid_subset hz.1))
  obtain ⟨Λ,hΛ,hi,hu,hk'⟩ := exists_open_between_and_isCompact_closure hk open_punctured (hf i)
  have : IsFiniteMeasure (volume.restrict Λ) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (measure_mono subset_closure).trans_lt hk'.measure_lt_top⟩
  apply ae_restrict_of_ae_restrict_of_subset hi
  have ht (j) := (h Λ hΛ hk' hu).unique (h' Λ hΛ hk' hu) hΛ
    (Filter.EventuallyEq.rfl) j
  filter_upwards [ae_all_iff.mpr ht,ae_restrict_mem hΛ.measurableSet] with z hz hz'
  exact funext fun j => hz j hz'

theorem Reading.replace (h : Reading punctured a U V E) (h' : Local (U/a) W) :
    Reading punctured a U W E := by
  have hv := Local.unique (show Local (U/a) V from h.localSob) h'
  have he : (fun z => a z ^ 2 * Effective.quad (Radial.matrix Radial.stiffness z) (V z))
      =ᵐ[volume.restrict punctured]
        fun z => a z ^ 2 * Effective.quad (Radial.matrix Radial.stiffness z) (W z) := by
    filter_upwards [hv] with z hz
    rw [hz]
  exact ⟨h',h.finite.congr he,(integral_congr_ae he).ge.trans h.bound⟩

end AlternatingHeight.Heat.UpperVariance

end

noncomputable section
/-! Stability of the integral energy bound under pointwise limits of
the local gradients on the punctured domain. -/

open Filter Set MeasureTheory
open scoped Topology ENNReal

namespace AlternatingHeight.Heat.UpperVariance
open Radial

variable {U a : Plane → ℝ} {V : Plane → Fin 2 → ℝ} {E : ℝ}

private theorem quad_pos {M : Effective.Rigid.Mat} (h : Effective.Rigid.Pos M) (v : Fin 2 → ℝ) :
    0 ≤ Effective.quad M v := by
  apply nonneg_of_mul_nonneg_right _ h.fst
  have hs : M 1 0 = M 0 1 := h.symm
  simp only [Effective.quad,Fin.sum_univ_two,hs]
  have ht := h.det_pos
  simp only [Effective.Rigid.basisMat,Effective.Rigid.det,hs] at ht
  nlinarith only [sq_nonneg (M 0 0*v 0 + M 0 1*v 1),mul_nonneg ht.le (sq_nonneg (v 1))]

theorem density_nonneg (a : Plane → ℝ) (V : Plane → Fin 2 → ℝ) :
    ∀ᵐ z ∂volume.restrict punctured, 0 ≤ a z ^ 2 *
      Effective.quad (Radial.matrix Radial.stiffness z) (V z) := by
  filter_upwards [ae_restrict_mem open_punctured.measurableSet] with z hz
  exact mul_nonneg (sq_nonneg _) (quad_pos (physical_model.pos z hz) _)

theorem fatou {ν : Measure Plane} {F : ℕ → Plane → ℝ} {f : Plane → ℝ}
    (hF : ∀ n, Integrable (F n) ν) (hp : ∀ n, ∀ᵐ z ∂ν, 0 ≤ F n z)
    (hb : ∀ n, (∫ z, F n z ∂ν) ≤ E)
    (hl : ∀ᵐ z ∂ν, Tendsto (fun n => F n z) atTop (𝓝 (f z))) :
    Integrable f ν ∧ (∫ z, f z ∂ν) ≤ E := by
  have he : 0 ≤ E := (integral_nonneg_of_ae (hp 0)).trans (hb 0)
  have hu (n : ℕ) : (∫⁻ z, ‖F n z‖ₑ ∂ν) ≤ ENNReal.ofReal E := by
    rw [← ofReal_integral_norm_eq_lintegral_enorm (hF n)]
    refine ENNReal.ofReal_le_ofReal ((integral_congr_ae ?_).le.trans (hb n))
    filter_upwards [hp n] with z hz
    exact Real.norm_of_nonneg hz
  have hm : (∫⁻ z, ‖f z‖ₑ ∂ν) ≤ ENNReal.ofReal E := by
    refine le_trans (le_of_eq ?_) ((lintegral_liminf_le' (u := atTop)
      (fun n => (hF n).aemeasurable.enorm)).trans
        (liminf_le_of_frequently_le' (Frequently.of_forall hu)))
    exact lintegral_congr_ae (hl.mono fun z hz => hz.enorm.liminf_eq.symm)
  have hi : Integrable f ν := ⟨aestronglyMeasurable_of_tendsto_ae _
    (fun n => (hF n).aestronglyMeasurable) hl, hm.trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨hi,(le_abs_self _).trans ?_⟩
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm f).trans ?_
  rw [← ENNReal.ofReal_le_ofReal_iff he,ofReal_integral_norm_eq_lintegral_enorm hi]
  exact hm

end AlternatingHeight.Heat.UpperVariance

end

noncomputable section
/-! Varying the scalar on a positive reference activity changes the
multiplier and its first spatial derivatives continuously. -/

open ASM.Paper Filter Set MeasureTheory
open scoped Topology

namespace AlternatingHeight.Heat.UpperVariance
open Radial

variable {U a b : Plane → ℝ} {V : Plane → Fin 2 → ℝ} {E : ℝ}

def blend (a b : Plane → ℝ) (t : ℝ) (z : Plane) := t * a z + b z

private def ratio (a b : Plane → ℝ) (p : ℝ × Plane) := a p.2 / blend a b p.1 p.2

private theorem slice_grad {F : ℝ × Plane → ℝ} {t : ℝ} {z : Plane}
    (h : AnalyticAt ℝ F (t,z)) (v : Plane) :
    fderiv ℝ (fun x => F (t,x)) z v = fderiv ℝ F (t,z) (0,v) := by
  have hd := differentiableAt_const (𝕜 := ℝ) (c := t) (x := z)
  have hi : DifferentiableAt ℝ id z := differentiableAt_id
  change fderiv ℝ (F ∘ fun x => (t,id x)) z v = _
  rw [fderiv_comp z (f := fun x : Plane => (t,id x)) h.differentiableAt (hd.prodMk hi),hd.fderiv_prodMk hi]
  simp

variable (ha : AnalyticOnNhd ℝ a punctured) (hb : AnalyticOnNhd ℝ b punctured)
    (h₁ : ∀ z ∈ punctured, 0 < a z) (h₂ : ∀ z ∈ punctured, 0 < b z)
include ha hb h₁ h₂

private theorem analytic_ratio {z : Plane} (hz : z ∈ punctured) {t : ℝ} (ht : 0 ≤ t) :
    AnalyticAt ℝ (ratio a b) (t,z) := by
  have ha' : AnalyticAt ℝ (fun p : ℝ × Plane => a p.2) (t,z) :=
    (ha z hz).comp analyticAt_snd
  have hb' : AnalyticAt ℝ (fun p : ℝ × Plane => b p.2) (t,z) :=
    (hb z hz).comp analyticAt_snd
  exact ha'.div ((analyticAt_fst.mul ha').add hb')
    (add_pos_of_nonneg_of_pos (mul_nonneg ht (h₁ _ hz).le) (h₂ _ hz)).ne'

def adj (a b U : Plane → ℝ) (V : Plane → Fin 2 → ℝ) (t : ℝ) :=
  Effective.prodField axes (U/a) V (a / blend a b t)

theorem Reading.adjust (h : Reading punctured a U V E) {t : ℝ} (ht : 0 ≤ t) :
    Local (U / blend a b t) (adj a b U V t) := by
  apply h.change h₁
  intro z hz
  exact (analytic_ratio ha hb h₁ h₂ hz ht).comp
    (analyticAt_const.prod analyticAt_id)

private theorem adj_limit {t : ℕ → ℝ} (ht : Tendsto t atTop (𝓝 0)) (hp : ∀ i, 0 ≤ t i)
    (U : Plane → ℝ) (V : Plane → Fin 2 → ℝ) {z : Plane} (hz : z ∈ punctured) (i : Fin 2) :
    Tendsto (fun j => adj a b U V (t j) z i) atTop (𝓝 (adj a b U V 0 z i)) := by
  have h := analytic_ratio ha hb h₁ h₂ hz le_rfl
  have ht' : Tendsto (fun j => (t j,z)) atTop (𝓝 (0,z)) := ht.prodMk_nhds tendsto_const_nhds
  have hg : Tendsto (fun j => Effective.grad axes (a / blend a b (t j)) z i) atTop
      (𝓝 (Effective.grad axes (a / blend a b 0) z i)) := by
    have hu (s) (hs : 0 ≤ s) : Effective.grad axes (a / blend a b s) z i =
        fderiv ℝ (ratio a b) (s,z) (0,axes i) :=
      slice_grad (analytic_ratio ha hb h₁ h₂ hz hs) _
    simp_rw [fun j => hu (t j) (hp j),hu 0 le_rfl]
    exact (h.fderiv.continuousAt.clm_apply (continuousAt_const (y := ((0:ℝ),axes i)))).tendsto.comp ht'
  simp only [adj,Effective.prodField,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  exact (hg.const_mul _).add ((h.continuousAt.tendsto.comp ht').mul_const _)

theorem remove_reference (h : ∀ t : ℝ, 0 < t → t ≤ 1 →
    ∃ W, Reading punctured (blend a b t) U W E)
    (hf : Reading punctured a U V E) :
    ∃ W, Reading punctured b U W E := by
  let t (i : ℕ) := 1 / ((i:ℝ)+1)
  have ht : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hp (i) : 0 < t i := by unfold t; positivity
  have hq (i) : t i ≤ 1 := one_div_le_one_div_of_le one_pos
    (le_add_of_nonneg_left (by positivity)) |>.trans (by norm_num)
  have hr (i) : Reading punctured (blend a b (t i)) U (adj a b U V (t i)) E :=
    (h _ (hp i) (hq i)).choose_spec.replace (hf.adjust ha hb h₁ h₂ (hp i).le)
  let F (s : ℝ) (z : Plane) := blend a b s z ^ 2 *
    Effective.quad (Radial.matrix Radial.stiffness z) (adj a b U V s z)
  have hl : ∀ᵐ z ∂volume.restrict punctured,
      Tendsto (fun j => F (t j) z) atTop (𝓝 (F 0 z)) := by
    filter_upwards [ae_restrict_mem open_punctured.measurableSet] with z hz
    have hv := adj_limit ha hb h₁ h₂ ht (fun i => (hp i).le) U V hz
    refine (((ht.mul_const _).add_const _).pow 2).mul ?_
    exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
      ((hv i).mul (hv j)).const_mul _
  have hh : IntegrableOn (F 0) punctured ∧ (∫ z in punctured, F 0 z) ≤ E :=
    fatou (F := F ∘ t) (fun i => (hr i).finite) (fun _ => density_nonneg _ _)
      (fun i => (hr i).bound) hl
  have hz : blend a b 0 = b := by funext x; simp [blend]
  refine ⟨adj a b U V 0,?_⟩
  have h0 : Reading punctured (blend a b 0) U (adj a b U V 0) E :=
    ⟨hf.adjust ha hb h₁ h₂ le_rfl,hh.1,hh.2⟩
  rw [hz] at h0
  exact h0

end AlternatingHeight.Heat.UpperVariance

end

noncomputable section
/-! Recover the four individual activity bounds from positive mixtures
using a common unnormalized reading. -/

open ASM.Paper Filter
open scoped Topology

namespace AlternatingHeight.Heat.UpperVariance
open Radial

theorem side_analytic (R : Reflection) (hR : R ∈ Reflection.rules) :
    AnalyticOnNhd ℝ (Side.rule R).activity punctured := by
  simp only [Reflection.rules,Finset.mem_insert,Finset.mem_singleton] at hR
  rcases hR with rfl|rfl|rfl|rfl
  · exact flat_field.analytic
  · intro z hz
    apply ((full_field.analytic z hz).sub (first_field.analytic z hz)).congr
    filter_upwards [open_punctured.mem_nhds hz] with y hy
    rw [Pi.sub_apply,full_eq hy.1,add_sub_cancel_left]
  · exact first_field.analytic
  exact second_field.analytic

theorem side_limit {U : Plane → ℝ} {E : ℝ} (R : Reflection) (hR : R ∈ Reflection.rules)
    (h : ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∃ V, Reading Radial.punctured
      (fun z => δ * MassLaw.four.activity z + (Side.rule R).activity z) U V E)
    (hf : ∃ V, Reading Radial.punctured MassLaw.four.activity U V E) :
    ∃ V, Reading Radial.punctured (Side.rule R).activity U V E := by
  obtain ⟨V,hV⟩ := hf
  exact remove_reference full_field.analytic (side_analytic R hR)
    (fun _ hz => full_pos hz.1) (fun _ hz => Side.activity_pos R hz.1) h hV

end AlternatingHeight.Heat.UpperVariance

end

noncomputable section
/-! The classical gradient of a mollification on an interior compact
set is the mollification of the weak gradient there. -/

open MeasureTheory Set Filter Metric ContinuousLinearMap
open scoped Topology ContDiff Convolution ENNReal

namespace AlternatingHeight.Heat.UpperVariance

open Radial

variable {Ω : Set Plane} {u : Plane → ℝ} {V : Plane → Fin 2 → ℝ}
  (φ : ContDiffBump (0 : Plane))

def reflected (x : Plane) (y : Plane) := φ.normed volume (x-y)

theorem reflected_test (x : Plane) (h : closedBall x φ.rOut ⊆ Ω) :
    Effective.Test Ω (reflected φ x) := by
  have hs : tsupport (reflected φ x) ⊆ closedBall x φ.rOut := by
    apply closure_minimal _ isClosed_closedBall
    intro y hy
    have hy' : x-y ∈ Function.support (φ.normed volume) := hy
    rw [φ.support_normed_eq,mem_ball,dist_zero_right] at hy'
    simpa only [mem_closedBall,dist_eq_norm_sub'] using hy'.le
  exact ⟨φ.contDiff_normed.comp (contDiff_const.sub contDiff_id),
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) hs,hs.trans h⟩

theorem reflected_grad (x y : Plane) (i : Fin 2) :
    Effective.grad axes (reflected φ x) y i =
      -fderiv ℝ (φ.normed volume) (x-y) (axes i) := by
  have hd : ContDiff ℝ 1 (φ.normed volume) := φ.contDiff_normed
  have ht := ((hd.differentiable one_ne_zero (x-y)).hasFDerivAt.comp y
    ((hasFDerivAt_id (𝕜 := ℝ) y).const_sub x))
  unfold Effective.grad
  rw [show reflected φ x = φ.normed volume ∘ (fun t => x-t) by rfl,ht.fderiv]
  simp

private theorem reflect_integral (ho : IsOpen Ω) (u g : Plane → ℝ) :
    (∫ z, g z * Ω.indicator u z) = ∫ z in Ω, g z * u z := by
  rw [← integral_indicator ho.measurableSet]
  apply integral_congr_ae
  filter_upwards with z
  by_cases hz : z ∈ Ω <;> simp [hz]

theorem smooth_weak (ho : IsOpen Ω) (hs : Effective.Sobolev axes (volume.restrict Ω) Ω u V)
    (hu : Integrable (Ω.indicator u)) (x : Plane) (hx : closedBall x φ.rOut ⊆ Ω)
    (i : Fin 2) :
    Effective.grad axes (smooth φ (Ω.indicator u)) x i =
      smooth φ (Ω.indicator fun z => V z i) x := by
  have hd : ContDiff ℝ 1 (φ.normed volume) := φ.contDiff_normed
  have hc := φ.hasCompactSupport_normed (μ := volume)
  have h := hs.parts _ (reflected_test φ x hx) i
  simp only [reflected_grad,neg_mul,integral_neg,neg_neg] at h
  unfold Effective.grad smooth
  rw [← convolution_flip,
    (hc.hasFDerivAt_convolution_right (lsmul ℝ ℝ).flip hu.locallyIntegrable hd x).fderiv,
    convolution_precompR_apply _ hu.locallyIntegrable (hc.fderiv ℝ)
      (hd.continuous_fderiv one_ne_zero),convolution_flip,convolution_lsmul_swap,
    convolution_lsmul_swap]
  simp only [smul_eq_mul]
  rw [reflect_integral ho,reflect_integral ho]
  exact h.symm

end AlternatingHeight.Heat.UpperVariance

end

noncomputable section
/-! The common boundary weight for the four orientations. -/

namespace AlternatingHeight.Heat.UpperVariance

def ρ (R : Reflection) := (Side.rule R).activity
def μ (z : Plane) := min (min (ρ .id z) (ρ .row z)) (min (ρ .col z) (ρ .half z))

theorem μ_le {R : Reflection} (hR : R ∈ Reflection.rules) (z : Plane) : μ z ≤ ρ R z := by
  simp [Reflection.rules] at hR
  rcases hR with rfl|rfl|rfl|rfl <;> simp [μ]

theorem μ_pos {z : Plane} (hz : z ∈ Radial.punctured) : 0 < μ z := by
  simp only [μ,ρ,lt_min_iff]
  exact ⟨⟨Side.activity_pos _ hz.1,Side.activity_pos _ hz.1⟩,
    Side.activity_pos _ hz.1,Side.activity_pos _ hz.1⟩

end AlternatingHeight.Heat.UpperVariance

end

noncomputable section
/-! Joint rational truncation of the four readings. Its derivatives
are uniformly bounded, even at large values of the readings. -/

open ASM.Paper ASM.Paper.Surface Set MeasureTheory Filter
open scoped Topology Classical ContDiff

namespace AlternatingHeight.Heat.UpperVariance
open Radial Effective.Rigid

namespace Recovery

abbrev Dir := {R : Reflection // R ∈ Reflection.rules}

def ref : Dir := ⟨.id,by simp [Reflection.rules]⟩

abbrev Values := Dir → ℝ
abbrev Gradients := Dir → Vec

def denom (t : ℝ) (a : Values) := 1 + t^2 * ∑ i, (a i)^2
def theta (t : ℝ) (a : Values) := (denom t a)⁻¹
def cut (t : ℝ) (a : Values) := theta t a * a ref
def coeff (t : ℝ) (a : Values) (i j : Dir) := 2*(theta t a * (t * a i))*(theta t a * (t * a j))

def chain (t : ℝ) (a : Values) (b : Gradients) : Vec :=
  theta t a • b ref - ∑ j, coeff t a ref j • b j

def field (t : ℝ) (a : Values) (b : Gradients) (c : ℝ) (v : Vec) :=
  c • chain t a b + cut t a • v

theorem denom_ge (t : ℝ) (a : Values) : 1 ≤ denom t a :=
  le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _))

theorem denom_pos (t : ℝ) (a : Values) : 0 < denom t a := one_pos.trans_le (denom_ge ..)

theorem theta_mem (t : ℝ) (a : Values) : theta t a ∈ Icc 0 1 :=
  ⟨(inv_pos.mpr (denom_pos ..)).le,inv_le_one_of_one_le₀ (denom_ge ..)⟩

theorem coord (t : ℝ) (a : Values) (i : Dir) :
    |theta t a * (t * a i)| ≤ 1 := by
  have hk := Finset.single_le_sum (s := Finset.univ) (f := fun j => (a j)^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  have hv : (t * a i)^2 ≤ t^2 * ∑ j, (a j)^2 := by
    rw [mul_pow]; exact mul_le_mul_of_nonneg_left hk (sq_nonneg _)
  rw [theta,← div_eq_inv_mul,abs_div,abs_of_pos (denom_pos ..),
    div_le_iff₀ (denom_pos ..),one_mul,denom]
  nlinarith only [hv,sq_nonneg (|t*a i|-1),sq_abs (t*a i),sq_nonneg (t*a i)]

theorem coeff_le (t : ℝ) (a : Values) (i j : Dir) : |coeff t a i j| ≤ 2 := by
  rw [coeff,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  simpa using mul_le_mul
    (mul_le_mul_of_nonneg_left (coord t a i) (by norm_num : (0:ℝ) ≤ 2))
    (coord t a j) (abs_nonneg _) (by norm_num)

theorem cut_le {t : ℝ} (ht : 0 < t) (a : Values) : |cut t a| ≤ 1/t := by
  have hu := coord t a ref
  rw [cut,le_div_iff₀ ht]
  conv_lhs => rhs; rw [← abs_of_pos ht]
  rwa [← abs_mul,mul_assoc,mul_comm (a ref)]

theorem theta_cont (t : ℝ) : Continuous (theta t) := by
  exact (show Continuous (denom t) by unfold denom; fun_prop).inv₀ fun a => (denom_pos t a).ne'

theorem cut_cont (t : ℝ) : Continuous (cut t) := (theta_cont t).mul (continuous_apply _)

theorem field_cont (t c : ℝ) (v : Vec) :
    Continuous (fun x : Values × Gradients => field t x.1 x.2 c v) := by
  have ht := theta_cont t
  have hu := cut_cont t
  unfold field chain coeff
  fun_prop

def trial (t : ℝ) (χ : Plane → ℝ) (u : Dir → Plane → ℝ) (z : Plane) :=
  χ z * cut t (fun i => u i z)

theorem trial_smooth {χ : Plane → ℝ} {u : Dir → Plane → ℝ}
    (t : ℝ) (hχ : Effective.Test punctured χ) (hu : ∀ i, ContDiff ℝ ∞ (u i)) :
    Effective.Test punctured (trial t χ u) := by
  have hd : ContDiff ℝ ∞ (fun z => denom t (fun i => u i z)) := by
    unfold denom
    fun_prop
  exact hχ.mul ((hd.inv fun _ => (denom_pos ..).ne').mul (hu ref))

end Recovery
end AlternatingHeight.Heat.UpperVariance

end

noncomputable section
/-! The weak gradient of a common reading is defined on every compact
subdomain and is measurable on the whole punctured domain. -/

open Set MeasureTheory

namespace AlternatingHeight.Heat.UpperVariance
open Radial

variable {a U : Plane → ℝ} {V : Plane → Fin 2 → ℝ} {E : ℝ}

theorem Reading.on_compact (h : Reading punctured a U V E)
    {K : Set Plane} (hk : IsCompact K) (hi : K ⊆ punctured) :
    Effective.Sobolev axes (volume.restrict K) K (U/a) V := by
  obtain ⟨Λ,ho,hs,hu,hc⟩ := exists_open_between_and_isCompact_closure hk open_punctured hi
  exact (h.localSob Λ ho hc hu).restrict hs

theorem Reading.meas (h : Reading punctured a U V E) :
    AEStronglyMeasurable (U/a) (volume.restrict punctured) ∧
      ∀ i, AEStronglyMeasurable (fun z => V z i) (volume.restrict punctured) := by
  obtain ⟨F,hc,hf,he,_⟩ := open_punctured.exists_iUnion_isClosed
  have hs (i) := h.on_compact (compact_square.of_isClosed_subset (hc i)
    ((hf i).trans (fun _ hz => liquid_subset hz.1))) (hf i)
  rw [← he]
  exact ⟨AEStronglyMeasurable.iUnion fun j => (hs j).value.aestronglyMeasurable,
    fun i => AEStronglyMeasurable.iUnion fun j => ((hs j).field i).aestronglyMeasurable⟩

end AlternatingHeight.Heat.UpperVariance
