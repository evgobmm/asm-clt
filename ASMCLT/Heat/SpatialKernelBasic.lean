module

public import ASMCLT.Heat.SpatialBudgetTile
public import ASMCLT.Heat.PhysicalEquationRestore
public import ASMCLT.Heat.PhysicalEquationData
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.BumpFunction.Normed

@[expose] public section

noncomputable section
/-! The mean of the descendant labels is the density seen by every
bounded-energy field in spatial pairings. -/

open ASM.Paper ASM.Paper.Surface Finset Filter MeasureTheory
open scoped Classical BigOperators Topology

namespace AlternatingHeight.Heat.Descend
open Moves Edge SmoothGrid SpatialBoard

variable {W : ∀ n, ASM n} {R : ∀ n, Rank (Board (sites n) (W n))}
    {l : Filter ℕ} {Ω : Set Plane} {J : ℝ}

theorem mean_law (L : MassLaw.Rule) (hR : ∀ n, L.Realizes (R n))
    (hu : Ω ⊆ liquid) (hJ : 0 ≤ J) (hC : ∀ᶠ n in l, Compares (R n) J)
    (hl : l ≤ atTop) : MeanLaw l R Ω L.activity := by
  intro B f hf ε he
  let A := max 0 (max B (J*B))
  have ha : 0 ≤ A := le_max_left ..
  have hd : tsupport f ⊆ liquid := hf.2.2.trans hu
  have hr := IsCompact_runs (U := tsupport f) hf.2.1 (fun z hz => liquid_regular (hd hz))
  obtain ⟨C,hc,hb⟩ := test_bound hf
  obtain ⟨D,hD,ht⟩ := SpatialBoard.pairing L hr ha hc hb (Set.Subset.refl _)
  have hp : 0 < ε / 4 := by positivity
  have hk : Tendsto (fun k : ℕ => D * (1/((k+1:ℕ):ℝ))) atTop (𝓝 0) := by
    simpa [Function.comp_def] using ((tendsto_const_div_atTop_nhds_zero_nat (1:ℝ)).const_mul D).comp
      (tendsto_add_atTop_nat 1)
  obtain ⟨k,hk',hi⟩ := ((hk.eventually_lt_const hp).and
    (read_integral L hf.1.continuous hf.2.1 hd W ha (half_pos he))).exists
  have hn : Tendsto (fun n : ℕ => D * (((k+1:ℕ):ℝ)^2/n)) atTop (𝓝 0) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat (((k+1:ℕ):ℝ)^2)).const_mul D
  filter_upwards [hC,ht.filter_mono hl,hi.filter_mono hl,
    (hn.eventually_lt_const hp).filter_mono hl,(eventually_gt_atTop 0).filter_mono hl]
    with n hj ht' hi' hn' hn₀
  intro q hq hm
  have hq' : ∀ e, |q e| ≤ A := fun e => (hq e).trans (le_max_of_le_right (le_max_left ..))
  have hm' := ((hj q).trans (mul_le_mul_of_nonneg_left hm hJ)).trans
    (show J*B ≤ A from le_max_of_le_right (le_max_right ..))
  have h₁ := ht' _ _ (hR n) (k+1) (Nat.succ_pos _) q hq' hm'
  rw [scaledMass,operator,Network.scaled_form _ _ _ (by positivity)] at hm'
  have h₂ := hi' q hq' hm'
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => by simp [hf.out hz])]
  refine (abs_sub_le _ _ _).trans ((add_le_add h₁ h₂).trans ?_)
  rw [mul_add]
  linarith only [hk', hn']

end AlternatingHeight.Heat.Descend

end

noncomputable section
/-! Identification of the mixed short-time limit on every relatively
compact liquid patch admitting smooth approximations. -/

open ASM.Paper.Surface Finset Filter MeasureTheory Module
open scoped Classical Topology

namespace AlternatingHeight.Heat.Edge
open Moves Effective Descend

variable {W : ∀ n, ASM n} {R : ∀ n, Rank (Board (sites n) (W n))}
    {U : Ultrafilter ℕ} {δ J : ℝ} {Ω : Set Plane}
    {M : Plane → Fin 2 → Fin 2 → ℝ}

local notation "m₀" => fun n => scaledMass (R n)
local notation "A₀" => fun n => operator (R n)
local notation "ℓ" => (U : Filter ℕ)
local notation "μ" => volume.restrict Ω
local notation "ν" => volume.restrict AlternatingHeight.square
local notation "e₂" => Basis.finTwoProd ℝ

theorem ApproxLaw.equation (hp : ApproxLaw ℓ R Ω) (D : MassLaw.Rule) (hD : ∀ n, D.Realizes (R n))
    (hl : ℓ ≤ atTop) (hδ : 0 < δ) (h : ∀ᶠ n in ℓ, Bulk (R n) δ) (hs : Spreads ℓ R)
    (ho : IsOpen Ω) (hk : IsCompact (closure Ω)) (hu : closure Ω ⊆ liquid)
    (hJ : 0 ≤ J) (hR : ∀ᶠ n in ℓ, Compares (R n) J) (hm : MeanLaw ℓ R Ω D.activity)
    (hM : Represents e₂ ν liquid M (physicalForm U R)) :
    Equation e₂ μ Ω D.activity M ℓ m₀ A₀ (labels R) := by
  let : IsFiniteMeasure ν :=
    ⟨by rw [Measure.restrict_apply_univ]; exact compact_square.measure_lt_top⟩
  let : IsFiniteMeasure μ :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (measure_mono subset_closure).trans_lt hk.measure_lt_top⟩
  have hΩ : Ω ⊆ liquid := subset_closure.trans hu
  obtain ⟨L,ha⟩ := D.effective W hD ho hk hu hl
  obtain ⟨_,hc⟩ := hM.coeff ho hk hu
  have hμ : (ν).restrict Ω = μ := by
    rw [Measure.restrict_restrict ho.measurableSet,Set.inter_eq_self_of_subset_left (hΩ.trans liquid_subset)]
  rw [hμ] at hc
  have ht : ∀ᶠ n in ℓ, Links (m₀ n) (A₀ n) (scaledLink (R n)) (scaledKill (R n)) :=
    (h.and ((eventually_gt_atTop 0).filter_mono hl)).mono fun _ hn => hn.1.links hn.2
  have tr := physical_trials hl h ho hΩ ha hM
  intro q u V hb hq hr hv f hf
  obtain ⟨B,hB⟩ := hq
  obtain ⟨Λ,χ,hΛ,hfΛ,hχ,hcχ,hχ',hout⟩ := cutoff_label hl hδ h ho hΩ hf
  obtain ⟨C,C₀,C₁,hd⟩ := hp.data D hD hl hδ h hs ho hk hu hJ hR hm ha hχ hχ' hb
  choose w Y hw hRead hres h₀ h₁ hY hError using hd
  obtain ⟨H,hH⟩ := ((tr.bound _ hχ).mul ht hb).energy
  have hrχ := hr.mul tr ht hB hχ
  rw [mul_comm q] at hrχ
  have hsχ := Effective.reads_of_error ha
    (ht.mono fun _ hn x => (hn.mass_pos x).le)
    (fun _ hg => (tr.bound _ hg).sup) hrχ hRead hError
  obtain ⟨F,hF,hf'⟩ := test_bound hf
  obtain ⟨_,hb'⟩ := score_bound hl h (fun _ hx => SmoothGrid.liquid_regular (hΩ hx)) hf
  rw [← Effective.remove_cutoff hf hΛ hfΛ hcχ]
  refine (label_evolves hl h f).reading (R := fun i => Effective.grad e₂ (w i))
    (v := w) (Y := Y) (χ := labels R χ) (U := U) (l := Effective.along) (q := q)
    (diffusion_pos hl) (scale_pos W) ht hb' hF
    (h.mono fun _ hn => hn.sample_abs hf') hout hB stepError_limit (Eventually.of_forall hError)
    hH (Eventually.of_forall hY) ho (ae_restrict_mem ho.measurableSet) hf hc (hv.mul hχ)
    (fun i => (hw i).sobolev e₂) (Eventually.of_forall h₀)
    (fun a => Eventually.of_forall fun j => h₁ j a) hsχ ?_
  intro i
  rw [← eval_on hM ho hΩ hf (hw i)]
  exact hres i f (hf.mono hΩ)

theorem ApproxLaw.patch (hp : ApproxLaw ℓ R Ω) (D : MassLaw.Rule) (hD : ∀ n, D.Realizes (R n))
    (hl : ℓ ≤ atTop) (hδ : 0 < δ) (h : ∀ᶠ n in ℓ, Bulk (R n) δ) (hs : Spreads ℓ R)
    (ho : IsOpen Ω) (hk : IsCompact (closure Ω)) (hu : closure Ω ⊆ liquid)
    (hJ : 0 ≤ J) (hR : ∀ᶠ n in ℓ, Compares (R n) J)
    (hM : Represents e₂ ν liquid M (physicalForm U R)) :
    Effective.Patch e₂ ν Ω D.activity M (physicalForm U R) ℓ m₀ A₀ (labels R) := by
  have hm := mean_law D hD (subset_closure.trans hu) hJ hR hl
  exact hm.rule_patch D hl ho hk hu hJ hR hD h hM
    (hp.equation D hD hl hδ h hs ho hk hu hJ hR hm hM)

variable (W : ∀ n, ASM n)
local notation "R₄" => fun n => Board.rank (sites n) (W n)

theorem patch_four (hl : ℓ ≤ atTop) (ho : IsOpen Ω) (hk : IsCompact (closure Ω))
    (hu : closure Ω ⊆ liquid) (hp : ApproxLaw ℓ R₄ Ω)
    (hM : Represents e₂ ν liquid M (physicalForm U R₄)) :
    Effective.Patch e₂ ν Ω MassLaw.four.activity M (physicalForm U R₄) ℓ
      (fun n => scaledMass (R₄ n)) (fun n => operator (R₄ n)) (labels R₄) := by
  refine hp.patch MassLaw.four (fun n => MassLaw.realizes_four _ _) hl one_pos
    (Eventually.of_forall fun n => bulk_four (W n)) ?_ ho hk hu zero_le_one
    (Eventually.of_forall fun n => compares_four (W n)) hM
  intro K hk hu q P F hp hq
  exact spread_bound (n := id) (W := W) (q := q) (tendsto_id.mono_left hl) hk hu hp hq

variable {ε : ℝ} (T : Reflection) (hε : 0 < ε)
local notation "Rₘ" => fun n => Board.mixRank (sites n) (W n) T.allowed hε

theorem patch_mix (h₁ : ε ≤ 1) (hl : ℓ ≤ atTop) (ho : IsOpen Ω) (hk : IsCompact (closure Ω))
    (hu : closure Ω ⊆ liquid) (hp : ApproxLaw ℓ Rₘ Ω)
    (hM : Represents e₂ ν liquid M (physicalForm U Rₘ)) :
    Effective.Patch e₂ ν Ω (MassLaw.mix T.allowed ε hε.le).activity M (physicalForm U Rₘ) ℓ
      (fun n => scaledMass (Rₘ n)) (fun n => operator (Rₘ n)) (labels Rₘ) := by
  refine hp.patch (MassLaw.mix T.allowed ε hε.le) (fun n => MassLaw.realizes_mix _ _ _ hε)
    hl hε (Eventually.of_forall fun n => bulk_mix (W n) T hε h₁) ?_ ho hk hu
    (inv_nonneg.mpr (sq_nonneg ε)) (((eventually_gt_atTop 0).filter_mono hl).mono
      fun n hn => compares_mix (W n) T hε hn) hM
  intro K hk hu q P F hp hq
  exact spread_bound_mix (n := id) (W := W) (q := q) T hε h₁
    (tendsto_id.mono_left hl) hk hu hp hq

end AlternatingHeight.Heat.Edge

end

noncomputable section
/-! Every physical rule with a patch equation gives a response for
the same limiting covariance on the smooth functions. -/

open ASM.Paper.Surface Finset Filter MeasureTheory Module
open scoped Classical Topology

namespace AlternatingHeight.Heat.Edge
open Moves Effective

variable {W : ∀ n, ASM n} {R : ∀ n, Rank (Board (sites n) (W n))}
    {U : Ultrafilter ℕ} {δ : ℝ} {Ω : Set Plane}
    {M : Plane → Fin 2 → Fin 2 → ℝ}

local notation "m₀" => fun n => scaledMass (R n)
local notation "A₀" => fun n => operator (R n)
local notation "ℓ" => (U : Filter ℕ)
local notation "μ" => volume.restrict Ω
local notation "ν" => volume.restrict AlternatingHeight.square
local notation "e₂" => Basis.finTwoProd ℝ

def smoothCov (U : Ultrafilter ℕ) (W : ∀ n, ASM n) (Ω : Set Plane)
    (f g : Activity.Smooth Ω) := covLimit U W f.val g.val

theorem forcing (Ω : Set Plane) (hl : ℓ ≤ atTop) (hδ : 0 < δ)
    (h : ∀ᶠ n in ℓ, Bulk (R n) δ) :
    ∃ Y : Activity.Smooth Ω → ∀ n, Edge (Board (sites n) (W n)) → ℝ,
      (∀ i, ∀ᶠ n in ℓ, A₀ n (Y i n) = labels R i.val n) ∧
      (∀ i, ∀ᶠ n in ℓ, pair (m₀ n) (Y i n) (Y i n) ≤
        36864/δ * pair (m₀ n) (Y i n) (A₀ n (Y i n))) ∧
      ∀ i j, Tendsto (fun n => pair (m₀ n) (Y i n) (labels R j.val n))
        ℓ (𝓝 (smoothCov U W Ω i j)) := by
  let ok (n : ℕ) := Bulk (R n) δ ∧ 0 < n
  have ho : ∀ᶠ n in ℓ, ok n := h.and ((eventually_gt_atTop 0).filter_mono hl)
  let Y (i : Activity.Smooth Ω) (n : ℕ) :=
    if hi : ok n then (hi.1.solve hδ hi.2 i.val).choose else 0
  have hy (i : Activity.Smooth Ω) : ∀ᶠ n in ℓ, (R n).graph.div (Y i n) = meshScore (W n) i.val ∧
      operator (R n) (Y i n) = labels R i.val n ∧ pair (m₀ n) (Y i n) (Y i n) ≤
        36864/δ * pair (m₀ n) (Y i n) (A₀ n (Y i n)) := by
    filter_upwards [ho] with n hn
    simp only [Y,dite_eq_left hn]
    exact (hn.1.solve hδ hn.2 i.val).choose_spec
  refine ⟨Y,fun i => (hy i).mono fun _ hi => hi.2.1,fun i => (hy i).mono fun _ hi => hi.2.2,?_⟩
  intro i j
  apply (meshCov_limit W hl i.property j.property).congr'
  filter_upwards [ho,hy i] with n hn hi
  exact meshCov_eq hn.2 hi.1 _

def Responds (U : Ultrafilter ℕ) (W : ∀ n, ASM n) (D : MassLaw.Rule)
    (M : Plane → Fin 2 → Fin 2 → ℝ) : Prop :=
  ∀ Ω : Set Plane, IsOpen Ω → IsCompact (closure Ω) → closure Ω ⊆ liquid →
    Covariance (volume.restrict Ω) Ω (smoothCov U W Ω) Subtype.val ∧
    Nonempty (Response e₂ (volume.restrict Ω) Ω (smoothCov U W Ω) Subtype.val D.activity M)

theorem responds (D : MassLaw.Rule) (hl : ℓ ≤ atTop) (hδ : 0 < δ)
    (h : ∀ᶠ n in ℓ, Bulk (R n) δ)
    (hM : Represents e₂ ν liquid M (physicalForm U R))
    (hp : ∀ Ω : Set Plane, IsOpen Ω → IsCompact (closure Ω) → closure Ω ⊆ liquid →
      Effective.Patch e₂ ν Ω D.activity M (physicalForm U R) ℓ m₀ A₀ (labels R)) :
    Responds U W D M := by
  intro Ω ho hk hu
  let : IsFiniteMeasure ν :=
    ⟨by rw [Measure.restrict_apply_univ]; exact compact_square.measure_lt_top⟩
  have ht : (ν).restrict Ω = volume.restrict Ω := by
    rw [Measure.restrict_restrict ho.measurableSet,Set.inter_eq_self_of_subset_left
      ((subset_closure.trans hu).trans liquid_subset)]
  have hn : ∀ᶠ n in ℓ, Links (m₀ n) (A₀ n) (scaledLink (R n)) (scaledKill (R n)) :=
    (h.and ((eventually_gt_atTop 0).filter_mono hl)).mono fun _ h' => h'.1.links h'.2
  obtain ⟨Y,he,hb,hq⟩ := forcing Ω hl hδ h
  rw [← ht]
  exact ⟨covariance_of_forcing _ hn Y he hq,
    (hp Ω ho hk hu).response hM ho hk hu hn (fun i => i.property) Y he hb hq⟩

end AlternatingHeight.Heat.Edge

end

noncomputable section
/-! Bounds on the finite spatial average and its fixed-radius limits. -/

open ASM.Paper.Surface Finset Filter MeasureTheory
open scoped Classical BigOperators Topology

namespace AlternatingHeight.Heat.Descend
open Moves Embed

variable {n r B : ℕ} {K : Set Plane} {d : Lattice} {C : ℝ} {g : Plane → ℝ}

def meshMass (g : Plane → ℝ) (n : ℕ) :=
  (∑ p ∈ sites n, g (meshPoint n p))/(n:ℝ)^2

theorem meshMass_limit (hg : Continuous g) (hc : HasCompactSupport g) (hd : tsupport g ⊆ liquid) :
    Tendsto (meshMass g) atTop (𝓝 (∫ z, g z)) := by
  rw [← tendsto_sub_nhds_zero_iff]
  simpa only [meshMass,mul_one] using quadrature hg hc (fun _ h => (hd h).1)
    (fun _ _ => 1) one_pos (by simp)

theorem weightAverage_mono (hg : ∀ z, 0 ≤ g z) (M : ASM n) (d : Lattice) :
    Monotone (fun k => weightAverage k d g M) := by
  intro i j hij
  exact div_le_div_of_nonneg_right (sum_le_sum fun p _ =>
    mul_le_mul_of_nonneg_left (weight_mono M (p+d) hij) (hg _)) (sq_nonneg _)

theorem weightAverage_nonneg (hg : ∀ z, 0 ≤ g z) (M : ASM n) (d : Lattice) (r : ℕ) :
    0 ≤ weightAverage r d g M :=
  div_nonneg (sum_nonneg fun p _ => mul_nonneg (hg _) (weight_nonneg M (p+d) r)) (sq_nonneg _)

theorem WeightEstimate.upper (he : WeightEstimate K B C n) (hg : ∀ z, 0 ≤ g z)
    (hs : tsupport g ⊆ K) (hd : d = 0 ∨ UnitDir d) (W : ASM n) (hr : r ≤ n/B) :
    (𝔼 x : Board (sites n) W, weightAverage r d g x.val) ≤ C * meshMass g n := by
  simp only [weightAverage,meshMass,← expect_div,expect_sum_comm,← mul_expect,
    ← mul_div_assoc,mul_sum]
  refine div_le_div_of_nonneg_right (sum_le_sum fun p _ => ?_) (sq_nonneg _)
  by_cases h : g (meshPoint n p) = 0
  · simp [h]
  rw [mul_comm C]
  exact mul_le_mul_of_nonneg_left ((expect_le_expect fun x _ =>
    weight_mono x.val (p+d) hr).trans (he p (hs (subset_tsupport _ h)) d hd W).1) (hg _)

theorem WeightEstimate.tail (he : WeightEstimate K B C n) (hg : ∀ z, 0 ≤ g z)
    (hs : tsupport g ⊆ K) (hd : d = 0 ∨ UnitDir d) (W : ASM n) (hr : r ≤ n/B) :
    (𝔼 x : Board (sites n) W,
      |weightAverage (n/B) d g x.val - weightAverage r d g x.val|) ≤
      C * (1/2:ℝ)^r * meshMass g n := by
  have hpos (x : Board (sites n) W) :
      0 ≤ weightAverage (n/B) d g x.val - weightAverage r d g x.val :=
    sub_nonneg.mpr (weightAverage_mono hg _ d hr)
  simp only [abs_of_nonneg (hpos _)]
  simp only [weightAverage,meshMass,← sub_div,← sum_sub_distrib,← mul_sub,
    ← expect_div,expect_sum_comm,← mul_expect,← mul_div_assoc,mul_sum]
  refine div_le_div_of_nonneg_right (sum_le_sum fun p _ => ?_) (sq_nonneg _)
  by_cases h : g (meshPoint n p) = 0
  · simp [h]
  rw [mul_comm (C * _)]
  exact mul_le_mul_of_nonneg_left ((expect_le_expect fun _ _ => le_abs_self _).trans
    ((he p (hs (subset_tsupport _ h)) d hd W).2 r hr)) (hg _)

private theorem fixed_mean (hg : Continuous g) (hc : HasCompactSupport g)
    (hu : tsupport g ⊆ liquid) (r : ℕ) (W : ∀ n, ASM n) :
    Tendsto (fun n => 𝔼 x : Board (sites n) (W n), weightAverage r 0 g x.val)
      atTop (𝓝 (weightLimit g r)) := by
  apply (weightedLocal_mean (weightTile r) (center r-0) hg hc hu).congr
  intro n
  apply (Fintype.expect_equiv (Board.full (W n)) _ _ ?_).symm
  intro x
  simp only [weightedLocal,weightAverage,weight_read]
  rfl

theorem weightLimit_bound (he : ∀ᶠ n in atTop, WeightEstimate K B C n) (hB : 0 < B)
    (hg : Continuous g) (hc : HasCompactSupport g) (hu : tsupport g ⊆ liquid)
    (hp : ∀ z, 0 ≤ g z) (hs : tsupport g ⊆ K) :
    ∃ m : ℝ, 0 ≤ m ∧ m ≤ C * (∫ z, g z) ∧ Tendsto (weightLimit g) atTop (𝓝 m) := by
  let W (n : ℕ) : ASM n := Classical.choice inferInstance
  have hf := fun r => fixed_mean hg hc hu r W
  have hm : Monotone (weightLimit g) := by
    intro r s hrs
    exact le_of_tendsto_of_tendsto (hf r) (hf s) (Eventually.of_forall fun n =>
      expect_le_expect fun x _ => weightAverage_mono hp x.val 0 hrs)
  have h₀ : 0 ≤ weightLimit g 0 := ge_of_tendsto (hf 0)
    (Eventually.of_forall fun n => expect_nonneg fun x _ => weightAverage_nonneg hp x.val _ _)
  have h (r : ℕ) : weightLimit g r ≤ C * (∫ z, g z) := by
    apply le_of_tendsto_of_tendsto (hf r) ((meshMass_limit hg hc hu).const_mul C)
    filter_upwards [he,eventually_ge_atTop (r*B)] with n hn hr
    exact hn.upper hp hs (.inl rfl) (W n) ((Nat.le_div_iff_mul_le hB).mpr hr)
  have hb : BddAbove (Set.range (weightLimit g)) := ⟨_,Set.forall_mem_range.mpr h⟩
  exact ⟨_,h₀.trans (le_ciSup hb 0),ciSup_le h,tendsto_atTop_ciSup hm hb⟩

end AlternatingHeight.Heat.Descend

end

noncomputable section
/-! Spatial averages of the exponential descent weight converge in mean.
Either endpoint of a lattice bond gives the same scalar limit. -/

open ASM.Paper.Surface Filter Finset MeasureTheory
open scoped Classical BigOperators Topology

namespace AlternatingHeight.Heat.Descend
open Moves

variable {K : Set Plane} {B n : ℕ} {C m : ℝ} {d : Lattice} {g : Plane → ℝ}

theorem weight_converges (he : ∀ᶠ n in atTop, WeightEstimate K B C n) (hB : 0 < B)
    (hg : Continuous g) (hc : HasCompactSupport g) (hu : tsupport g ⊆ liquid)
    (hp : ∀ z, 0 ≤ g z) (hs : tsupport g ⊆ K) (hm : Tendsto (weightLimit g) atTop (𝓝 m))
    (hd : d = 0 ∨ UnitDir d) (W : ∀ n, ASM n) :
    Tendsto (fun n => 𝔼 x : Board (sites n) (W n),
      |weightAverage (n/B) d g x.val - m|) atTop (𝓝 0) := by
  have ha : Tendsto (fun r : ℕ =>
      C * (1/2:ℝ)^r * (∫ z, g z) + |weightLimit g r-m|) atTop (𝓝 0) := by
    have ht := tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1:ℝ)/2 < 1)
    simpa using (((ht.const_mul C).mul_const (∫ z, g z)).add (hm.sub_const m).abs)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨r,hr⟩ := (ha.eventually_lt_const hε).exists
  have hi := (((meshMass_limit hg hc hu).const_mul (C * (1/2:ℝ)^r)).add
    (weight_fixed hg hc hu r d W)).add_const |weightLimit g r-m|
  rw [add_zero] at hi
  filter_upwards [he,eventually_ge_atTop (r*B),hi.eventually_lt_const hr] with n hn hN ht
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (expect_nonneg fun _ _ => abs_nonneg _)]
  have hx (x : Board (sites n) (W n)) : |weightAverage (n/B) d g x.val - m| ≤
      |weightAverage (n/B) d g x.val - weightAverage r d g x.val| +
        |weightAverage r d g x.val - weightLimit g r| + |weightLimit g r-m| := by
    exact (abs_sub_le _ (weightLimit g r) _).trans
      (add_le_add (abs_sub_le _ (weightAverage r d g x.val) _) le_rfl)
  refine (expect_le_expect fun x _ => hx x).trans_lt ?_
  rw [expect_add_distrib,expect_add_distrib,Fintype.expect_const]
  exact (add_le_add (add_le_add
    (hn.tail hp hs hd (W n) ((Nat.le_div_iff_mul_le hB).mpr hN)) le_rfl) le_rfl).trans_lt ht

theorem weight_law (hk : IsCompact K) (hu : K ⊆ liquid) :
    ∃ (A : ℕ) (C : ℝ), 0 < A ∧ 0 < C ∧ ∀ B ≥ A,
      (∀ᶠ n in atTop, WeightEstimate K B C n) ∧
      ∀ g : Plane → ℝ, Continuous g → (∀ z, 0 ≤ g z) → tsupport g ⊆ K →
      ∃ m : ℝ, 0 ≤ m ∧ m ≤ C * (∫ z, g z) ∧
        ∀ d, d = 0 ∨ UnitDir d → ∀ W : ∀ n, ASM n,
          Tendsto (fun n => 𝔼 x : Board (sites n) (W n),
            |weightAverage (n/B) d g x.val - m|) atTop (𝓝 0) := by
  obtain ⟨A,C,hA,hC,h⟩ := weight_bound hk hu
  refine ⟨A,C,hA,hC,fun B hB => ⟨h B hB,?_⟩⟩
  intro g hg hp hs
  have hc : HasCompactSupport g := hk.of_isClosed_subset (isClosed_tsupport _) hs
  have hb := hA.trans_le hB
  obtain ⟨m,hm,hm',ht⟩ := weightLimit_bound (h B hB) hb hg hc (hs.trans hu) hp hs
  exact ⟨m,hm,hm',fun _ hd => weight_converges (h B hB) hb hg hc (hs.trans hu) hp hs ht hd⟩

end AlternatingHeight.Heat.Descend

end

noncomputable section
open ASM.Paper ASM.Paper.Surface Finset Filter
open scoped Classical BigOperators Topology
namespace AlternatingHeight.Heat.Descend
open Moves Embed

section
/-! Discrete summation by parts on an interior compact, with uniform Taylor
error for bounded board labels. -/

variable {n : ℕ} {W : ASM n} {u : Edge (Board (sites n) W) → ℝ}
  {d : Lattice} {g : Plane → ℝ} {B L : ℝ}

def stepVector (d : Lattice) : Plane := (d.1, d.2)

def derivAverage (g : Plane → ℝ) (d : Lattice) (u : Edge (Board (sites n) W) → ℝ)
    (x : Board (sites n) W) : ℝ :=
  (∑ p ∈ sites n, fderiv ℝ g (meshPoint n p) (stepVector d) * label u x p) / (n:ℝ)^2

def stepAverage (g : Plane → ℝ) (d : Lattice) (u : Edge (Board (sites n) W) → ℝ)
    (x : Board (sites n) W) : ℝ :=
  n * (spatialSum n g (label u x) 0 - spatialSum n g (label u x) d)

theorem stepVector_norm (hd : UnitDir d) : ‖stepVector d‖ = 1 := by
  rcases hd with rfl|rfl|rfl|rfl <;> simp [stepVector,ex,ey,Prod.norm_def]

theorem abs_label (hB : 0 ≤ B) (hu : ∀ e, |u e| ≤ B) (x : Board (sites n) W) (p : Lattice) :
    |label u x p| ≤ B := by
  unfold label
  split
  · exact hu _
  · exact abs_zero.le.trans hB

private theorem bound_mesh (hn : 0 < n) (hL : 0 ≤ L)
    (Y : Lattice → ℝ) (hY : ∀ p, |Y p| ≤ L) :
    |(∑ p ∈ sites n, Y p) / (n:ℝ)^2| ≤ L := by
  rw [abs_div,abs_of_pos (by positivity : 0 < (n:ℝ)^2),div_le_iff₀ (by positivity)]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum fun p _ => hY p).trans ?_)
  rw [sum_const,nsmul_eq_mul,mul_comm L]
  exact mul_le_mul_of_nonneg_right (Outer.card_sites_le n) hL

theorem derivAverage_bound (hn : 0 < n) (hL : Effective.Regular g L) (hd : UnitDir d)
    (hB : 0 ≤ B) (hu : ∀ e, |u e| ≤ B) (x : Board (sites n) W) :
    |derivAverage g d u x| ≤ L * B := by
  unfold derivAverage
  apply bound_mesh hn (mul_nonneg hL.pos hB)
  intro p
  rw [abs_mul,← Real.norm_eq_abs]
  refine mul_le_mul ?_ (abs_label hB hu x p) (abs_nonneg _) hL.pos
  exact ((fderiv ℝ g _).le_opNorm _).trans (by rw [stepVector_norm hd,mul_one]; exact hL.bound _)

private theorem taylor (hn : 0 < n) (hL : Effective.Regular g L) (hd : UnitDir d) (p : Lattice) :
    |fderiv ℝ g (meshPoint n p) (stepVector d) -
      n * (g (meshPoint n p) - g (meshPoint n (p-d)))| ≤ L/n := by
  have hd' : meshPoint n p - meshPoint n (p-d) = (n:ℝ)⁻¹ • stepVector d := by
    ext <;> simp [meshPoint,stepVector] <;> field_simp <;> ring
  have h := hL.taylor (meshPoint n p) (meshPoint n (p-d))
  rw [hd',map_smul,smul_eq_mul,norm_smul,stepVector_norm hd,mul_one,Real.norm_eq_abs,
    abs_of_pos (by positivity : 0 < (n:ℝ)⁻¹)] at h
  have ha := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg n)
  have he (t : ℝ) : (n:ℝ) * |t| = |n*t| := by rw [abs_mul,Nat.abs_cast]
  rw [he,mul_sub,← mul_assoc,
    mul_inv_cancel₀ (by positivity),one_mul,abs_sub_comm] at ha
  exact ha.trans_eq (by field_simp)

theorem derivAverage_step (hn : 0 < n) (hL : Effective.Regular g L) (hd : UnitDir d)
    (hK : tsupport g ⊆ openSquare) (hs : ∀ p, g (meshPoint n p) ≠ 0 → p+d ∈ sites n)
    (hB : 0 ≤ B) (hu : ∀ e, |u e| ≤ B) (x : Board (sites n) W) :
    |derivAverage g d u x - stepAverage g d u x| ≤ L * B / n := by
  rw [derivAverage,stepAverage,spatialSum_shift hn hK hs,spatialSum,← sub_div,
    ← mul_div_assoc,← sub_div,← sum_sub_distrib,mul_sum,← sum_sub_distrib]
  apply bound_mesh hn (div_nonneg (mul_nonneg hL.pos hB) (Nat.cast_nonneg _))
  intro p
  rw [add_zero,← sub_mul,← mul_assoc,← sub_mul,abs_mul,mul_div_right_comm]
  exact mul_le_mul (taylor hn hL hd p) (abs_label hB hu x p) (abs_nonneg _)
    (div_nonneg hL.pos (Nat.cast_nonneg _))
end

section
/-! Weighted Cauchy at each board. The high-weight event costs only its
probability times a bound on the smooth test, fixed at this step. -/

variable {n D : ℕ} {W : ASM n} {u : Edge (Board (sites n) W) → ℝ}
  {d : Lattice} {g : Plane → ℝ} {B L m C : ℝ}

private theorem weighted_sq {α : Type*} (s : Finset α) (a b f : α → ℝ)
    (ha : ∀ p, 0 ≤ a p) (hb : ∀ p, 0 < b p) :
    (∑ p ∈ s, a p * f p)^2 ≤
      (∑ p ∈ s, a p * b p) * ∑ p ∈ s, a p * (f p ^ 2 / b p) := by
  let t p := Real.sqrt (a p) * Real.sqrt (b p)
  let v p := Real.sqrt (a p) * (f p / Real.sqrt (b p))
  have h₁ (p) : t p * v p = a p * f p := by
    have hp := Real.sqrt_pos.mpr (hb p)
    dsimp [t,v]
    rw [mul_mul_mul_comm,← sq,Real.sq_sqrt (ha p),
      mul_comm _ (_ / _),div_mul_cancel₀ _ hp.ne']
  have h₂ (p) : t p ^ 2 = a p * b p := by
    dsimp [t]
    rw [mul_pow,Real.sq_sqrt (ha p),Real.sq_sqrt (hb p).le]
  have h₃ (p) : v p ^ 2 = a p * (f p ^ 2 / b p) := by
    dsimp [v]
    rw [mul_pow,div_pow,Real.sq_sqrt (ha p),Real.sq_sqrt (hb p).le]
  simpa only [h₁,h₂,h₃] using sum_mul_sq_le_sq_mul_sq s t v

def localExpense (g : Plane → ℝ) (d : Lattice) (D : ℕ) (u : Edge (Board (sites n) W) → ℝ)
    (x : Board (sites n) W) : ℝ :=
  ∑ p ∈ sites n, g (meshPoint n p) * expense u p (p+d) D x

theorem localExpense_nonneg (hg : ∀ z, 0 ≤ g z) (x : Board (sites n) W) :
    0 ≤ localExpense g d D u x :=
  sum_nonneg fun _ _ => mul_nonneg (hg _) (expense_nonneg ..)

theorem stepAverage_sq (hn : 0 < n) (hg : ∀ z, 0 ≤ g z) (d : Lattice) (D : ℕ)
    (u : Edge (Board (sites n) W) → ℝ) (x : Board (sites n) W) :
    stepAverage g d u x ^ 2 ≤
      (weightAverage D 0 g x.val + weightAverage D d g x.val) * localExpense g d D u x := by
  have h := weighted_sq (sites n) (fun p => g (meshPoint n p))
    (fun p => costWeight D x.val p (p+d)) (fun p => label u x (p+d) - label u x p)
    (fun _ => hg _) (fun _ => weight_pos ..)
  rw [stepAverage,mul_pow,sub_sq_comm]
  simp only [spatialSum,add_zero,weightAverage,localExpense,expense,← sub_div,
    ← add_div,← sum_sub_distrib,← sum_add_distrib,← mul_sub,← mul_add]
  unfold costWeight at h ⊢
  rw [div_mul_eq_mul_div]
  convert div_le_div_of_nonneg_right h (sq_nonneg (n:ℝ)) using 1
  field_simp

private theorem control {v a b s t r y : ℝ} (ha : |v| ≤ a) (hb : |v-s| ≤ b)
    (hr : 0 ≤ r) (hs : s^2 ≤ (t+y)*r) (hm : m ≤ C) (hC : 0 ≤ C) :
    v^2 ≤ 2*(2*C+1)*r + (2*b^2 + a^2 * (|t-m| + |y-m|)) := by
  by_cases h : t+y ≤ 2*C+1
  · have ht := hs.trans (mul_le_mul_of_nonneg_right h hr)
    have hv := pow_le_pow_left₀ (abs_nonneg _) hb 2
    rw [sq_abs] at hv
    have hp : 0 ≤ a^2 * (|t-m| + |y-m|) := by positivity
    linarith only [sq_nonneg (v-2*s),ht,hv,hp]
  have ht : 1 ≤ |t-m| + |y-m| := by
    linarith only [h,hm,le_abs_self (t-m),le_abs_self (y-m)]
  have hv := pow_le_pow_left₀ (abs_nonneg _) ha 2
  rw [sq_abs] at hv
  have hq := mul_le_mul_of_nonneg_left ht (sq_nonneg a)
  rw [mul_one] at hq
  have hh : 0 ≤ 2*(2*C+1)*r := by positivity
  linarith only [hh,hv,hq,sq_nonneg b]

theorem derivAverage_sq (hn : 0 < n) (hL : Effective.Regular g L) (hd : UnitDir d)
    (hK : tsupport g ⊆ openSquare) (hs : ∀ p, g (meshPoint n p) ≠ 0 → p+d ∈ sites n)
    (hg : ∀ z, 0 ≤ g z) (hB : 0 ≤ B) (hu : ∀ e, |u e| ≤ B)
    (hm : m ≤ C) (hC : 0 ≤ C) (D : ℕ) :
    (𝔼 x, derivAverage g d u x ^ 2) ≤
      2*(2*C+1)*(𝔼 x, localExpense g d D u x) +
      (2*(L*B/n)^2 + (L*B)^2 * ((𝔼 x : Board (sites n) W, |weightAverage D 0 g x.val-m|) +
        (𝔼 x : Board (sites n) W, |weightAverage D d g x.val-m|))) := by
  have h (x : Board (sites n) W) := control (derivAverage_bound hn hL hd hB hu x)
    (derivAverage_step hn hL hd hK hs hB hu x) (localExpense_nonneg hg x)
    (stepAverage_sq hn hg d D u x) hm hC
  simpa only [expect_add_distrib,← mul_expect,Fintype.expect_const] using
    (expect_le_expect (s := univ) fun x _ => h x)
end

section
/-! For each fixed smooth kernel the error in the weighted gradient
estimate tends to zero uniformly in the bounded labels. -/

variable {K : Set Plane} {g : Plane → ℝ} {m B C L ε : ℝ} {D : ℕ}

private theorem uniforms {P : ∀ n, ASM n → Prop}
    (h : ∀ W : ∀ n, ASM n, ∀ᶠ n in atTop, P n (W n)) :
    ∀ᶠ n in atTop, ∀ W, P n W := by
  have hs (n : ℕ) : ∃ W, P n W → ∀ x, P n x := by
    by_cases hn : ∀ x, P n x
    · exact ⟨Classical.choice inferInstance,fun _ => hn⟩
    obtain ⟨W,hW⟩ := not_forall.mp hn
    exact ⟨W,fun hw => (hW hw).elim⟩
  choose W hw using hs
  exact (h W).mono fun n hn => hw n hn

private theorem unit_dirs {P : ℕ → Lattice → Prop}
    (h : ∀ d, UnitDir d → ∀ᶠ n in atTop, P n d) :
    ∀ᶠ n in atTop, ∀ d, UnitDir d → P n d := by
  filter_upwards [h ex (.inl rfl),h ey (.inr (.inl rfl)),h (-ex) (.inr (.inr (.inl rfl))),
    h (-ey) (.inr (.inr (.inr rfl)))] with n hx hy hx' hy'
  rintro _ (rfl|rfl|rfl|rfl) <;> assumption

theorem kernel_cost (hu : K ⊆ liquid) (hg : Effective.Test K g) (hp : ∀ z, 0 ≤ g z)
    (hm : m ≤ C) (hC : 0 ≤ C)
    (hl : ∀ d, d = 0 ∨ UnitDir d → ∀ W : ∀ n, ASM n,
      Tendsto (fun n => 𝔼 x : Board (sites n) (W n),
        |weightAverage (n/D) d g x.val - m|) atTop (𝓝 0))
    (hB : 0 ≤ B) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ (W : ASM n) (u : Edge (Board (sites n) W) → ℝ),
      (∀ e, |u e| ≤ B) → ∀ d, UnitDir d →
      (𝔼 x, derivAverage g d u x ^ 2) ≤
        2*(2*C+1)*(𝔼 x, localExpense g d (n/D) u x) + ε := by
  obtain ⟨L,hL⟩ := hg.regular
  have hk : tsupport g ⊆ openSquare := fun _ hz => (hu (hg.2.2 hz)).1
  apply uniforms
  intro W
  let error (n : ℕ) (d : Lattice) := 𝔼 x : Board (sites n) (W n),
    |weightAverage (n/D) d g x.val - m|
  have hb : ∀ᶠ n in atTop, ∀ d, UnitDir d →
      2 * (L*B/n)^2 + (L*B)^2 * (error n 0 + error n d) < ε := by
    apply unit_dirs
    intro d hd
    have he := (((tendsto_const_div_atTop_nhds_zero_nat (L*B)).pow 2).const_mul (2:ℝ)).add
      (((hl 0 (.inl rfl) W).add (hl d (.inr hd) W)).const_mul ((L*B)^2))
    simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,add_zero] at he
    exact he.eventually_lt_const hε
  filter_upwards [hb,supported_margin hg.2.1 hk,eventually_gt_atTop 0,
    blockSide_large.eventually (eventually_ge_atTop 1)] with n he hs hn hl'
  intro u hq d hd
  have hi (p) (h : g (meshPoint n p) ≠ 0) : p+d ∈ sites n := by
    apply hs p h
    rcases hd with rfl|rfl|rfl|rfl <;>
      simp [Sweep.mem_square,ex,ey] <;> omega
  exact (derivAverage_sq hn hL hd hk hi hp hB hq hm hC (n/D)).trans
    (add_le_add le_rfl (he d hd).le)
end

end AlternatingHeight.Heat.Descend

end

noncomputable section
/-! Even smooth probability kernels on the plane, of radius 1/M for positive M.
The zero index uses the same radius as index one. -/

open ASM.Paper.Surface Finset Filter MeasureTheory Metric
open scoped Classical BigOperators Topology ContDiff

namespace AlternatingHeight.Heat.SpatialKernel

variable {M : ℕ} {x z : Plane} {K : Set Plane} {δ : ℝ}

def radius (M : ℕ) : ℝ := 1 / (max M 1 : ℕ)

theorem radius_pos (M : ℕ) : 0 < radius M := by unfold radius; positivity

theorem radius_eq (hM : 0 < M) : radius M = 1/(M:ℝ) := by
  rw [radius,max_eq_left hM]

def bump (M : ℕ) : ContDiffBump (0 : Plane) :=
  ⟨radius M/2, radius M, half_pos (radius_pos M),half_lt_self (radius_pos M)⟩

def rho (M : ℕ) : Plane → ℝ := (bump M).normed volume

theorem rho_nonneg (M : ℕ) (x : Plane) : 0 ≤ rho M x :=
  (bump M).nonneg_normed _

theorem rho_smooth (M : ℕ) : ContDiff ℝ ∞ (rho M) := (bump M).contDiff_normed

theorem rho_compact (M : ℕ) : HasCompactSupport (rho M) := (bump M).hasCompactSupport_normed

theorem rho_mass (M : ℕ) : (∫ x, rho M x) = 1 := (bump M).integral_normed

theorem rho_even (M : ℕ) (x : Plane) : rho M (-x) = rho M x :=
  (bump M).normed_neg _

theorem rho_support (hM : 0 < M) :
    tsupport (rho M) = closedBall 0 (1 / (M:ℝ)) := by
  rw [← radius_eq hM]
  exact (bump M).tsupport_normed_eq

theorem rho_near (hM : 0 < M) (h : rho M (z-x) ≠ 0) : dist z x ≤ 1/(M:ℝ) := by
  have ht := subset_tsupport (rho M) h
  rwa [rho_support hM,mem_closedBall,dist_zero_right,← dist_eq_norm] at ht

theorem rho_regular (M : ℕ) : ∃ L, Effective.Regular (rho M) L :=
  Effective.Test.regular (Ω := Set.univ) ⟨rho_smooth M,rho_compact M,Set.subset_univ _⟩

def kernel (M : ℕ) (z x : Plane) : ℝ := rho M (z-x)

theorem kernel_symm (M : ℕ) (z x : Plane) : kernel M z x = kernel M x z := by
  rw [kernel,kernel,← neg_sub x z,rho_even]

theorem kernel_nonneg (M : ℕ) (z x : Plane) : 0 ≤ kernel M z x := rho_nonneg ..

theorem kernel_mass (M : ℕ) (z : Plane) : (∫ x, kernel M z x) = 1 :=
  (integral_sub_left_eq_self (rho M) volume z).trans (rho_mass M)

theorem kernel_smooth (M : ℕ) (z : Plane) : ContDiff ℝ ∞ (kernel M z) :=
  (rho_smooth M).comp (contDiff_const.sub contDiff_id)

theorem kernel_support (hM : 0 < M) (z : Plane) :
    tsupport (kernel M z) ⊆ closedBall z (1 / (M:ℝ)) := by
  apply closure_minimal _ isClosed_closedBall
  intro x hx
  exact mem_closedBall.mpr ((dist_comm _ _).trans_le (rho_near hM hx))

theorem kernel_compact (hM : 0 < M) (z : Plane) : HasCompactSupport (kernel M z) :=
  (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) (kernel_support hM z)

theorem kernel_test (hM : 0 < M) (hd : 1/(M:ℝ) ≤ δ) (hz : z ∈ K) :
    Effective.Test (cthickening δ K) (kernel M z) :=
  ⟨kernel_smooth M z,kernel_compact hM z, fun _ hx =>
    mem_cthickening_of_dist_le _ _ _ _ hz
      ((mem_closedBall.mp (kernel_support hM z hx)).trans hd)⟩

theorem kernel_deriv (M : ℕ) (z x v : Plane) :
    fderiv ℝ (kernel M z) x v = -fderiv ℝ (rho M) (z-x) v := by
  have h := ((rho_smooth M).differentiable (by simp) (z-x)).hasFDerivAt.comp x
    ((hasFDerivAt_const (𝕜 := ℝ) z x).sub (hasFDerivAt_id (𝕜 := ℝ) x))
  rw [show fderiv ℝ (kernel M z) x = _ from h.fderiv]
  simp

theorem kernel_regular {L : ℝ} (h : Effective.Regular (rho M) L) (z : Plane) :
    Effective.Regular (kernel M z) L := by
  have hd (x : Plane) : fderiv ℝ (kernel M z) x = -fderiv ℝ (rho M) (z-x) :=
    ContinuousLinearMap.ext (kernel_deriv M z x)
  have he (x y : Plane) : z-x-(z-y) = -(x-y) := by abel
  refine ⟨h.pos,fun x => ?_,fun x y => ?_,fun x y => ?_,fun x y => ?_⟩
  · rw [hd,norm_neg]
    exact h.bound _
  · simpa only [kernel,he,norm_neg] using h.lip (z-x) (z-y)
  · rw [hd,hd,neg_sub_neg, norm_sub_rev]
    simpa only [he,norm_neg] using h.diff (z-x) (z-y)
  · rw [kernel_deriv]
    simpa only [kernel,he,map_neg,norm_neg] using h.taylor (z-x) (z-y)

end AlternatingHeight.Heat.SpatialKernel
