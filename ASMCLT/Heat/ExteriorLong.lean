module

public import ASMCLT.Heat.Lift
public import ASMCLT.Heat.SpatialBoardApprox
public import ASMCLT.Heat.JetChart
public import ASMCLT.Heat.TiltSymGradient
public import ASMCLT.Heat.JetSectors
public import ASMCLT.Heat.SidePositive

@[expose] public section

noncomputable section
/-! Energy and amplitude of the lower-endpoint lift on arbitrary filters. -/

open ASM.Paper.Surface Finset Filter
open scoped Classical BigOperators Topology

namespace AlternatingHeight.Heat.Edge
open Moves

variable {K : Set Plane} {l : Filter ℕ}

theorem lowLift_bound {n : ℕ} {W : ∀ m, ASM m} {R : ∀ m, Rank (Board (sites m) (W m))}
    {ι : Type} [Fintype ι] {f : ι → Plane → ℝ} {H : ι → ∀ m, Board (sites m) (W m) → ℝ}
    {B : ℝ} {L : MassLaw.Rule} (hr : L.Realizes (R n))
    (hb : ∀ x z, |(∑ i, H i n x • f i) z| ≤ B)
    (e : Edge (Board (sites n) (W n))) : |lowLift R f H n e| ≤ B := by
  simpa only [lowLift,sub_zero] using hr.sample_near (∑ i, H i n e.lo • f i) e
    (a := 0) (b := B) (fun p _ => by simpa using hb e.lo (meshPoint n p))

theorem lift_law (hl : l ≤ atTop) (hk : IsCompact K) (hu : K ⊆ liquid) :
    ∃ D : ℝ, 0 < D ∧ ∀ {ι : Type} [Fintype ι] (f : ι → Plane → ℝ),
      (∀ i, Effective.Test K (f i)) → ∀ (W : ∀ n, ASM n)
      (R : ∀ n, Rank (Board (sites n) (W n))) {ε : ℝ}, (∀ᶠ n in l, Bulk (R n) ε) →
      ∀ (H : ι → ∀ n, Board (sites n) (W n) → ℝ) {L : ℝ},
      (∀ᶠ n in l, ∀ i x, |H i n x| ≤ L) →
      (∀ᶠ n in l, ∀ i x, |(Board.rank (sites n) (W n)).graph.A (diffusive n)
        (H i n) x| ≤ L) → ∀ {δ : ℝ}, 0 < δ →
      ∀ᶠ n in l, let J := fun x => ∑ i, H i n x • f i
        let Y := lowLift R f H n
        pair (scaledMass (R n)) Y (operator (R n) Y) ≤
        D * ((𝔼 x, ∑ p ∈ sites n, ‖fderiv ℝ (J x) (meshPoint n p)‖^2)/(n:ℝ)^2 +
          normalizer (sites n) (W n) * ∑ p ∈ sites n,
            (Board.rank (sites n) (W n)).graph.energy (fun x => J x (meshPoint n p))) + δ := by
  obtain ⟨D,hD,hd⟩ := lift_bound hk hu
  refine ⟨D,hD,?_⟩
  intro ι _ f hf W R ε h H L hH hAH δ hδ
  let ok (n : ℕ) := Bulk (R n) ε ∧ (∀ i x, |H i n x| ≤ L) ∧
    ∀ i x, |(Board.rank (sites n) (W n)).graph.A (diffusive n) (H i n) x| ≤ L
  let P (n : ℕ) := if ok n then R n else Board.rank (sites n) (W n)
  let G (i : ι) (n : ℕ) := if ok n then H i n else 0
  have hp : ∀ᶠ n in atTop, Bulk (P n) (min ε 1) := by
    refine Eventually.of_forall fun n => ?_
    unfold P
    split
    · next hn =>
      exact { hn.1 with lower := fun e => (min_le_left _ _).trans (hn.1.lower e) }
    exact { bulk_four (W n) with
      lower := fun e => (min_le_right _ _).trans ((bulk_four (W n)).lower e) }
  have hg : ∀ᶠ n in atTop, ∀ i x, |G i n x| ≤ max L 0 := by
    refine Eventually.of_forall fun n i x => ?_
    unfold G
    split
    · next hn => exact (hn.2.1 i x).trans (le_max_left _ _)
    simp
  have hag : ∀ᶠ n in atTop, ∀ i x, |(Board.rank (sites n) (W n)).graph.A (diffusive n)
      (G i n) x| ≤ max L 0 := by
    refine Eventually.of_forall fun n i x => ?_
    unfold G
    split
    · next hn => exact (hn.2.2 i x).trans (le_max_left _ _)
    simp
  have he : ∀ᶠ n in l, ok n := h.and (hH.and hAH)
  filter_upwards [(hd f hf W P hp G hg hag hδ).filter_mono hl,he,diffusion_pos hl]
    with n ht ho hn
  simp only [P,G,ite_eq_left ho] at ht
  dsimp only
  rw [scaledMass,operator,(R n).graph.scaled_form _ _ hn]
  exact ht

end AlternatingHeight.Heat.Edge

end

noncomputable section
/-! Approximation by low lifts, uniformly in bounded labels of bounded
energy, for both the four directions and the biased mixtures. -/

open ASM.Paper ASM.Paper.Surface Finset Filter Metric
open scoped Classical BigOperators Topology

namespace AlternatingHeight.Heat.Edge
open Moves Descend SpatialBoard

variable {W : ∀ n, ASM n} {R : ∀ n, Rank (Board (sites n) (W n))}
    {l : Filter ℕ} {K Ω : Set Plane} {J B η : ℝ}

local notation "V" => fun n => Board (sites n) (W n)
local notation "R₄" => fun n => Board.rank (sites n) (W n)

private theorem coeff_pair {n : ℕ} {L : ℝ} {u v : V n → ℝ}
    (hu : ∀ x, |u x| ≤ L) (hv : ∀ x, |v x| ≤ L) :
    pair (fun _ => scale W n) u v ≤ L^2 := by
  have hL : 0 ≤ L := (abs_nonneg _).trans (hu (Classical.arbitrary _))
  refine (sum_le_card_nsmul _ _ (scale W n * L^2) ?_).trans_eq ?_
  · intro x _
    apply mul_le_mul_of_nonneg_left _ (normalizer_pos ..).le
    rw [sq]
    exact (le_abs_self _).trans ((abs_mul ..).trans_le
      (mul_le_mul (hu _) (hv _) (abs_nonneg _) hL))
  rw [card_univ,nsmul_eq_mul,← mul_assoc,scale_one_mass,one_mul]

private theorem modify (hl : l ≤ atTop) (hJ : 0 ≤ J)
    (hC : ∀ᶠ n in l, Compares (R n) J) (hB : 0 ≤ B)
    (q : ∀ n, Edge (V n) → ℝ) (hq : ∀ᶠ n in l, ∀ e, |q n e| ≤ B)
    (he : ∀ᶠ n in l, pair (scaledMass (R n)) (q n) (operator (R n) (q n)) ≤ B) :
    ∃ Q : ∀ n, Edge (V n) → ℝ, (∀ᶠ n in l, q n = Q n) ∧
      (∀ n e, |Q n e| ≤ B+J*B) ∧ ∀ n, markedEnergy (Q n) ≤ B+J*B := by
  let P (n : ℕ) := (∀ e, |q n e| ≤ B) ∧ markedEnergy (q n) ≤ J*B
  have hp : ∀ᶠ n in l, P n := by
    filter_upwards [diffusion_pos hl,hC,hq,he] with n hn hc hb he
    have h := (hc (q n)).trans (mul_le_mul_of_nonneg_left he hJ)
    rw [scaledMass,operator,Network.scaled_form _ _ _ hn] at h
    exact ⟨hb,h⟩
  refine ⟨fun n => if P n then q n else 0,hp.mono (fun n hn => (ite_eq_left hn).symm),?_,?_⟩
  · intro n e
    dsimp only
    split
    · next hn => exact (hn.1 e).trans (le_add_of_nonneg_right (by positivity))
    simp only [Pi.zero_apply,abs_zero]; positivity
  intro n
  dsimp only
  split
  · next hn => exact hn.2.trans (le_add_of_nonneg_left hB)
  simp [markedEnergy,Network.form,Network.pairing]
  positivity

theorem approx_law (D : MassLaw.Rule) (hR : ∀ n, D.Realizes (R n)) (hl : l ≤ atTop)
    (h : ∀ᶠ n in l, Bulk (R n) η) (hu : Ω ⊆ liquid)
    (hJ : 0 ≤ J) (hC : ∀ᶠ n in l, Compares (R n) J) : ApproxLaw l R Ω := by
  intro χ hf hf' B hB q hq he
  have hχ : ∀ z, |χ z| ≤ 1 := fun z => (abs_of_nonneg (hf' z).1).trans_le (hf' z).2
  have hc : IsCompact (tsupport χ) := hf.2.1
  obtain ⟨r,hr,hd⟩ := hc.exists_cthickening_subset_open open_liquid (hf.2.2.trans hu)
  let K := cthickening r (tsupport χ)
  have hk : IsCompact K := hc.cthickening
  have hs : tsupport χ ⊆ _root_.interior K := (self_subset_thickening hr _).trans
    (interior_maximal (thickening_subset_cthickening _ _) isOpen_thickening)
  have hfK : Effective.Test (_root_.interior K) χ := ⟨hf.1,hf.2.1,hs⟩
  obtain ⟨Q,hQ,hb,hm⟩ := modify hl hJ hC hB q hq he
  let A := B+J*B
  have hA : 0 ≤ A := by unfold A; positivity
  obtain ⟨α,ha⟩ := threshold_exists hk hd
  obtain ⟨P,hP,hp⟩ := ha.approximate hk hd hfK hχ hf.2.2 hA W Q hb hm
  obtain ⟨C,hc',hc⟩ := lift_law hl hk hd
  refine ⟨max (2*A) (C*P+1),by positivity,?_⟩
  intro ε hε
  obtain ⟨δ,hδ,hclose⟩ := lift_close D hk hd (hs.trans interior_subset) hχ
    (by positivity : 0 ≤ 2*A) hε
  obtain ⟨I,hI,g,H,L,hg,hg',ht⟩ := hp δ hδ
  have ht' := ht.filter_mono hl
  refine ⟨I,hI,g,H,hg',?_,?_⟩
  · intro i
    refine ⟨max L (L^2),ht'.mono fun n hn => ⟨fun x => (hn.1 i x).trans
      (le_max_left ..),(coeff_pair (hn.1 i) (hn.2.1 i)).trans (le_max_right ..)⟩⟩
  have hv := hc g hg W R h H (ht'.mono fun _ hn => hn.1) (ht'.mono fun _ hn => hn.2.1)
    (show (0:ℝ) < 1 from one_pos)
  filter_upwards [hQ,hv,ht',hclose.filter_mono hl] with n hn hY ht hcl
  dsimp only at ht hY ⊢
  refine ⟨fun e => (lowLift_bound (hR n) ht.2.2.1 e).trans (le_max_left ..),
    hY.trans ((add_le_add (mul_le_mul_of_nonneg_left ht.2.2.2.1 hc'.le) le_rfl).trans
      (le_max_right ..)),?_⟩
  rw [hn]
  have hA' : A ≤ 2*A := by linarith
  refine hcl _ _ (hR n) (Q n) (fun e => (hb n e).trans hA') ((hm n).trans hA')
    (fun x => ∑ i, H i n x • g i) ht.2.2.1 ?_ ht.2.2.2.2
  intro x
  apply closure_minimal _ hk.isClosed
  intro z hz
  by_contra hz'
  apply hz
  rw [Finset.sum_apply]
  exact sum_eq_zero fun i _ => by simp [(hg i).out hz']

variable (W : ∀ n, ASM n)

theorem approx_four (hl : l ≤ atTop) (hu : Ω ⊆ liquid) : ApproxLaw l R₄ Ω :=
  approx_law MassLaw.four (fun _ => MassLaw.realizes_four _ _) hl
    (Eventually.of_forall fun n => bulk_four (W n)) hu zero_le_one
    (Eventually.of_forall fun n => compares_four (W n))

theorem approx_mix (T : Reflection) (hη : 0 < η) (h₁ : η ≤ 1)
    (hl : l ≤ atTop) (hu : Ω ⊆ liquid) :
    ApproxLaw l (fun n => Board.mixRank (sites n) (W n) T.allowed hη) Ω :=
  approx_law (MassLaw.mix T.allowed η hη.le) (fun _ => MassLaw.realizes_mix _ _ _ hη) hl
    (Eventually.of_forall fun n => bulk_mix (W n) T hη h₁) hu
    (inv_nonneg.mpr (sq_nonneg η)) (((eventually_gt_atTop 0).filter_mono hl).mono
      fun n hn => compares_mix (W n) T hη hn)

end AlternatingHeight.Heat.Edge

end

noncomputable section
/-! Calibration of the four-direction rule against every positive
mixture on compactly contained liquid domains. -/

open ASM.Paper.Surface Finset Filter MeasureTheory Module
open scoped Classical Topology

namespace AlternatingHeight.Heat
open Moves Effective

variable {Ω : Set Plane}
local notation "μ" => volume.restrict Ω
local notation "ν" => volume.restrict AlternatingHeight.square
local notation "e₂" => Basis.finTwoProd ℝ

theorem MassLaw.Rule.ratio (D D' : MassLaw.Rule) (ho : IsOpen Ω)
    (hk : IsCompact (closure Ω)) (hu : closure Ω ⊆ liquid) :
    Ratio μ D.activity D'.activity (D'.activity / D.activity) := by
  have hΩ : Ω ⊆ liquid := subset_closure.trans hu
  obtain ⟨a,_,ha,ha'⟩ := D.bounds hk hu
  obtain ⟨b,C,hb,hb'⟩ := D'.bounds hk hu
  constructor
  · have hm := D.activity_ae ho.measurableSet hΩ
    have hm' := D'.activity_ae ho.measurableSet hΩ
    refine memLp_top_of_bound (hm'.aemeasurable.div hm.aemeasurable).aestronglyMeasurable
      (C/a) ?_
    filter_upwards [ae_restrict_mem ho.measurableSet] with x hx
    have hs := (ha' x (subset_closure hx)).1
    have ht := hb' x (subset_closure hx)
    rw [Pi.div_apply,Real.norm_eq_abs,abs_of_pos (div_pos (hb.trans_le ht.1) (ha.trans_le hs))]
    exact div_le_div₀ ((hb.le.trans ht.1).trans ht.2) ht.2 ha hs
  filter_upwards [ae_restrict_mem ho.measurableSet] with x hx
  exact mul_div_cancel₀ _ (ha.trans_le (ha' x (subset_closure hx)).1).ne'

namespace Edge

variable {W : ∀ n, ASM n} {U : Ultrafilter ℕ} {δ : ℝ}
    {M N : Plane → Fin 2 → Fin 2 → ℝ} {D D' : MassLaw.Rule}

local notation "ℓ" => (U : Filter ℕ)

theorem Responds.calibration (hM : Responds U W D M) (hN : Responds U W D' N)
    (ho : IsOpen Ω) (hk : IsCompact (closure Ω)) (hu : closure Ω ⊆ liquid) :
    (∃ V, Sobolev e₂ μ Ω (D'.activity / D.activity) V ∧ Harmonic e₂ μ Ω M V) ∧
    (∃ V, Sobolev e₂ μ Ω (D.activity / D'.activity) V ∧ Harmonic e₂ μ Ω N V) ∧
    ∀ᵐ z ∂μ, ∀ i j, N z i j = (D'.activity z / D.activity z)^2 * M z i j := by
  obtain ⟨Λ,hΛ,hi,hu',hk'⟩ := exists_open_between_and_isCompact_closure hk open_liquid hu
  let : IsFiniteMeasure (volume.restrict Λ) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (measure_mono subset_closure).trans_lt hk'.measure_lt_top⟩
  obtain ⟨hc,⟨P⟩⟩ := hM Λ hΛ hk' hu'
  obtain ⟨_,⟨Q⟩⟩ := hN Λ hΛ hk' hu'
  obtain ⟨h₁,h₂,h₃⟩ := P.calibration Q hc hΛ (ae_restrict_mem hΛ.measurableSet)
    (D.ratio D' hΛ hk' hu') (D'.ratio D hΛ hk' hu') ho hk hi
  have ht : (volume.restrict Λ).restrict Ω = μ := by
    rw [Measure.restrict_restrict ho.measurableSet,Set.inter_eq_self_of_subset_left
      (subset_closure.trans hi)]
  rw [← ht]
  exact ⟨h₁,h₂,(ae_restrict_iff' ho.measurableSet).mpr h₃⟩

variable (W : ∀ n, ASM n)
local notation "R₄" => fun n => Board.rank (sites n) (W n)

theorem responds_four (hl : ℓ ≤ atTop)
    (hM : Represents e₂ ν liquid M (physicalForm U R₄)) : Responds U W MassLaw.four M :=
  responds MassLaw.four hl one_pos (Eventually.of_forall fun n => bulk_four (W n)) hM
    fun _ ho hk hu => patch_four W hl ho hk hu (approx_four (W := W) hl (subset_closure.trans hu)) hM

variable (T : Reflection) (hδ : 0 < δ)
local notation "Rₘ" => fun n => Board.mixRank (sites n) (W n) T.allowed hδ
local notation "Dₘ" => MassLaw.mix T.allowed δ hδ.le

theorem responds_mix (h₁ : δ ≤ 1) (hl : ℓ ≤ atTop)
    (hN : Represents e₂ ν liquid N (physicalForm U Rₘ)) : Responds U W Dₘ N :=
  responds Dₘ hl hδ (Eventually.of_forall fun n => bulk_mix (W n) T hδ h₁) hN
    fun _ ho hk hu => patch_mix W T hδ h₁ hl ho hk hu
      (approx_mix W T hδ h₁ hl (subset_closure.trans hu)) hN

theorem calibration (h₁ : δ ≤ 1) (hl : ℓ ≤ atTop)
    (hM : Represents e₂ ν liquid M (physicalForm U R₄))
    (hN : Represents e₂ ν liquid N (physicalForm U Rₘ))
    (ho : IsOpen Ω) (hk : IsCompact (closure Ω)) (hu : closure Ω ⊆ liquid) :
    (∃ V, Sobolev e₂ μ Ω ((Dₘ).activity / MassLaw.four.activity) V ∧ Harmonic e₂ μ Ω M V) ∧
    (∃ V, Sobolev e₂ μ Ω (MassLaw.four.activity / (Dₘ).activity) V ∧ Harmonic e₂ μ Ω N V) ∧
    ∀ᵐ z ∂μ, ∀ i j, N z i j =
      ((Dₘ).activity z / MassLaw.four.activity z)^2 * M z i j :=
  (responds_four W hl hM).calibration (responds_mix W T hδ h₁ hl hN) ho hk hu

end Edge
end AlternatingHeight.Heat

end

noncomputable section
/-! Analytic representatives of the local activity ratios solve the
weak equation for the four-direction matrix. -/

open ASM.Paper.Surface Finset Filter MeasureTheory Module
open scoped Classical Topology

namespace AlternatingHeight.Heat.Edge
open Moves Effective

variable {W : ∀ n, ASM n} {U : Ultrafilter ℕ} {δ : ℝ}
    {M N : Rigid.Tensor} {D D' : MassLaw.Rule}
    {Ω : Set Plane} {f : Plane → ℝ}

local notation "ν" => volume.restrict AlternatingHeight.square
local notation "e₂" => Basis.finTwoProd ℝ

theorem Responds.solution (hM : Responds U W D M) (hN : Responds U W D' N)
    (ho : IsOpen Ω) (hu : Ω ⊆ liquid) (hf : AnalyticOnNhd ℝ f Ω)
    (he : D'.activity / D.activity =ᵐ[volume.restrict Ω] f) :
    Rigid.Solution e₂ Ω M f := by
  apply Rigid.solution_local ho
  intro Λ hΛ hk hs
  obtain ⟨⟨V,hV,hH⟩,-⟩ := hM.calibration hN hΛ hk (hs.trans hu)
  exact Rigid.solution_patch hΛ hk hV (Rigid.smooth_patch e₂ ho hf hΛ hk hs)
    (ae_restrict_of_ae_restrict_of_subset (subset_closure.trans hs) he) hH

variable (W : ∀ n, ASM n)
local notation "R₄" => fun n => Board.rank (sites n) (W n)
local notation "ℓ" => (U : Filter ℕ)

theorem weak_four (hl : ℓ ≤ atTop)
    (hM : Represents e₂ ν liquid M (physicalForm U R₄)) :
    Rigid.WeakMatrix liquid M ∧ ∀ᵐ z, z ∈ liquid → 0 < M z 1 1 := by
  refine ⟨Rigid.weak_matrix hM open_liquid liquid_subset,
    Rigid.positive_of_controls open_liquid ?_⟩
  intro Λ ho hk hu
  have hc := (patch_four W hl ho hk hu
    (approx_four (W := W) hl (subset_closure.trans hu)) hM).controls
  rw [Measure.restrict_restrict_of_subset ((subset_closure.trans hu).trans liquid_subset)] at hc
  exact hc

variable (T : Reflection) (hδ : 0 < δ)
local notation "Dₘ" => MassLaw.mix T.allowed δ hδ.le

theorem mix_solution (h₁ : δ ≤ 1) (hl : ℓ ≤ atTop)
    (hM : Represents e₂ ν liquid M (physicalForm U R₄))
    (ho : IsOpen Ω) (hu : Ω ⊆ liquid) (hf : AnalyticOnNhd ℝ f Ω)
    (he : (Dₘ).activity / MassLaw.four.activity =ᵐ[volume.restrict Ω] f) :
    Rigid.Solution e₂ Ω M f := by
  obtain ⟨N,hN⟩ := represents hl hδ (Eventually.of_forall fun n => bulk_mix (W n) T hδ h₁)
  exact (responds_four W hl hM).solution (responds_mix W T hδ h₁ hl hN) ho hu hf he

theorem mix_solution_sub (h₁ : δ ≤ 1) (hl : ℓ ≤ atTop)
    (hM : Represents e₂ ν liquid M (physicalForm U R₄))
    (ho : IsOpen Ω) (hu : Ω ⊆ liquid) (hf : AnalyticOnNhd ℝ f Ω)
    (he : ∀ᵐ z ∂volume.restrict Ω, (Dₘ).activity z / MassLaw.four.activity z = f z + δ) :
    Rigid.Solution e₂ Ω M f := by
  have hr : AnalyticOnNhd ℝ (fun z => f z + δ) Ω :=
    fun z hz => (hf z hz).add analyticAt_const
  have hs := mix_solution W T hδ h₁ hl hM ho hu hr he
  simpa only [add_sub_cancel_right] using Rigid.solution_sub_const hs δ

end AlternatingHeight.Heat.Edge

end

noncomputable section
/-! The four-direction activity is half the sum of the side activities.
Every individual side ratio is harmonic whenever it has an analytic
representative. -/

open ASM.Paper.Surface Finset Filter MeasureTheory Module
open scoped Classical Topology BigOperators

namespace AlternatingHeight.Heat

namespace MassLaw
open SmoothGrid Embed Moves

variable {z : Plane} {δ : ℝ}

theorem combine {ι : Type*} (I : Finset ι) (c : ι → ℝ) (L : ι → Rule)
    (r : ℝ) (D : Rule)
    (h : ∀ {n : ℕ} {S : Finset Lattice} {W : ASM n} (e : Edge (Board S W)),
      ∑ i ∈ I, c i * (L i).val e = r * D.val e) (hz : z ∈ liquid) :
    ∑ i ∈ I, c i * (L i).activity z = r * D.activity z := by
  have hr := liquid_regular hz
  refine tendsto_nhds_unique (tendsto_finsetSum I fun i _ =>
    ((L i).level_tendsto hr).const_mul (c i)) ?_
  apply ((D.level_tendsto hr).const_mul r).congr
  intro k
  have ht (E : Rule) := spatial_tendsto (E.tile k) hr.1 hr.2.1 hr.2.2
  symm
  refine tendsto_nhds_unique (tendsto_finsetSum I fun i _ => (ht (L i)).const_mul (c i)) ?_
  apply ((ht D).const_mul r).congr
  intro n
  simp only [spatialAt,spatialMean,blockMean,mul_expect,← expect_sum_comm]
  refine expect_congr rfl fun M _ => expect_congr rfl fun p _ => ?_
  simp only [Rule.tile,Rule.read,mul_sum]
  rw [sum_comm (s := I)]
  refine sum_congr rfl fun e _ => ?_
  split
  · exact (h e).symm
  simp

theorem mix_activity (T : Reflection) (hδ : 0 ≤ δ) (hz : z ∈ liquid) :
    (mix T.allowed δ hδ).activity z = δ * four.activity z + (Side.rule T).activity z := by
  let L (b : Bool) := if b then four else Side.rule T
  let c (b : Bool) := if b then δ else 1
  have hv {n : ℕ} {S : Finset Lattice} {W : ASM n} (e : Edge (Board S W)) :
      ∑ b, c b * (L b).val e = 1 * (mix T.allowed δ hδ).val e := by
    simp [L,c,four,Side.rule,Rule.val,mix]
    congr 1
  simpa [Fintype.sum_bool,L,c] using (combine univ c L 1 (mix T.allowed δ hδ) hv hz).symm

theorem four_activity (hz : z ∈ liquid) :
    ∑ T ∈ Reflection.rules, (Side.rule T).activity z = 2 * four.activity z := by
  have hv {n : ℕ} {S : Finset Lattice} {W : ASM n} (e : Edge (Board S W)) :
      ∑ T ∈ Reflection.rules, 1 * (Side.rule T).val e = 2 * four.val e := by
    have h₀ : four.val e = (Board.rank S W).copies e.lo e.hi := by
      rw [Rule.val]
      split <;> simp [four]
    rw [h₀]
    simp only [Side.rule,Rule.val,zero_mul,one_mul,zero_add]
    have hf (T : Reflection) : Board.Admits T.allowed e.lo e.hi ↔ FlatRule (T.edge S W e) :=
      Board.admits_iff_flat (fun _ _ => Iff.rfl) e
    simp_rw [hf]
    exact Reflection.sum_flat e
  simpa only [one_mul] using (combine Reflection.rules (fun _ => 1) Side.rule 2 four hv hz)

end MassLaw

namespace Edge
open Moves Effective

variable (W : ∀ n, ASM n) {U : Ultrafilter ℕ} {M : Rigid.Tensor}
    {Ω : Set Plane} {f : Plane → ℝ}
local notation "ν" => volume.restrict AlternatingHeight.square
local notation "e₂" => Basis.finTwoProd ℝ
local notation "R₄" => fun n => Board.rank (sites n) (W n)

theorem side_solution (T : Reflection) (hl : (U : Filter ℕ) ≤ atTop)
    (hM : Represents e₂ ν liquid M (physicalForm U R₄))
    (ho : IsOpen Ω) (hu : Ω ⊆ liquid) (hf : AnalyticOnNhd ℝ f Ω)
    (he : (Side.rule T).activity / MassLaw.four.activity =ᵐ[volume.restrict Ω] f) :
    Rigid.Solution e₂ Ω M f := by
  apply mix_solution_sub W T one_pos le_rfl hl hM ho hu hf
  filter_upwards [ae_restrict_mem ho.measurableSet,he] with z hz hz'
  obtain ⟨b,_,hb,h⟩ := MassLaw.four.bounds (isCompact_singleton (x := z))
    (Set.singleton_subset_iff.mpr (hu hz))
  have hp := hb.trans_le (h z rfl).1
  rw [MassLaw.mix_activity T zero_le_one (hu hz),add_div,one_mul,div_self hp.ne',add_comm]
  exact congrArg (· + 1) hz'

end Edge
end AlternatingHeight.Heat

end

noncomputable section
/-! The four physical readings in angular order. -/

open ASM.Paper ASM.Paper.Surface

namespace AlternatingHeight.Heat.Torus
open Radial

variable {z : Plane}

theorem activity_spin (hz : SmoothGrid.Regular z) :
    let p := AlternatingHeight.grad candidate z
    (Side.rule .id).activity z = intensity p ∧
    (Side.rule .col).activity z = intensity (spin p) ∧
    (Side.rule .half).activity z = intensity (spin (spin p)) ∧
    (Side.rule .row).activity z = intensity (spin (spin (spin p))) := by
  intro p
  refine ⟨side_activity .id hz,?_,side_activity .half hz,?_⟩
  · exact (side_activity .col hz).trans (intensity_swap (Reflection.col.slope_mem hz.2.2)).symm
  refine (side_activity .row hz).trans ((intensity_swap (Reflection.row.slope_mem hz.2.2)).symm.trans ?_)
  simp [Reflection.slope,spin,p]

end AlternatingHeight.Heat.Torus

end

noncomputable section
/-! Passing linear identities and inequalities for the four responses
to pointwise statements at every liquid point. -/

open ASM.Paper ASM.Paper.Surface Filter MeasureTheory Set
open scoped Topology Classical

namespace AlternatingHeight.Heat.Side
open Effective

variable {z : Plane} {f g : Plane → ℝ}

theorem continuous_activity (R : Reflection) (hz : z ∈ liquid) :
    ContinuousAt (rule R).activity z := by
  have h : Continuous R.slope := by
    change Continuous (fun p => R.slope p)
    cases R <;> simp only [Reflection.slope] <;> fun_prop
  have hp := (SmoothGrid.liquid_regular hz).2.2
  have hc : ContinuousAt (fun x => R.slope (AlternatingHeight.grad candidate x)) z :=
    h.continuousAt.comp (f := AlternatingHeight.grad candidate) (SmoothGrid.liquid_grad_continuous hz)
  apply ((Torus.length_cost.continuous (R.slope_mem hp)).comp
    (f := fun x => R.slope (AlternatingHeight.grad candidate x)) hc).congr
  filter_upwards [open_liquid.mem_nhds hz] with x hx
  exact (Torus.side_activity R (SmoothGrid.liquid_regular hx)).symm

theorem continuous_B (hz : z ∈ liquid) : ContinuousAt B z := by
  exact (((continuous_activity .half hz).add (continuousAt_fst.mul
    ((continuous_activity .row hz).sub (continuous_activity .id hz)))).add
    (continuousAt_snd.mul ((continuous_activity .id hz).sub (continuous_activity .col hz)))).div_const 2

theorem product_continuous (hf : Effective.Test liquid f) (hg : ∀ z ∈ liquid, ContinuousAt g z) :
    Continuous (fun x => f x * g x) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases h : x ∈ tsupport f
  · exact hf.1.continuous.continuousAt.mul (hg _ (hf.2.2 h))
  apply (continuousAt_const (y := (0:ℝ))).congr
  filter_upwards [notMem_tsupport_iff_eventuallyEq.mp h] with y hy
  simp [hy]

theorem product_integrable (hf : Effective.Test liquid f) (hg : ∀ z ∈ liquid, ContinuousAt g z) :
    Integrable (fun x => f x * g x) :=
  (product_continuous hf hg).integrable_of_hasCompactSupport (hf.2.1.mul_right)

theorem local_sign (hg : ∀ z ∈ liquid, ContinuousAt g z)
    (h : ∀ f, Effective.Test liquid f → (∀ x, 0 ≤ f x) → 0 ≤ ∫ x, f x * g x)
    (hz : z ∈ liquid) : 0 ≤ g z := by
  by_contra! hn
  let V := liquid ∩ interior {x | g x < 0}
  have hs : z ∈ V := ⟨hz,mem_interior_iff_mem_nhds.mpr
    ((hg _ hz).eventually (gt_mem_nhds hn))⟩
  obtain ⟨f,hf,h₁,h₂⟩ := cutoff (open_liquid.inter isOpen_interior)
    isCompact_singleton (singleton_subset_iff.mpr hs)
  have hu : Effective.Test liquid f := ⟨hf.1,hf.2.1,hf.2.2.trans inter_subset_left⟩
  have ha : 0 ≤ (fun x => -(f x * g x)) := by
    intro x
    by_cases hx : x ∈ V
    · exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (h₂ x).1
        (le_of_lt (show g x < 0 from interior_subset (s := {x | g x < 0}) hx.2)))
    simp [hf.out hx]
  have hp := integral_pos_of_integrable_nonneg_nonzero
    (product_continuous hu hg).neg (product_integrable hu hg).neg ha
    (x := z) (by simpa [h₁ z (mem_singleton z)] using hn.ne)
  simp only [Pi.neg_apply] at hp
  rw [integral_neg] at hp
  exact hp.not_ge (neg_nonpos.mpr (h _ hu (fun x => (h₂ x).1)))

end AlternatingHeight.Heat.Side

end

noncomputable section
/-! The bottom response and the alternating sum of the four activities
are determined at every point of the liquid by their integrated limits. -/

open ASM.Paper ASM.Paper.Surface Finset Filter MeasureTheory
open scoped Classical BigOperators Topology

namespace AlternatingHeight.Heat.Side

variable {f : Plane → ℝ} {z : Plane}

theorem integral_nonnegative (W : ∀ n, ASM n) (hf : Effective.Test liquid f)
    (hp : ∀ x, 0 ≤ f x) : 0 ≤ ∫ z, f z * B z := by
  have h (R : Reflection) {g} (hg : Effective.Test liquid g) :=
    (rule R).sum_diagonal hg.1.continuous hg.2.1 hg.2.2 W
  have hx := hf.mul contDiff_fst
  have hy := hf.mul contDiff_snd
  rw [integral_B Set.Subset.rfl hf]
  apply ge_of_tendsto ((((h .half hf).add ((h .row hx).sub (h .id hx))).add
    ((h .id hy).sub (h .col hy))).div_const 2)
  filter_upwards [eventually_gt_atTop 1] with n hn
  simp only [MassLaw.Rule.sum,← sub_div,← add_div,← sum_sub_distrib,← sum_add_distrib]
  refine div_nonneg (div_nonneg (sum_nonneg fun p h₁ => ?_) (sq_nonneg _)) (by norm_num)
  have hh := mul_nonneg (hp (meshPoint n p)) (bottom_nonneg (W n) hn p)
  rw [bottom_response (W n) h₁] at hh
  simp only [Pi.mul_apply]
  linarith only [hh]

theorem B_nonneg (hz : z ∈ liquid) : 0 ≤ B z :=
  local_sign (fun _ h => continuous_B h)
    (fun _ h => integral_nonnegative (fun _ => Classical.ofNonempty) h) hz

private theorem difference_mesh (n : ℕ) (V : ASM n) (g : Plane → ℝ) :
    (rule .row).sum n V g + (rule .col).sum n V g -
      ((rule .half).sum n V g + (rule .id).sum n V g) = 0 := by
  simp only [MassLaw.Rule.sum,← sub_div,← add_div,← sum_sub_distrib,← sum_add_distrib]
  rw [div_eq_zero_iff]
  left
  apply sum_eq_zero
  intro p hp
  rw [← response_nw _ hp,← response_ne _ hp,← response_sw _ hp,← response_se _ hp]
  ring

def difference (z : Plane) :=
  ((rule .row).activity z + (rule .col).activity z) -
  ((rule .half).activity z + (rule .id).activity z)

theorem difference_zero (W : ∀ n, ASM n) (hf : Effective.Test liquid f) :
    (∫ z, f z * difference z) = 0 := by
  have h (R : Reflection) := (rule R).sum_diagonal hf.1.continuous hf.2.1 hf.2.2 W
  have hi (R : Reflection) : Integrable (fun z => f z * (rule R).activity z) :=
    product_integrable hf fun _ hz => continuous_activity R hz
  simp only [difference,mul_sub,mul_add]
  have ha := (hi .row).add (hi .col)
  have hb := (hi .half).add (hi .id)
  simp only [Pi.add_def] at ha hb
  rw [integral_sub ha hb,
    integral_add (hi .row) (hi .col),integral_add (hi .half) (hi .id)]
  have ht := ((h .row).add (h .col)).sub ((h .half).add (h .id))
  simp only [difference_mesh] at ht
  exact tendsto_nhds_unique ht tendsto_const_nhds

theorem balance (hz : z ∈ liquid) :
    (rule .row).activity z + (rule .col).activity z =
      (rule .half).activity z + (rule .id).activity z := by
  have h (x) (hx : x ∈ liquid) : ContinuousAt difference x :=
    ((continuous_activity .row hx).add (continuous_activity .col hx)).sub
      ((continuous_activity .half hx).add (continuous_activity .id hx))
  have hi (g) (hg : Effective.Test liquid g) :=
    difference_zero (fun _ => Classical.ofNonempty) hg
  have hp := local_sign h (fun g hg _ => (hi g hg).ge) hz
  have hn : 0 ≤ -difference z := local_sign (g := fun x => -difference x)
    (fun x hx => (h x hx).neg) (fun g hg _ => by
      simp only [mul_neg,integral_neg,hi _ hg,neg_zero,le_refl]) hz
  exact sub_eq_zero.mp (le_antisymm (neg_nonneg.mp hn) hp)

end AlternatingHeight.Heat.Side

end

noncomputable section
/-! Marks anchored in a compact subset of an exterior region can only
change the observable if their length is comparable with the mesh size
in lattice units. An eighth run moment absorbs a crude degree estimate. -/

open ASM.Paper.Surface ASM.Paper.Calibration Finset Filter
open scoped Classical Topology

namespace AlternatingHeight.Heat.Edge
open Moves

section Single

variable {n A : ℕ} {W : ASM n} {R : Rank (Board (sites n) W)}
    {K : Set Plane} {C c r B : ℝ}

local notation "V" => Board (sites n) W
local notation "E" => Edge (Board (sites n) W)

private theorem incident_bound (x : V) :
    (#(univ.filter (Incident x)) : ℝ) ≤ 8 * (n:ℝ)^4 := by
  have hs : univ.filter (Incident x) ⊆ (sites n).biUnion (through x) := by
    intro e he
    exact mem_biUnion.mpr ⟨e.anchor,e.support_free e.anchor_mem,
      mem_through.mpr ⟨(mem_filter.mp he).2,e.anchor_mem⟩⟩
  have hb : #(univ.filter (Incident x)) ≤ #(sites n)*(8*n^2) := by
    refine ((card_le_card hs).trans card_biUnion_le).trans ?_
    simpa using (sum_le_sum (s := sites n) fun p _ =>
      through_card (x := x) (p := p) (k := n) (fun e _ => e.support_bound))
  calc
    _ ≤ (#(sites n):ℝ)*(8*(n:ℝ)^2) := by exact_mod_cast hb
    _ ≤ (n:ℝ)^2*(8*(n:ℝ)^2) := mul_le_mul_of_nonneg_right (Outer.card_sites_le _) (by positivity)
    _ = _ := by ring

private theorem div_rough (h : LocalRule R) (v : E → ℝ) :
    ∑ x, R.graph.div v x ^ 2 ≤ 256*(n:ℝ)^4 * ∑ e, v e ^ 2 := by
  have hx (x : V) : R.graph.div v x ^ 2 ≤
      8*(n:ℝ)^4 * ∑ e with Incident x e, 16 * v e ^ 2 := by
    have ht : R.graph.div v x = ∑ e with Incident x e, R.graph.inc x e * v e := by
      refine (sum_subset (filter_subset _ _) ?_).symm
      intro e he hh
      have hz : R.graph.inc x e = 0 :=
        by_contra fun hn => hh (mem_filter.mpr ⟨he,inc_incident hn⟩)
      rw [hz,zero_mul]
    rw [ht]
    refine sq_sum_le_card_mul_sum_sq.trans (mul_le_mul (incident_bound x)
      (sum_le_sum fun e _ => ?_) (sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
    have hi : |R.graph.inc x e| ≤ 4 := by
      have hm := h.mult e
      have hp := R.graph.mult_pos e
      rw [Network.inc,abs_le]
      split_ifs <;> constructor <;> linarith
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right
      (by rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) hi 2).trans (by norm_num))
      (sq_nonneg _)
  apply (sum_le_sum (s := univ) (fun x _ => hx x)).trans
  rw [← mul_sum,← endpoint_sum (fun _ e => 16 * v e ^ 2),mul_sum,mul_sum]
  exact sum_le_sum fun e _ => le_of_eq (by ring)

private theorem long_div (h : LocalRule R) (hn : 0 < n) (hA : 0 < A) (hr : 0 < r)
    (hC : 0 ≤ C) (ht : ∀ p, meshPoint n p ∈ K → RunTail (sites n) W p A C c)
    (v : E → ℝ) (hv : ∀ e, |v e| ≤ B) (hs : ∀ e, v e ≠ 0 → e.sitePoint ∈ K)
    (hl : ∀ e, v e ≠ 0 → r * n ≤ (#e.support:ℝ)) :
    normalizer (sites n) W * ∑ x, R.graph.div v x ^ 2 ≤
      (256 * (8 * budgetCost A (8+2) C c) * B^2 / r^8) / (n:ℝ)^2 := by
  let T := (sites n).filter (fun p => meshPoint n p ∈ K)
  let D := 8 * budgetCost A (8+2) C c
  have hD : 0 ≤ D := mul_nonneg (by norm_num) (budgetCost_nonneg _ _ hC _)
  have ht' : ∀ p ∈ T, RunTail (sites n) W p A C c :=
    fun p hp => ht p (mem_filter.mp hp).2
  have hm : normalizer (sites n) W * ∑ e, v e ^ 2 ≤ D * ((n:ℝ)^2 * (B^2/(r*n)^8)) := by
    refine (weighted_charge hA ht' 8 (fun _ => B^2/(r*n)^8) (fun e => v e ^ 2)
      (fun _ => by positivity) ?_).trans ?_
    · intro e he
      have hh : v e ≠ 0 := fun hz => he (by simp [hz])
      refine ⟨e.anchor,e.anchor_mem,mem_filter.mpr ⟨e.support_free e.anchor_mem,hs e hh⟩,?_⟩
      have hb := (hl e hh).trans (length_budget hA e.anchor_mem)
      rw [← sq_abs]
      apply (pow_le_pow_left₀ (abs_nonneg _) (hv e) 2).trans
      apply le_trans _ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hb 8)
        (show 0 ≤ B^2/(r*n)^8 by positivity))
      exact (div_mul_cancel₀ _ (by positivity)).symm.le
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      ((Nat.cast_le.mpr (card_le_card (filter_subset _ _))).trans (Outer.card_sites_le _))
      (by positivity)) hD
  apply (mul_le_mul_of_nonneg_left (div_rough h v) (normalizer_pos _ _).le).trans
  rw [mul_left_comm]
  apply (mul_le_mul_of_nonneg_left hm (show 0 ≤ 256*(n:ℝ)^4 by positivity)).trans
  dsimp only [D]
  exact le_of_eq (by field_simp)

end Single

variable {W : ∀ n, ASM n} {R : ∀ n, Rank (Board (sites n) (W n))}
    {K O : Set Plane} {l : Filter ℕ} {B H : ℝ}
    {Y : ∀ n, Board (sites n) (W n) → ℝ}

set_option maxHeartbeats 400000 in
theorem Exterior.long_limit (h : Exterior l O Y) (hl : l ≤ atTop)
    (hr : ∀ᶠ n in l, LocalRule (R n))
    (ho : IsOpen O) (hd : O ⊆ liquid) (hk : IsCompact K) (hu : K ⊆ O)
    (hH : 0 ≤ H)
    (hy : ∀ᶠ n in l, pair (fun _ => normalizer (sites n) (W n)) (Y n) (Y n) ≤ H)
    (w : ∀ p : ℝ × ℕ, Edge (Board (sites p.2) (W p.2)) → ℝ)
    (hw : ∀ᶠ p in shortTime l, ∀ e, |w p e| ≤ B ∧ (w p e ≠ 0 → e.sitePoint ∈ K)) :
    Tendsto (fun p : ℝ × ℕ => pair (fun _ => normalizer (sites p.2) (W p.2)) (Y p.2)
      ((R p.2).graph.div (w p))) (shortTime l) (𝓝 0) := by
  obtain ⟨r,hr',hO⟩ := hk.exists_cthickening_subset_open ho hu
  have hx := h _ hk.cthickening hO
  have hs : ∀ z ∈ K, SmoothGrid.Regular z := fun _ hz => SmoothGrid.liquid_regular (hd (hu hz))
  obtain ⟨A,C,c,hA,hC,_,ht⟩ :=
    (IsCompact_runs hk hs).interior hk (fun z hz => (hs z hz).1)
  let D := 256 * (8 * budgetCost A (8+2) C c) * B^2 / r^8
  have hn : Tendsto (fun p : ℝ × ℕ => (p.2:ℝ)) (shortTime l) atTop :=
    tendsto_natCast_atTop_atTop.comp (shortTime.size.mono_right hl)
  have hlim : Tendsto (fun p : ℝ × ℕ => H * (D/(p.2:ℝ)^2)) (shortTime l) (𝓝 0) := by
    have hv : Tendsto (fun p : ℝ × ℕ => D/(p.2:ℝ)^2) (shortTime l) (𝓝 0) :=
      tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp hn)
    simpa only [mul_zero] using hv.const_mul H
  apply zero_of_sq_le hlim
  filter_upwards [shortTime.size.eventually (hx.and (hy.and hr)),
    shortTime.size.eventually ((ht.and (eventually_gt_atTop 0)).filter_mono hl),hw]
      with p hp hn' hw'
  obtain ⟨hx',hy',hr₀⟩ := hp
  obtain ⟨ht',hn₀⟩ := hn'
  let v (e : Edge (Board (sites p.2) (W p.2))) :=
    if Y p.2 e.hi = Y p.2 e.lo then 0 else w p e
  have hv (e) : |v e| ≤ B := by
    dsimp only [v]
    split
    · rw [abs_zero]
      exact (abs_nonneg _).trans (hw' e).1
    exact (hw' e).1
  have hK (e) (he : v e ≠ 0) : e.sitePoint ∈ K :=
    (hw' e).2 (fun hh => he (by simp [v,hh]))
  have hL (e) (he : v e ≠ 0) : r * p.2 ≤ (#e.support : ℝ) := by
    by_contra! hs'
    apply he
    apply ite_eq_left
    apply hx'
    intro q hq
    refine Metric.mem_cthickening_of_dist_le _ e.sitePoint _ _ (hK e he) ?_
    rw [dist_comm]
    exact le_of_mul_le_mul_right ((mesh_range hn₀ (small_diam e.anchor_mem hq).mem).trans
      hs'.le) (by exact_mod_cast hn₀ : 0 < (p.2:ℝ))
  have hnz := (normalizer_pos (sites p.2) (W p.2)).le
  have he : pair (fun _ => normalizer (sites p.2) (W p.2)) (Y p.2)
      ((R p.2).graph.div (w p)) = pair (fun _ => normalizer (sites p.2) (W p.2))
        (Y p.2) ((R p.2).graph.div v) := by
    rw [pair,pair,← mul_sum,← mul_sum,Network.adjoint,Network.adjoint]
    congr 1
    refine sum_congr rfl fun e _ => ?_
    dsimp only [v]
    split
    · next he => simp [Network.d,Rank.graph,he]
    rfl
  rw [he]
  refine (pair_sq_le (fun _ => hnz) _ _).trans (mul_le_mul hy' ?_
    (sum_nonneg fun x _ => mul_nonneg hnz (mul_self_nonneg _)) hH)
  rw [pair,← mul_sum]
  simp_rw [← sq]
  exact long_div hr₀ hn₀ hA hr' hC.le (fun z hz => (ht' z hz).2 _) v hv hK hL

end AlternatingHeight.Heat.Edge
