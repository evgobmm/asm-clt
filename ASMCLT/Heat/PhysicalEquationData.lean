module

public import ASMCLT.Heat.PhysicalEquationOne

@[expose] public section

noncomputable section
/-! Finite products yield one deterministic smooth reading, simultaneously
for every mass and resolvent test. -/

open ASM.Paper.Surface Finset Filter MeasureTheory
open scoped Classical Topology BigOperators

namespace AlternatingHeight.Heat.Edge
open Moves

variable {W : ∀ n, ASM n} {R : ∀ n, Rank (Board (sites n) (W n))}
    {U : Ultrafilter ℕ} {δ L : ℝ} {Ω : Set Plane} {I : Type} [Fintype I]
local notation "m₀" => fun n => scaledMass (R n)
local notation "A₀" => fun n => operator (R n)
local notation "ℓ" => (U : Filter ℕ)
local notation "R₄" => fun n => Board.rank (sites n) (W n)
local notation "V" => fun n => Board (sites n) (W n)
local notation "μ" => volume.restrict Ω

omit [Fintype I] in
private theorem sum_equation_test {g : I → Plane → ℝ} (hg : ∀ i, Effective.Test Ω (g i))
    (a : I → ℝ) (s : Finset I) : Effective.Test Ω (∑ i ∈ s, a i • g i) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [sum_empty]
    exact ⟨contDiff_const,by simp [HasCompactSupport],by simp⟩
  | @insert i s hi ih =>
    rw [sum_insert hi,show a i • g i = g i * fun _ => a i from funext fun _ => mul_comm _ _]
    exact ((hg i).mul contDiff_const).add ih

private theorem sum_eq (R : ∀ n, Rank (Board (sites n) (W n))) (g : I → Plane → ℝ)
    (H : I → ∀ n, V n → ℝ) (a : I → ℝ) :
    lowLift R g H - labels R (∑ i, a i • g i) = ∑ i, (lowTerm R (g i) (H i) - a i • labels R (g i)) := by
  funext n e
  simp only [Pi.sub_apply,lowLift,← labels_apply R,map_sum,map_smul,Finset.sum_apply,
    Pi.smul_apply,smul_eq_mul,lowTerm,sum_sub_distrib]
  exact congrArg (· - _) (sum_congr rfl fun i _ => mul_comm _ _)

theorem product_laws (D : MassLaw.Rule) (hr : ∀ n, D.Realizes (R n))
    (hl : ℓ ≤ atTop) (hδ : 0 < δ) (h : ∀ᶠ n in ℓ, Bulk (R n) δ) (hs : Spreads ℓ R)
    (hu : Ω ⊆ liquid) (ha : Effective.Activity μ Ω D.activity L ℓ m₀ (labels R))
    (g : I → Plane → ℝ) (H : I → ∀ n, V n → ℝ) (hg : ∀ i, Effective.Test Ω (g i))
    (hb : ∀ i, ∃ B, ∀ᶠ n in ℓ, (∀ x, |H i n x| ≤ B) ∧
      pair (fun _ => scale W n) (H i n) ((R₄ n).graph.A (diffusive n) (H i n)) ≤ B) :
    ∃ w : Plane → ℝ, Effective.Test Ω w ∧
      Effective.Reading μ Ω D.activity ℓ m₀ (labels R) (lowLift R g H) w ∧
      ∀ f, Effective.Test liquid f → Tendsto (resPair m₀ A₀ (labels R f) (lowLift R g H))
        (shortTime ℓ) (𝓝 (physicalForm U R f w)) := by
  let a := fun i => avgLimit U (H i)
  let w := ∑ i, a i • g i
  let Y := fun i => lowTerm R (g i) (H i) - a i • labels R (g i)
  have hw : Effective.Test Ω w := sum_equation_test hg a univ
  have he : lowLift R g H - labels R w = ∑ i, Y i := sum_eq R g H a
  have hv {f : Plane → ℝ} (hf : Effective.Test liquid f) (i : I) :=
    one_product D hr hl hδ h hs (hb i).choose_spec hf ((hg i).mono hu)
  refine ⟨w,hw,?_,?_⟩
  · intro f hf
    have ht : Tendsto (fun n => ∑ i, pair (m₀ n) (Y i n) (labels R f n)) ℓ (𝓝 0) := by
      simpa only [sum_const_zero] using tendsto_finsetSum univ fun i _ => (hv (hf.mono hu) i).1
    have hu' := ht.add (ha.law _ _ hw hf)
    rw [zero_add] at hu'
    apply hu'.congr
    intro n
    have h₁ : ∑ i, pair (m₀ n) (Y i n) (labels R f n) =
        pair (m₀ n) ((lowLift R g H - labels R w) n) (labels R f n) := by
      rw [he,Finset.sum_apply,pair_comm,pair_sum]
      exact sum_congr rfl fun _ _ => pair_comm ..
    rw [h₁,Pi.sub_apply,pair_sub_left,sub_add_cancel]
  intro f hf
  have ht : Tendsto (fun p => ∑ i, resPair m₀ A₀ (labels R f) (Y i) p) (shortTime ℓ) (𝓝 0) := by
    simpa only [sum_const_zero] using tendsto_finsetSum univ fun i _ => (hv hf i).2
  have hu' := ht.add (label_res hl h hf (hw.mono hu))
  rw [zero_add] at hu'
  apply hu'.congr
  intro p
  have h₁ : ∑ i, resPair m₀ A₀ (labels R f) (Y i) p =
      resPair m₀ A₀ (labels R f) (lowLift R g H - labels R w) p := by
    rw [he,resPair,Finset.sum_apply,map_sum,pair_sum]
    rfl
  rw [h₁,resPair,Pi.sub_apply,map_sub,pair_sub,resPair,resPair,sub_add_cancel]

end AlternatingHeight.Heat.Edge

end

noncomputable section
/-! Bounds for the continuum readings of the finite product approximants.
No gradient estimate on a chosen expansion of a product is required. -/

open ASM.Paper.Surface Finset Filter MeasureTheory Module
open scoped Classical Topology

namespace AlternatingHeight.Heat.Edge
open Moves Effective Descend

variable {W : ∀ n, ASM n} {R : ∀ n, Rank (Board (sites n) (W n))}
    {U : Ultrafilter ℕ} {δ B C J L : ℝ} {Ω : Set Plane} {u a χ : Plane → ℝ}
    {q : ∀ n, Edge (Board (sites n) (W n)) → ℝ}

local notation "m₀" => fun n => scaledMass (R n)
local notation "A₀" => fun n => operator (R n)
local notation "ℓ" => (U : Filter ℕ)
local notation "μ" => volume.restrict Ω
local notation "e₂" => Basis.finTwoProd ℝ

private theorem product_sq [IsFiniteMeasure μ]
    (hl : ℓ ≤ atTop) (h : ∀ᶠ n in ℓ, Bulk (R n) δ)
    (ha : Activity μ Ω a L ℓ m₀ (labels R)) (hu : Effective.Test Ω u)
    (hr : Reading μ Ω a ℓ m₀ (labels R) q u)
    (hb : ∀ᶠ n in ℓ, ∀ e, |q n e| ≤ B) :
    (∫ z in Ω, u z ^ 2) ≤ L * (6*B^2) := by
  refine (ha.square hu).trans (mul_le_mul_of_nonneg_left ?_ ha.scale)
  have ht := ((hr _ hu).const_mul 2).sub (ha.law _ _ hu hu)
  rw [two_mul,add_sub_cancel_right] at ht
  apply le_of_tendsto ht
  filter_upwards [h,hb,rev_bulk hl h] with n hn hn' hv
  have hh : pair (m₀ n) (q n) (q n) ≤ 6*B^2 := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hn.mass_bound (sq_nonneg _))
    rw [sum_mul]
    exact sum_le_sum fun e _ => by
      rw [← sq]
      exact mul_le_mul_of_nonneg_left (sq_le_sq.mpr ((hn' e).trans (le_abs_self _)))
        (hv.mass_pos e).le
  have hx := hv.sq_nonneg (q n - labels R u n)
  rw [pair_sub_left,pair_sub,pair_sub,pair_comm _ (labels R u n)] at hx
  linarith only [hx,hh]

private theorem product_grad [IsFiniteMeasure μ]
    (hl : ℓ ≤ atTop) (ho : IsOpen Ω) (hk : IsCompact (closure Ω))
    (hC : 0 ≤ C) (hc : GradientBound Ω C) (hJ : 0 ≤ J)
    (hR : ∀ᶠ n in ℓ, Compares (R n) J) (hm : MeanLaw ℓ R Ω a)
    (ha : Activity μ Ω a L ℓ m₀ (labels R)) (hu : Effective.Test Ω u)
    (hr : Reading μ Ω a ℓ m₀ (labels R) q u)
    (hb : ∀ᶠ n in ℓ, ∀ e, |q n e| ≤ B)
    (he : ∀ᶠ n in ℓ, pair (m₀ n) (q n) (A₀ n (q n)) ≤ B) (i : Fin 2) :
    (∫ z in Ω, Effective.grad e₂ u z i ^ 2) ≤ (2^27 * (J*B) + 1)*C := by
  obtain ⟨V,hv,hi⟩ := hm.gradient (N := id) (q := q) hl ho hk hC hc hJ hR ha
    tendsto_id hb he hr hu.mem
  have hh := hv.unique (hu.sobolev e₂) ho EventuallyEq.rfl i
  refine (integral_congr_ae ?_).trans_le (hi i)
  filter_upwards [hh,ae_restrict_mem ho.measurableSet] with z hz hz'
  rw [hz hz']

theorem ApproxLaw.data (hp : ApproxLaw ℓ R Ω) (D : MassLaw.Rule) (hD : ∀ n, D.Realizes (R n))
    (hl : ℓ ≤ atTop) (hδ : 0 < δ) (h : ∀ᶠ n in ℓ, Bulk (R n) δ) (hs : Spreads ℓ R)
    (ho : IsOpen Ω) (hk : IsCompact (closure Ω)) (hu : closure Ω ⊆ liquid)
    (hJ : 0 ≤ J) (hR : ∀ᶠ n in ℓ, Compares (R n) J) (hm : MeanLaw ℓ R Ω D.activity)
    (ha : Activity μ Ω D.activity L ℓ m₀ (labels R))
    (hχ : Effective.Test Ω χ) (hχ' : ∀ z, χ z ∈ Set.Icc (0:ℝ) 1)
    (hq : LabelBound ℓ m₀ A₀ q) :
    ∃ C C₀ C₁ : ℝ, ∀ j : ℕ, ∃ (w : Plane → ℝ) (Y : ∀ n, Edge (Board (sites n) (W n)) → ℝ),
      Effective.Test Ω w ∧ Reading μ Ω D.activity ℓ m₀ (labels R) Y w ∧
      (∀ f, Effective.Test liquid f → Tendsto (resPair m₀ A₀ (labels R f) Y)
        (shortTime ℓ) (𝓝 (physicalForm U R f w))) ∧
      (∫ z in Ω, w z ^ 2) ≤ C₀ ∧ (∀ i, (∫ z in Ω, Effective.grad e₂ w z i ^ 2) ≤ C₁) ∧
      (∀ᶠ n in ℓ, pair (m₀ n) (Y n) (A₀ n (Y n)) ≤ C) ∧
      (∀ᶠ n in ℓ, (∑ e, m₀ n e * |(labels R χ*q) n e - Y n e|) ≤ stepError j) := by
  let : IsFiniteMeasure μ :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (measure_mono subset_closure).trans_lt hk.measure_lt_top⟩
  obtain ⟨B,hB⟩ := hq.sup
  obtain ⟨E,hE⟩ := hq.energy
  obtain ⟨C,_,hc⟩ := hp χ hχ hχ' (max 0 (max B E)) (le_max_left _ _) q
    (hB.mono fun _ hn e => (hn e).trans ((le_max_left _ _).trans (le_max_right _ _)))
    (hE.mono fun _ hn => hn.trans ((le_max_right _ _).trans (le_max_right _ _)))
  obtain ⟨P,hP,he⟩ := gradient_estimate ho hk hu
  refine ⟨C,L*(6*C^2),(2^27*(J*C)+1)*P,?_⟩
  intro j
  obtain ⟨I,inst,g,H,hg,hb,hy⟩ := hc (stepError j) (by unfold stepError; positivity)
  obtain ⟨w,hw,hr,ht⟩ := product_laws D hD hl hδ h hs (subset_closure.trans hu) ha g H hg hb
  have h₀ := hy.mono fun _ hn => hn.1
  have h₁ := hy.mono fun _ hn => hn.2.1
  exact ⟨w,lowLift R g H,hw,hr,ht,product_sq hl h ha hw hr h₀,
    product_grad hl ho hk hP he hJ hR hm ha hw hr h₀ h₁,h₁,hy.mono fun _ hn => hn.2.2⟩

end AlternatingHeight.Heat.Edge
