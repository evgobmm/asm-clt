module

public import ASMPoint.CalResponse

/-! Replacing the interval average by the lexicographic root in the pairing.
The charge estimate is the one used for Edge.mask_close, with a different
choice of marked site. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ASM.Paper.Surface Finset
open scoped Topology Classical BigOperators
namespace AlternatingHeight.Point.Cell.Cal
open Heat Moves Heat.Edge

variable {ω : Ultrafilter ℕ} {f : Plane → ℝ}
local notation "ℓ" => (ω : Filter ℕ)

theorem root_mass (W : Background) (hl : ℓ ≤ atTop) (hf : Effective.Test liquid f) :
    MassClose ℓ (fun n => mass (W n)) (fun n => value (W n) f) (fun n => atRoot (W n) f) := by
  obtain ⟨L,hL⟩ := hf.regular
  obtain ⟨A,C,c,hA,hC,_,ht⟩ := IsCompact_runs hf.2.1
    (fun _ hx => SmoothGrid.liquid_regular (hf.2.2 hx))
  have hu : Tendsto (fun n : ℕ => 8 * (4*L^2) * budgetCost A (3+2) C c / (n:ℝ)^2) ℓ (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp
      (tendsto_natCast_atTop_atTop.mono_left hl))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · filter_upwards [(eventually_gt_atTop 0).filter_mono hl] with n hn
    exact (rev hn (W n)).sq_nonneg _
  filter_upwards [(eventually_gt_atTop 0).filter_mono hl,ht.filter_mono hl] with n hn ht'
  let d := value (W n) f - atRoot (W n) f
  have h := bulk_four (W n)
  rw [le_div_iff₀' (by positivity)]
  refine le_trans (b := (normalizer (sites n) (W n) / (n:ℝ)^2) *
    ∑ e, (net (W n)).mass e * ((n:ℝ)*d e)^2) ?_
    (Edge.charge_bound hn hA hC.le (by positivity) (fun p hp => ht' p hp (W n)) 3 _ ?_)
  · simp only [mass,Heat.pair,scaledMass,Network.markWeight,Pi.smul_apply,smul_eq_mul,mul_sum]
    exact sum_le_sum fun e _ => le_of_eq (by unfold d; ring)
  intro e he
  have hy : d e ≠ 0 := fun hz => he (by simp [hz])
  obtain ⟨p,hp,hk⟩ : ∃ p ∈ e.support, meshPoint n p ∈ tsupport f := by
    by_cases ha : value (W n) f e = 0
    · refine ⟨root e,rooted e,subset_tsupport _ ?_⟩
      intro hz
      exact hy (sub_eq_zero.mpr (ha.trans hz.symm))
    exact h.toLocalRule.sample_support ⟨hf.1,hf.2.1,Set.Subset.rfl⟩ ha
  refine ⟨p,hp,hk,?_⟩
  have hs : (n:ℝ)*|d e| ≤ L * #e.support := by
    rw [← le_div_iff₀' (by positivity),mul_div_assoc]
    exact h.toLocalRule.sample_diff hn hL (rooted e)
  have hx : ((n:ℝ)*d e)^2 ≤ (L * #e.support)^2 :=
    sq_le_sq.mpr (by rw [abs_mul,Nat.abs_cast]; exact hs.trans (le_abs_self _))
  have hm : (net (W n)).mass e ≤ 4 * #e.support := by
    rw [Network.mass,h.len]
    exact mul_le_mul_of_nonneg_right (h.mult e) (by positivity)
  refine (mul_le_mul hm hx (sq_nonneg _) (by positivity)).trans ?_
  rw [show 4 * (#e.support:ℝ) * (L * #e.support)^2 = 4 * L^2 * (#e.support:ℝ)^3 by ring]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (length_budget hA hp) 3) (by positivity)

theorem root_limit (W : Background) (hl : ℓ ≤ atTop) (hf : Effective.Test liquid f) :
    Tendsto (fun p : ℝ × ℕ => interaction (solve (W p.2) f p.1) (atRoot (W p.2) f))
      (shortTime ℓ) (𝓝 (cost f)) := by
  obtain ⟨B,_,hB⟩ := test_bound hf
  have hr : ∀ᶠ n in ℓ, Reversible (mass (W n)) (op (W n)) :=
    ((eventually_gt_atTop 0).filter_mono hl).mono fun n hn => rev hn (W n)
  have hs := ((eventually_gt_atTop 0).filter_mono hl).mono fun n hn => sample_bound hn (W n) hB
  have ht := label_res hl (Eventually.of_forall fun n => bulk_four (W n)) hf hf
  rw [form_cost W hl hf] at ht
  apply ((root_mass W hl hf).swap_res hr hs ht).congr'
  filter_upwards [shortTime.size.eventually ((eventually_gt_atTop 0).filter_mono hl)] with p hn
  exact (pair_flip hn _ _).symm

end AlternatingHeight.Point.Cell.Cal
