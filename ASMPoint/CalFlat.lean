module

public import ASMPoint.CalResponse

/-! Uniform annihilation of bounded edge tests. At fixed positive time
the smoothed equation controls the operator in supremum norm. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ASM.Paper.Surface Finset
open scoped Topology Classical BigOperators
namespace AlternatingHeight.Point.Cell.Cal
open Heat Moves

variable {n : ℕ} {V : ASM n} {t A B C ε : ℝ} {a f : Plane → ℝ} {l : Filter ℕ}

def Flat (q : Labels V) (α : Lattice → ℝ) (ε : ℝ) :=
  ∀ (C : ℝ), 0 ≤ C → ∀ (b : Labels V), (∀ e, |b e| ≤ C) →
    |interaction q (fun e => α (root e) * b e)| ≤ ε * C

theorem flat_bound (hn : 0 < n) (ht : 0 < t) (ha : ∀ x, |a x| ≤ A)
    (hf : ∀ x, |f x| ≤ B) (hA : 0 ≤ A) (hB : 0 ≤ B) (V : ASM n) :
    Flat (solve V f t) (wt a n) (6 * (2*B/t) * A / n) := by
  intro C hC b hb
  let q := solve V f t
  let d := 2*B/t
  have hd : 0 ≤ d := by unfold d; positivity
  have hq (e : Rises V) : |op V q e| ≤ d :=
    (le_div_iff₀' ht).mpr ((rev hn V).grad_bound ht.le ((Edge.bulk_four V).sample_abs hf) e)
  have ha' (p : Lattice) : |wt a n p| ≤ A/n := by
    rw [wt,abs_div,Nat.abs_cast]
    exact div_le_div_of_nonneg_right (ha _) (by positivity)
  rw [pair_action hn,Heat.pair]
  apply (abs_sum_le_sum_abs ..).trans
  refine le_trans ?_ ((mul_le_mul_of_nonneg_right (Edge.bulk_four V).mass_bound
    (by positivity : 0 ≤ A/n * C * d)).trans_eq (by unfold d; ring))
  rw [sum_mul]
  refine sum_le_sum fun e _ => ?_
  rw [abs_mul,abs_of_pos ((rev hn V).mass_pos e),abs_mul,abs_mul]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (mul_le_mul (ha' _) (hb e) (abs_nonneg _) (by positivity)) (hq e)
      (abs_nonneg _) (by positivity)) ((rev hn V).mass_pos e).le

theorem Flat.mono {q : Labels V} {α : Lattice → ℝ} (h : Flat q α A)
    (hab : A ≤ B) : Flat q α B :=
  fun C hC b hb => (h C hC b hb).trans (mul_le_mul_of_nonneg_right hab hC)

theorem flat_eventually (W : Background) (hl : l ≤ atTop)
    (ha : Effective.Test liquid a) (hf : Effective.Test liquid f) (he : 0 < ε) :
    ∀ᶠ p in shortTime l, Flat (solve (W p.2) f p.1) (wt a p.2) ε := by
  obtain ⟨A,hA,ha'⟩ := Edge.test_bound ha
  obtain ⟨B,hB,hf'⟩ := Edge.test_bound hf
  apply eventually_curry_iff.mpr
  filter_upwards [self_mem_nhdsWithin] with t ht
  have h₀ := (tendsto_const_div_atTop_nhds_zero_nat (6*(2*B/t)*A)).mono_left hl
  filter_upwards [(eventually_gt_atTop 0).filter_mono hl,h₀.eventually_le_const he] with n hn he'
  exact (flat_bound hn ht ha' hf' hA hB (W n)).mono he'

end AlternatingHeight.Point.Cell.Cal
