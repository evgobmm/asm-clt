module

public import ASMPoint.CalReading

/-! Local mass convergence for the mean of the elementary labels.
The square's side may be any fixed small positive fraction of n. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ASM.Paper.Surface Finset
open scoped Topology Classical BigOperators
namespace AlternatingHeight.Point.Cell.Cal
open Heat Moves

variable {n d A : ℕ} {V : ASM n} {v : Lattice} {B C : ℝ}
  {f : Plane → ℝ} {ω : Ultrafilter ℕ} {z : Plane}

def deviation (q : Labels V) (f : Plane → ℝ) (v : Lattice) (d : ℕ) :=
  (∑ p ∈ Sweep.square v d, (u q p - site f n p)^2) / (n:ℝ)^2

theorem mass_sum (q : Labels V) :
    Heat.pair (mass V) q q =
      (∑ e, (net V).mass e * q e^2) / Fintype.card (States V) / (n:ℝ)^2 := by
  rw [mass,Edge.scaledMass,Network.markWeight,pair_scale,Heat.pair,Edge.normalizer]
  simp only [sq,States,net,rates]
  ring

theorem allowance_total (h : Interior V v d C) (hn : 0 < n)
    (q : Labels V) (B : ℝ) :
    (∑ p ∈ Sweep.square v d, allowance q p d B) / (n:ℝ)^2 ≤
      2^17 * Heat.pair (mass V) q q + 5*B^2 / Descend.penalty d := by
  have hc : (#(Sweep.square v d):ℝ) ≤ (n:ℝ)^2 :=
    (Nat.cast_le.mpr (card_le_card h.local_sites)).trans (Outer.card_sites_le n)
  simp only [allowance,sum_add_distrib,← sum_div,← mul_sum,
    sum_const,nsmul_eq_mul,mass_sum]
  rw [add_div]
  apply add_le_add
  · rw [mul_div_assoc,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (budget_total q _) (by positivity))
        (by positivity)) (by norm_num)
  rw [div_le_iff₀' (by positivity)]
  apply le_trans _ (mul_le_mul_of_nonneg_right hc
    (div_nonneg (by positivity : 0 ≤ 5*B^2) (Descend.penalty_pos d).le))
  exact le_of_eq (by ring)

theorem deviation_bound (h : Interior V v d C) (hn : 0 < n)
    (hB : 0 ≤ B) (hf : ∀ x, |f x| ≤ B) {q : Labels V} (hq : ∀ e, |q e| ≤ B) :
    deviation q f v d ≤
      (2^17 * Heat.pair (mass V) (q - value V f) (q - value V f) +
        5 * B^2 / Descend.penalty d) * Real.sqrt (1 + 3*C) := by
  refine (div_le_div_of_nonneg_right (sum_le_sum (fun _ hp => mean_error h hp hB hf hq))
    (sq_nonneg _)).trans ?_
  rw [← sum_mul,mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right (allowance_total h hn _ B) (Real.sqrt_nonneg _)

theorem penalty_limit (ha : 0 < A) (C : ℝ) :
    Tendsto (fun n : ℕ => C / Descend.penalty (n/A)) atTop (𝓝 0) := by
  have hs : Tendsto (fun n : ℕ => n/A) atTop atTop :=
    tendsto_atTop.mpr fun k => (eventually_ge_atTop (k*A)).mono fun _ hn =>
      (Nat.le_div_iff_mul_le ha).mpr hn
  have hh : Tendsto (fun n : ℕ => Descend.penalty (n/A)) atTop atTop := by
    simp only [Descend.penalty,pow_mul]
    exact (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2^24)).comp hs
  exact tendsto_const_nhds.div_atTop hh

def center (z : Plane) : Centers := location (fun _ => z)

local notation "ℓ" => (ω : Filter ℕ)

theorem deviation_limit (W : Background) (hl : ℓ ≤ atTop) (ha : 0 < A)
    (h : ∀ᶠ n in atTop, Interior (W n) (center z n) (n/A) C)
    (hf : Effective.Test liquid f) :
    Tendsto (fun p : ℝ × ℕ => deviation (solve (W p.2) f p.1) f
      (center z p.2) (p.2/A)) (shortTime ℓ) (𝓝 0) := by
  obtain ⟨B,hB,hb⟩ := Edge.test_bound hf
  have hm := (mass_limit W hl hf).const_mul (2^17)
  have ht := (penalty_limit ha (5*B^2)).comp (shortTime.size.mono_right hl)
  have hv := (hm.add ht).mul_const (Real.sqrt (1 + 3*C))
  rw [mul_zero,zero_add,zero_mul] at hv
  refine squeeze_zero' (Eventually.of_forall fun p =>
    div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)) ?_ hv
  filter_upwards [shortTime.size.eventually (h.filter_mono hl),
    shortTime.size.eventually ((eventually_gt_atTop 0).filter_mono hl),shortTime.pos]
      with p hp hn ht
  exact deviation_bound hp hn hB hb (solve_bound hn ht.le hb)

end AlternatingHeight.Point.Cell.Cal
