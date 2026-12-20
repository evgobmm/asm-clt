module

public import ASMPoint.Constitutive

/-! Summed density estimates for fields of bounded marked energy and polynomial growth. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ASM.Paper.Surface Finset
open scoped Topology Classical BigOperators
namespace AlternatingHeight.Point.Cell
open Heat Contour Moves Embed SmoothGrid Green

open Descend
variable {ω : Ultrafilter ℕ} {B : Background} {Q : Field B} {A n : ℕ}

theorem cheap_polynomial (ha : 0 < A) (j : ℕ) :
    ∀ᶠ n : ℕ in atTop, (n:ℝ)^2 * (4*((n:ℝ)^j)^2 / Descend.penalty (n/A)) ≤ 1 := by
  let L := 2+j*2
  have ht := (tendsto_pow_const_div_const_pow_of_one_lt L
    (show (1:ℝ) < 2^24 by norm_num)).mul_const ((2*(A:ℝ))^L * 4)
  rw [zero_mul] at ht
  obtain ⟨k,hk⟩ := eventually_atTop.mp (ht.eventually_lt_const one_pos)
  filter_upwards [eventually_ge_atTop (k*A),eventually_ge_atTop A] with n hn hN
  have hd := (Nat.le_div_iff_mul_le ha).mpr hn

  calc
    _ = (n:ℝ)^L * (4 / Descend.penalty (n/A)) := by
      unfold L
      rw [pow_add,pow_mul]
      ring
    _ ≤ ((↑(n/A):ℝ) * (2*A))^L * (4 / Descend.penalty (n/A)) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg n)
      (by exact_mod_cast twice_radius ha hN) _) (div_nonneg (by positivity) (penalty_pos _).le)
    _ ≤ _ := by
      refine le_trans (le_of_eq ?_) (hk (n/A) hd).le
      simp only [Descend.penalty,pow_mul,mul_pow]
      ring

theorem Modest.density (h : Modest ω Q) (hω : (ω : Filter ℕ) ≤ atTop)
    (A : ℕ) (ha : 0 < A) :
    ∃ j : ℕ, ∃ C > (0:ℝ), ∀ᶠ n in (ω : Filter ℕ),
      (∀ e, |Q n e| ≤ (n:ℝ)^j) ∧
      (∑ p ∈ sites n, (Point.density (Q n) (n/A) ((n:ℝ)^j) p)^2) ≤ C := by
  obtain ⟨j,hj⟩ := h.poly
  obtain ⟨H,hH,he⟩ := h.energy
  refine ⟨j,2^26 * H + 1,by positivity,?_⟩
  filter_upwards [hj,he,(cheap_polynomial ha j).filter_mono hω] with n hb hen hsmall
  refine ⟨hb,?_⟩
  have hk : ∀ e, 0 ≤ (net (B n)).kappa (rates (B n)).z (rates (B n)).coeff e :=
    Board.kappa_nonneg _ _ (rates (B n)).curl
  have hu := total_charge (rates (B n)) (Q n) hk (sites n)
  change _ ≤ 2 * marked (B n) (Q n) at hu
  have hv := hu.trans (mul_le_mul_of_nonneg_left hen (by norm_num : (0:ℝ) ≤ 2))
  have hh := (mul_le_mul_of_nonneg_right (Outer.card_sites_le n)
    (div_nonneg (show 0 ≤ 4*((n:ℝ)^j)^2 by positivity) (penalty_pos (n/A)).le)).trans hsmall
  simp_rw [density_sq,energyDensity]
  rw [sum_add_distrib,← sum_div,← mul_sum,sum_const,nsmul_eq_mul]
  apply add_le_add _ hh
  rw [div_le_iff₀ (by positivity)]
  linarith only [hv]

end AlternatingHeight.Point.Cell
