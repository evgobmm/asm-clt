module

public import ASMPoint.SubLoss

/-! A bound for the total squared error coefficient associated to a clipped average. Its two contributions are the lower cutoff on the denominator and the mass away from the anchor level. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ASM.Paper.Surface Finset
open scoped Topology Classical BigOperators
namespace AlternatingHeight.Point.Cell.Sublinear
open Heat Contour Moves Embed SmoothGrid Green

variable {n : ℕ} {V : ASM n} {P : Plan}

def anchorMass (X : Frame V) (R : ℕ) := ∑ e ∈ active X R, (net V).mass e

def badness (P : Plan) (X : Frame V) (q : Labels V) (c : ℝ) (e : Rises V) :=
  1 - anchorMass X P.R / mass P X +
    2 * (missed P.K (q e - c) + deficit P.R P.K X q c / mass P X)

theorem anchorMass_nn (X : Frame V) (R : ℕ) : 0 ≤ anchorMass X R :=
  sum_nonneg fun _ _ => mass_nn _

theorem deficit_nn (hK : 0 < P.K) (X : Frame V) (q : Labels V) (c : ℝ) :
    0 ≤ deficit P.R P.K X q c :=
  sum_nonneg fun _ _ => mul_nonneg (mass_nn _) (missed_nn hK _)

theorem deficit_le (P : Plan) (X : Frame V) (q : Labels V) (c : ℝ) :
    deficit P.R P.K X q c ≤ anchorMass X P.R :=
  sum_le_sum fun e _ => mul_le_of_le_one_right (mass_nn e) (min_le_left ..)

theorem shrink_nn (P : Plan) (X : Frame V) : 0 ≤ 1 - anchorMass X P.R / mass P X :=
  sub_nonneg.mpr ((div_le_one (mass_pos P X)).mpr (mass_sum ..))

theorem badness_nn (hK : 0 < P.K) (X : Frame V) (q : Labels V) (c : ℝ) (e : Rises V) :
    0 ≤ badness P X q c e :=
  add_nonneg (shrink_nn ..) (mul_nonneg (by norm_num) (add_nonneg (missed_nn hK _)
    (div_nonneg (deficit_nn hK ..) (mass_pos ..).le)))

theorem badness_le (P : Plan) (X : Frame V) (q : Labels V) (c : ℝ) (e : Rises V) :
    badness P X q c e ≤ 5 := by
  have h₁ : 0 ≤ anchorMass X P.R / mass P X :=
    div_nonneg (anchorMass_nn ..) (mass_pos ..).le
  have h₂ : deficit P.R P.K X q c / mass P X ≤ 1 :=
    (div_le_one (mass_pos ..)).mpr ((deficit_le ..).trans (mass_sum ..))
  have h₃ : missed P.K (q e - c) ≤ 1 := min_le_left ..
  unfold badness
  linarith only [h₁,h₂,h₃]

theorem shrink_mass (P : Plan) (X : Frame V) :
    anchorMass X P.R * (1 - anchorMass X P.R / mass P X) ≤ P.m := by
  apply (mul_le_mul_of_nonneg_right (mass_sum P X) (shrink_nn P X)).trans
  rw [mul_sub,mul_one,mul_div_cancel₀ _ (mass_pos P X).ne']
  exact sub_le_iff_le_add.mpr (max_le (le_add_of_nonneg_right (anchorMass_nn ..))
    (le_add_of_nonneg_left P.pos.le))

theorem badness_mass (hK : 0 < P.K) (X : Frame V) (q : Labels V) (c : ℝ) :
    (∑ e ∈ active X P.R, (net V).mass e * badness P X q c e) ≤
      P.m + 4 * deficit P.R P.K X q c := by
  have hd := mul_le_mul_of_nonneg_right (mass_sum P X)
    (div_nonneg (deficit_nn hK X q c) (mass_pos P X).le)
  rw [mul_div_cancel₀ _ (mass_pos P X).ne'] at hd
  have hh (e : Rises V) := show (net V).mass e * badness P X q c e =
      (net V).mass e * (1 - anchorMass X P.R / mass P X) +
      2 * ((net V).mass e * missed P.K (q e - c) +
        (net V).mass e * (deficit P.R P.K X q c / mass P X)) by
    unfold badness
    ring
  simp only [hh,sum_add_distrib,← mul_sum,← sum_mul]
  exact (add_le_add (shrink_mass P X)
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl hd) (by norm_num))).trans_eq (by
      unfold deficit
      ring)

theorem badness_square (hK : 0 < P.K) (X : Frame V) (q : Labels V) (c : ℝ) :
    (∑ e ∈ active X P.R, (net V).mass e * badness P X q c e ^ 2) ≤
      5 * (P.m + 4 * deficit P.R P.K X q c) := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (badness_mass hK X q c) (by norm_num))
  rw [mul_sum]
  apply sum_le_sum
  intro e _
  rw [sq,mul_left_comm (5:ℝ)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (badness_le ..)
    (badness_nn hK ..)) (mass_nn _)

end AlternatingHeight.Point.Cell.Sublinear
