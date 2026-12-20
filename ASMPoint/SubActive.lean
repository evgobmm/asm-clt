module

public import ASMPoint.SubBadness
public import ASMPoint.SubLinkRow

/-! The anchor mass and all row sums pay only the area of the active square. No lower bound on the unregularized mass is needed. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ASM.Paper.Surface Finset
open scoped Topology Classical BigOperators
namespace AlternatingHeight.Point.Cell.Sublinear
open Heat Contour Moves Embed SmoothGrid Green

variable {n k : ℕ} {V : ASM n} {W : Background} {ω : Ultrafilter ℕ} {z : Plane}
  {α : Fin k → Weights} {Q : Fin k → Field W} {P : Plan}

theorem anchor_cover (X : Frame V) (R : ℕ) :
    anchorMass X R ≤ ∑ t ∈ Sweep.square 0 R, pile X t 0 := by
  simpa only [anchorMass,pile,pow_zero,mul_one] using
    cover_active X R (fun _ e => (net V).mass e) (fun _ e => mass_nn _)

theorem anchor_bound (hω : (ω : Filter ℕ) ≤ atTop) (hc : Cluster ω z α Q) :
    ∃ B > (0:ℝ), ∀ D R : ℕ, ∀ᶠ n in (ω : Filter ℕ),
      (mixture W α D n).law (fun X => anchorMass X R) ≤ area R * B := by
  obtain ⟨B,hB,hh⟩ := cluster_pile hc 0 1
  refine ⟨B,hB,fun D R => ?_⟩
  filter_upwards [(Sweep.square 0 R).eventually_all.mpr fun t _ =>
    (hh t D).filter_mono hω] with n hn
  simp only [pow_one] at hn
  apply (Ensemble.law_le (A:=mixture W α D n) fun X _ => anchor_cover X R).trans
  rw [law_exchange]
  apply (sum_le_sum hn).trans_eq
  rw [sum_const,nsmul_eq_mul,area_eq]

theorem sampling_bound (hω : (ω : Filter ℕ) ≤ atTop) (hc : Cluster ω z α Q) :
    ∃ B > (0:ℝ), ∀ D : ℕ, ∀ᶠ n in (ω : Filter ℕ), (mixture W α D n).law (fun _ => 1) ≤ B := by
  obtain ⟨B,hB,hb⟩ := active_bound (fun i => (hc i).weight)
  refine ⟨B,hB,fun D => ?_⟩
  filter_upwards [hb.filter_mono hω] with n hn
  rw [law_at]
  simp only [Fintype.expect_const,mul_one]
  exact (sum_le_sum_of_subset_of_nonneg
    (show (mixture W α D n).sites ⊆ sites n from fun _ hp => (mem_mixture.mp hp).1)
    (fun _ _ _ => sigma_nn ..)).trans hn

theorem row_estimate (L R : ℕ) (X : Frame V) (d : Labels V) (hd : ∀ e, 0 ≤ d e) :
    (∑ e ∈ active X R, ∑ f, capacity L e f * d e) ≤
      rowSize L * ∑ e ∈ active X R, (net V).mass e * d e := by
  rw [mul_sum]
  apply sum_le_sum
  intro e _
  rw [← sum_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((capacity_row L e).trans
    (le_mul_of_one_le_right (rowSize_pos L).le (mass_one e))) (hd e)

theorem rows_total (L R : ℕ) (X : Frame V) :
    (∑ e ∈ active X R, ∑ f, capacity L e f) ≤ rowSize L * anchorMass X R := by
  simpa only [anchorMass,mul_one] using row_estimate L R X (fun _ => 1) (fun _ => zero_le_one)

theorem bad_rows (hK : 0 < P.K) (L : ℕ) (X : Frame V) (q : Labels V) (c : ℝ) :
    (∑ e ∈ active X P.R, ∑ f, capacity L e f * badness P X q c e ^ 2) ≤
      rowSize L * (5 * (P.m + 4 * deficit P.R P.K X q c)) :=
  (row_estimate L P.R X (fun e => badness P X q c e ^ 2) (fun _ => sq_nonneg _)).trans
    (mul_le_mul_of_nonneg_left (badness_square hK X q c) (rowSize_pos _).le)

end AlternatingHeight.Point.Cell.Sublinear
