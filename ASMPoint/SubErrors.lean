module

public import ASMPoint.SubProject

/-! Uniform estimates on the projected error and on the second moment of the anchor mass at each offset. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ASM.Paper.Surface Finset
open scoped Topology Classical BigOperators
namespace AlternatingHeight.Point.Cell.Sublinear
open Heat Contour Moves Embed SmoothGrid Green

variable {W : Background} {ω : Ultrafilter ℕ} {z : Plane} {k : ℕ}
  {α : Fin k → Weights} {Q : Fin k → Field W}

theorem cluster_pile (hc : Cluster ω z α Q) (j m : ℕ) :
    ∃ B > (0:ℝ), ∀ t : Lattice, ∀ D : ℕ, ∀ᶠ n in atTop,
      (mixture W α D n).law (fun X => pile X t j ^ m) ≤ B := by
  cases isEmpty_or_nonempty (Fin k) with
  | inl h =>
    refine ⟨1,one_pos,fun t D => Eventually.of_forall fun n => ?_⟩
    rw [law_at]
    simp [sigma]
  | inr h =>
    exact pile_bound (hc (Classical.choice h)).weight.wet (fun i => (hc i).weight) W j m

theorem raw_bound (hω : (ω : Filter ℕ) ≤ atTop) (hc : Cluster ω z α Q) :
    ∃ H > (0:ℝ), ∀ t : Lattice, ∀ D : ℕ, ∀ᶠ n in (ω : Filter ℕ),
      (mixture W α D n).law (rawMismatch α Q t n) ≤ H := by
  obtain ⟨B,hB,hb⟩ := cluster_pile hc 6 1
  choose C hp he using fun i => (hc i).modest.energy
  refine ⟨B + ∑ i, 128 * C i,add_pos_of_pos_of_nonneg hB
    (sum_nonneg fun i _ => mul_nonneg (by norm_num) (hp i).le),fun t D => ?_⟩
  filter_upwards [(hb t D).filter_mono hω,eventually_all.mpr he] with n hn hu
  simp only [pow_one] at hn
  apply (raw_law α Q t D n).trans
  refine add_le_add hn (sum_le_sum fun i _ => ?_)
  rw [div_le_iff₀ (by positivity),mul_assoc]
  exact mul_le_mul_of_nonneg_left (hu i) (by norm_num)

theorem projected_bound (hω : (ω : Filter ℕ) ≤ atTop) (hc : Cluster ω z α Q) :
    ∃ H > (0:ℝ), ∀ D r R : ℕ, r ≤ D → 2*R ≤ r → ∀ᶠ n in (ω : Filter ℕ),
      (mixture W α D n).law (projectedError α Q D r R n) ≤ area R * H := by
  obtain ⟨H,hH,h⟩ := raw_bound hω hc
  refine ⟨H,hH,fun D r R hr hR => ?_⟩
  filter_upwards [((Sweep.square 0 R).eventually_all).mpr fun t _ => h t D] with n hn
  apply (projected_law hr hR n).trans
  apply (sum_le_sum hn).trans_eq
  rw [sum_const,nsmul_eq_mul,area_eq]

end AlternatingHeight.Point.Cell.Sublinear
