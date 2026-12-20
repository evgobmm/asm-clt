module

public import ASMPoint.SubPairProjection
public import ASMPoint.SubActive
public import ASMPoint.SubStopError

/-! At a fixed center the loss in the pairing separates into four terms. These account for long increments, lost mass in the anchor average, the size of the active set, and the change of the lower state at the second endpoint. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ASM.Paper.Surface Finset
open scoped Topology Classical BigOperators
namespace AlternatingHeight.Point.Cell.Sublinear
open Heat Contour Moves Embed SmoothGrid Green

variable {n L r : ℕ} {V : ASM n} {P : Plan} {A : Ensemble V} {X : Frame V}
  {H : Data V} {e f : Rises V} {b : Labels V} {h : Lattice} {C η : ℝ}

def endpointLoss (L : ℕ) (P : Plan) (A : Ensemble V) (r : ℕ) (H : Data V) (X : Frame V) :=
  ∑ e ∈ active X P.R, ∑ f, capacity L e f *
    (centerData P A r H X f - primitive P A r H X f)^2

theorem first_endpoint (he : e ∈ active X P.R) (A : Ensemble V) (r : ℕ) (H : Data V) :
    centerData P A r H X e = primitive P A r H X e := by
  rw [centerData,show (X.1,e.lo) = X from Prod.ext rfl (mem_active.mp he).1]

theorem endpoint_young (hη : 0 < η) (t : ℝ) : |t| ≤ η + η⁻¹ * t^2 := by
  simpa only [one_mul,one_pow,inv_mul_eq_div] using scalar_product 1 t hη

theorem increment_bound (hK : 0 < P.K) (hη : 0 < η) (he : e ∈ active X P.R)
    (A : Ensemble V) (r : ℕ) (H : Data V) (c : ℝ) (f : Rises V) :
    let q := A.project r H X
    let d := centerData P A r H X
    |d e - d f - (q e - q f)| ≤
      ((η + 2*P.K⁻¹) * (q e - q f)^2 + η⁻¹ * badness P X q c e ^ 2) +
      (η + η⁻¹ * (d f - primitive P A r H X f)^2) := by
  intro q d
  have h₁ : d e = primitive P A r H X e := first_endpoint he A r H
  have h₂ : d e - d f - (q e - q f) =
      (primitive P A r H X e - primitive P A r H X f - (q e - q f)) -
      (d f - primitive P A r H X f) := by rw [h₁]; ring
  rw [h₂]
  exact (abs_sub ..).trans (add_le_add (label_young hK hη X q c e f)
    (endpoint_young hη _))

theorem link_factor (hb : ∀ e f, FitsPair L e f → |testDiff h b e f| ≤ C)
    (e f : Rises V) : |finiteLink L h b e f| ≤ C * capacity L e f := by
  rw [link_formula,abs_mul,abs_of_nonneg (capacity_nn ..),mul_comm C]
  by_cases hf : FitsPair L e f
  · exact mul_le_mul_of_nonneg_left (hb e f hf) (capacity_nn ..)
  rw [capacity_zero hf,zero_mul,zero_mul]

theorem weighted_increment (hK : 0 < P.K) (hη : 0 < η) (hC : 0 < C)
    (hb : ∀ e f, FitsPair L e f → |testDiff h b e f| ≤ C) (he : e ∈ active X P.R)
    (A : Ensemble V) (r : ℕ) (H : Data V) (c : ℝ) (f : Rises V) :
    let q := A.project r H X
    let d := centerData P A r H X
    |(d e - d f) * finiteLink L h b e f - (q e - q f) * finiteLink L h b e f| ≤
      C * (((η + 2*P.K⁻¹) * (capacity L e f * (q e - q f)^2) +
        η⁻¹ * (capacity L e f * badness P X q c e ^ 2)) +
        (η * capacity L e f + η⁻¹ * (capacity L e f * (d f - primitive P A r H X f)^2))) := by
  intro q d
  rw [← sub_mul,abs_mul,mul_comm]
  apply (mul_le_mul_of_nonneg_right (link_factor hb e f) (abs_nonneg _)).trans
  exact (mul_le_mul_of_nonneg_left (increment_bound hK hη he A r H c f)
    (mul_nonneg hC.le (capacity_nn ..))).trans_eq (by dsimp only [d,q]; ring)

theorem total_error (hK : 0 < P.K) (hη : 0 < η) (hC : 0 < C)
    (hb : ∀ e f, FitsPair L e f → |testDiff h b e f| ≤ C)
    (A : Ensemble V) (r : ℕ) (H : Data V) (X : Frame V) (c : ℝ) :
    let q := A.project r H X
    let d := centerData P A r H X
    let F := pairingKernel L h b
    |totalOver P.R F X d - totalOver P.R F X q| ≤
      C * (((η + 2*P.K⁻¹) * localEnergy L P.R X q +
        η⁻¹ * (rowSize L * (5 * (P.m + 4 * deficit P.R P.K X q c)))) +
        (η * (rowSize L * anchorMass X P.R) + η⁻¹ * endpointLoss L P A r H X)) := by
  intro q d F
  apply le_trans _ (mul_le_mul_of_nonneg_left (add_le_add
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (bad_rows hK L X q c) (by positivity)))
    (add_le_add (mul_le_mul_of_nonneg_left (rows_total L P.R X) hη.le) le_rfl)) hC.le)
  simp only [localEnergy,totalOver,energyKernel,endpointLoss,mul_sum,← sum_add_distrib,
    ← sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  apply sum_le_sum
  intro e he
  exact (abs_sum_le_sum_abs ..).trans (sum_le_sum fun f _ =>
    weighted_increment hK hη hC hb he A r H c f)

end AlternatingHeight.Point.Cell.Sublinear
