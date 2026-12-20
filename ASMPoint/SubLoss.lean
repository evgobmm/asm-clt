module

public import ASMPoint.SubErrors
public import ASMPoint.SubTravel

/-! Separating clipping errors into the cost of reading each rise at its own root, and the displacement of the conditional descendant labels. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ASM.Paper.Surface Finset
open scoped Topology Classical BigOperators
namespace AlternatingHeight.Point.Cell.Sublinear
open Heat Contour Moves Embed SmoothGrid Green

variable {n R r D : ℕ} {V : ASM n} {X : Frame V} {K η : ℝ}

def missed (K d : ℝ) := min 1 (|d| / K)

theorem missed_nn (hK : 0 < K) (d : ℝ) : 0 ≤ missed K d :=
  le_min zero_le_one (div_nonneg (abs_nonneg _) hK.le)

theorem missed_split (hK : 0 < K) (x y u : ℝ) :
    missed K (x-y) ≤ K⁻¹ * |x-u| + missed K (u-y) := by
  unfold missed
  rw [inv_mul_eq_div]
  rcases le_total 1 (|u-y| / K) with hu|hu
  · rw [min_eq_left hu]
    exact (min_le_left ..).trans (le_add_of_nonneg_left (by positivity))
  rw [min_eq_right hu,← add_div]
  exact (min_le_right ..).trans (div_le_div_of_nonneg_right (abs_sub_le ..) hK.le)

theorem missed_pile {m : ℝ} (hm : 0 ≤ m) (hK : 0 < K) (hη : 0 < η) (d : ℝ) :
    m * missed K d ≤ η*m^2 + η⁻¹*K⁻¹ * |d| := by
  by_cases h : m ≤ η⁻¹
  · refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
    rw [mul_assoc]
    refine mul_le_mul h ?_ (missed_nn hK _) (by positivity)
    rw [inv_mul_eq_div]
    exact min_le_right ..
  refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
  have hv : 1 ≤ η*m := by
    have hh := mul_le_mul_of_nonneg_left (lt_of_not_ge h).le hη.le
    rwa [mul_inv_cancel₀ hη.ne'] at hh
  exact (mul_le_mul_of_nonneg_left ((min_le_left ..).trans hv) hm).trans_eq (by ring)

def deficit (R : ℕ) (K : ℝ) (X : Frame V) (H : Labels V) (a : ℝ) :=
  ∑ e ∈ active X R, (net V).mass e * missed K (H e - a)

theorem split_deficit (hK : 0 < K) (hη : 0 < η) (X : Frame V) (R : ℕ)
    (H : Labels V) (G : Lattice → ℝ) (a : ℝ) :
    deficit R K X H a ≤ K⁻¹ * mismatch R G H X +
      ∑ t ∈ Sweep.square 0 R, (η * pile X t 0 ^ 2 + η⁻¹*K⁻¹ * |G t - a|) := by
  let f := fun t (e : Rises V) => (net V).mass e * missed K (G t - a)
  refine le_trans (b:=K⁻¹ * mismatch R G H X +
    ∑ e ∈ active X R, f (root e - X.1) e) ?_ ?_
  · rw [deficit,mismatch,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro e _
    unfold f
    rw [mul_left_comm K⁻¹,← mul_add]
    exact mul_le_mul_of_nonneg_left (missed_split hK ..) (mass_nn _)
  apply add_le_add le_rfl
  apply (cover_active X R f (fun _ e => mul_nonneg (mass_nn e) (missed_nn hK _))).trans
  apply sum_le_sum
  intro t _
  have hh := missed_pile (pile_nn X t 0) hK hη (G t - a)
  simpa only [pile,pow_zero,mul_one,f,← sum_mul] using hh

variable {W : Background} {k : ℕ}

def shortfall (α : Fin k → Weights) (Q : Fin k → Field W) (D r R : ℕ) (K : ℝ) : Obs W :=
  fun n X => deficit R K X ((mixture W α D n).project r (joint α Q n) X)
    ((mixture W α D n).conditional r X (datum α Q n))

theorem shortfall_bound (hK : 0 < K) (hη : 0 < η) (α : Fin k → Weights)
    (Q : Fin k → Field W) (D r R n : ℕ) :
    (mixture W α D n).law (shortfall α Q D r R K n) ≤
      K⁻¹ * (mixture W α D n).law (projectedError α Q D r R n) +
      ∑ t ∈ Sweep.square 0 R,
        (η * (mixture W α D n).law (fun X => pile X t 0 ^ 2) +
          η⁻¹*K⁻¹ * (mixture W α D n).law (fun X =>
            |(mixture W α D n).conditional r X (offsetRead α Q t n)|)) := by
  let A := mixture W α D n
  have h X := split_deficit hK hη X R (A.project r (joint α Q n) X)
    (fun t => A.conditional r X (moved α Q t n)) (A.conditional r X (datum α Q n))
  refine (Ensemble.law_le (A:=A) fun X _ => h X).trans_eq ?_
  have eq (t : Lattice) : offsetRead α Q t n = fun X => moved α Q t n X - datum α Q n X := rfl
  simp only [Ensemble.law_add,Ensemble.law_mul,law_exchange,eq,Ensemble.conditional_sub]
  rfl

end AlternatingHeight.Point.Cell.Sublinear
