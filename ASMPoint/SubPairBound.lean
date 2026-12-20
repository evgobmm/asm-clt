module

public import ASMPoint.SubPairLoss

/-! Integrating the error at fixed center and scaling by area gives a bound uniform in the conditioning radius. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ASM.Paper.Surface Finset
open scoped Topology Classical BigOperators
namespace AlternatingHeight.Point.Cell.Sublinear
open Heat Contour Moves Embed SmoothGrid Green

variable {n L r : ℕ} {V : ASM n} {P : Plan} {A : Ensemble V}
  {H : Data V} {b : Labels V} {h : Lattice} {C η : ℝ}

theorem law_triangle (A : Ensemble V) (f : Frame V → ℝ) :
    |A.law f| ≤ A.law (fun X => |f X|) := by
  apply (abs_sum_le_sum_abs ..).trans_eq
  exact sum_congr rfl fun X hx => by rw [abs_mul,abs_of_pos (Ensemble.weight_pos hx)]

theorem center_error (hK : 0 < P.K) (hη : 0 < η) (hC : 0 < C)
    (hb : ∀ e f, FitsPair L e f → |testDiff h b e f| ≤ C)
    (A : Ensemble V) (r : ℕ) (H : Data V) (c : Frame V → ℝ) :
    |centerPair L P.R h b A (centerData P A r H) - centerPair L P.R h b A (A.project r H)| ≤
      C * (((η + 2*P.K⁻¹) * A.law (fun X => localEnergy L P.R X (A.project r H X)) +
        η⁻¹ * (rowSize L * (5 * (A.law (fun _ => 1) * P.m +
          4 * A.law (fun X => deficit P.R P.K X (A.project r H X) (c X)))))) +
        (η * (rowSize L * A.law (fun X => anchorMass X P.R)) +
          η⁻¹ * A.law (endpointLoss L P A r H))) / area P.R := by
  rw [centerPair,centerPair,← sub_div,abs_div,abs_of_pos (area_pos P.R),← Ensemble.law_sub]
  apply div_le_div_of_nonneg_right _ (area_pos _).le
  apply (law_triangle ..).trans
  apply (Ensemble.law_le (A:=A) fun X _ => total_error hK hη hC hb A r H X (c X)).trans_eq
  simp only [Ensemble.law_add,Ensemble.law_mul]
  rw [Ensemble.law_const A P.m]

def pairBudget (L : ℕ) (C E M S : ℝ) :=
  C * ((3 * E + rowSize L * (5 * (S + 4))) + (rowSize L * M + 1))

theorem pairBudget_pos {E M S : ℝ} (L : ℕ) (hC : 0 < C) (hE : 0 < E)
    (hM : 0 < M) (hS : 0 < S) : 0 < pairBudget L C E M S := by
  unfold pairBudget
  have := rowSize_pos L
  positivity

theorem absorb {E M S a k m e s u v t : ℝ} (hC : 0 < C) (hE : 0 < E) (hS : 0 < S)
    (ha : 0 < a) (hη : 0 < η) (hk : 0 ≤ k) (hm : 0 ≤ m) (hk' : k ≤ η) (hm' : m ≤ η^2*a)
    (he : e ≤ a*E) (hs : s ≤ S) (hu : u ≤ a*η^2) (hv : v ≤ a*M) (ht : t ≤ a*η^2) :
    C * (((η + 2*k)*e + η⁻¹ * (rowSize L * (5 * (s*m + 4*u)))) +
      (η * (rowSize L * v) + η⁻¹*t)) / a ≤ η * pairBudget L C E M S := by
  have hr := rowSize_pos L
  apply le_trans (b:=C * (((η + 2*η)*(a*E) +
    η⁻¹ * (rowSize L * (5 * (S*(η^2*a) + 4*(a*η^2))))) +
    (η * (rowSize L * (a*M)) + η⁻¹*(a*η^2))) / a)
  · have h₁ : (η + 2*k)*e ≤ (η + 2*η)*(a*E) := by
      exact (mul_le_mul_of_nonneg_left he (by positivity)).trans
        (mul_le_mul_of_nonneg_right (by linarith only [hk']) (by positivity))
    have h₂ := mul_le_mul hs hm' hm hS.le
    apply div_le_div_of_nonneg_right _ ha.le
    apply mul_le_mul_of_nonneg_left _ hC.le
    refine add_le_add (add_le_add h₁ ?_) (add_le_add ?_ ?_)
    · apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply mul_le_mul_of_nonneg_left _ hr.le
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact add_le_add h₂ (mul_le_mul_of_nonneg_left hu (by norm_num))
    · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv hr.le) hη.le
    · exact mul_le_mul_of_nonneg_left ht (by positivity)
  unfold pairBudget
  exact le_of_eq (by field_simp; ring)

theorem center_small {E M S : ℝ} (hC : 0 < C) (hE : 0 < E) (hS : 0 < S) (hη : 0 < η)
    (hK : 0 < P.K) (hk : P.K⁻¹ ≤ η) (hm : P.m ≤ η^2 * area P.R)
    (hb : ∀ e f, FitsPair L e f → |testDiff h b e f| ≤ C) (c : Frame V → ℝ)
    (he : A.law (fun X => localEnergy L P.R X (A.project r H X)) ≤ area P.R * E)
    (hs : A.law (fun _ => 1) ≤ S)
    (hu : A.law (fun X => deficit P.R P.K X (A.project r H X) (c X)) ≤ area P.R * η^2)
    (hv : A.law (fun X => anchorMass X P.R) ≤ area P.R * M)
    (ht : A.law (endpointLoss L P A r H) ≤ area P.R * η^2) :
    |centerPair L P.R h b A (centerData P A r H) - centerPair L P.R h b A (A.project r H)| ≤
      η * pairBudget L C E M S :=
  (center_error hK hη hC hb A r H c).trans
    (absorb hC hE hS (area_pos _) hη (by positivity) P.pos.le hk hm he hs hu hv ht)

end AlternatingHeight.Point.Cell.Sublinear
