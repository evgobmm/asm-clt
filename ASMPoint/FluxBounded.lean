module

public import ASMPoint.FluxPair

/-! Multiplication of a slowly varying weight by a bounded edge function.
The errors from the variation of the weight and from killing are uniform
in that function. -/

@[expose] public section
noncomputable section

open Filter ASM.Paper.Surface Finset
open scoped Topology Classical BigOperators
namespace AlternatingHeight.Point.Cell.Taylor
open Heat Contour Moves Green

variable {n : ℕ} {W : ASM n} {C L : ℝ} {q b : Labels W}

theorem bounded_sq {v : ℝ} (h : |v| ≤ L) (k s t : ℝ) :
    (k*s*t*v)^2 ≤ k*s^2 * (k*t^2 * L^2) := by
  rw [mul_pow]
  have hv := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at hv
  exact (mul_le_mul_of_nonneg_left hv (sq_nonneg (k*s*t))).trans_eq (by ring)

def changeCost (q b : Labels W) (a : Weights) :=
  (∑ e, ∑ g, bond e g * residue a 0 0 e g * (q e-q g) * b g) / Fintype.card (States W)

def borderCost (q b : Labels W) (a : Weights) :=
  (∑ e, kill e * a n (root e) * q e * b e) / Fintype.card (States W)

theorem change_sq (h : marked W q ≤ C * Fintype.card (States W))
    (hb : ∀ e, |b e| ≤ L) (a : Weights) :
    changeCost q b a ^ 2 ≤ loss W a 0 0 * (2*C * L^2) := by
  have he := mul_le_mul_of_nonneg_right (graph_bounds h).1 (sq_nonneg L)
  simp only [div_mul_eq_mul_div,sum_mul] at he
  apply le_trans _ (mul_le_mul_of_nonneg_left he (loss_nn ..))
  apply divided_square
  apply sum_sq_le_sum_mul_sum_of_sq_le_mul
  · exact fun _ _ => sum_nonneg fun _ _ => mul_nonneg (bond_nn ..) (sq_nonneg _)
  · exact fun _ _ => sum_nonneg fun _ _ =>
      mul_nonneg (mul_nonneg (bond_nn ..) (sq_nonneg _)) (sq_nonneg _)
  intro e _
  exact sum_sq_le_sum_mul_sum_of_sq_le_mul _
    (fun _ _ => mul_nonneg (bond_nn ..) (sq_nonneg _))
    (fun _ _ => mul_nonneg (mul_nonneg (bond_nn ..) (sq_nonneg _)) (sq_nonneg _))
    (fun g _ => bounded_sq (hb g) _ _ _)

theorem border_sq (h : marked W q ≤ C * Fintype.card (States W))
    (hb : ∀ e, |b e| ≤ L) (a : Weights) :
    borderCost q b a ^ 2 ≤ wall W a * (C * L^2) := by
  have he := mul_le_mul_of_nonneg_right (graph_bounds h).2 (sq_nonneg L)
  simp only [div_mul_eq_mul_div,sum_mul] at he
  apply le_trans _ (mul_le_mul_of_nonneg_left he (wall_nn ..))
  apply divided_square
  exact sum_sq_le_sum_mul_sum_of_sq_le_mul _
    (fun _ _ => mul_nonneg (kill_nn _) (sq_nonneg _))
    (fun _ _ => mul_nonneg (mul_nonneg (kill_nn _) (sq_nonneg _)) (sq_nonneg _))
    (fun e _ => bounded_sq (hb e) _ _ _)

def edgePart (q b : Labels W) (a : Weights) :=
  (∑ e, ∑ g, a n (root e)*bond e g*(q e-q g)*(b e-b g)) / Fintype.card (States W)

theorem product_identity (q b : Labels W) (a : Weights) :
    2 * interaction q (fun e => a n (root e) * b e) - edgePart q b a =
      2 * borderCost q b a - changeCost q b a := by
  have he (e g : Rises W) :
      bond e g * (a n (root e) * b e - a n (root g) * b g) * (q e-q g) =
      a n (root e)*bond e g*(q e-q g)*(b e-b g) -
      bond e g * residue a 0 0 e g * (q e-q g) * b g := by
    simp only [residue,rem,error,inc,add_sub_cancel,Pi.zero_apply,zero_mul,sub_zero]
    ring
  have hk (e : Rises W) : kill e * (a n (root e)*b e) * q e =
      kill e * a n (root e) * q e * b e := by ring
  rw [interaction,Network.pairing_dirichlet]
  change 2 * (((∑ e, ∑ g, bond e g * (a n (root e)*b e - a n (root g)*b g) * (q e-q g)) / 2 +
    ∑ e, kill e * (a n (root e)*b e) * q e) / Fintype.card (States W)) - _ = _
  simp only [he,hk,sum_sub_distrib,edgePart,borderCost,changeCost]
  ring

theorem product_sq (h : marked W q ≤ C * Fintype.card (States W))
    (hb : ∀ e, |b e| ≤ L) (a : Weights) :
    (2 * interaction q (fun e => a n (root e) * b e) - edgePart q b a)^2 ≤
      8 * (wall W a + loss W a 0 0) * C * L^2 := by
  rw [product_identity]
  linarith only [border_sq h hb a,change_sq h hb a,sq_nonneg (changeCost q b a),
    sq_nonneg (2*borderCost q b a + changeCost q b a)]

end AlternatingHeight.Point.Cell.Taylor
