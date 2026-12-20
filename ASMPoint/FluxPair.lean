module

public import ASMPoint.FluxEnergy

/-! Bilinear comparison on the finite graph. The factor of two counts each
unoriented link once. Killing is charged separately. -/

@[expose] public section
noncomputable section

open Filter ASM.Paper.Surface Finset
open scoped Topology Classical BigOperators
namespace AlternatingHeight.Point.Cell.Taylor
open Heat Contour Moves Green

variable {n : ℕ} {W : ASM n} {C : ℝ}

theorem divided_square {s x y z : ℝ} (h : x^2 ≤ y*z) :
    (x/s)^2 ≤ y/s * (z/s) := by
  rw [div_pow,div_mul_div_comm,← sq]
  exact div_le_div_of_nonneg_right h (sq_nonneg _)

theorem graph_bounds {q : Labels W} (h : marked W q ≤ C * Fintype.card (States W)) :
    (∑ e, ∑ g, bond e g * (q e - q g)^2) / Fintype.card (States W) ≤ 2*C ∧
    (∑ e, kill e * q e^2) / Fintype.card (States W) ≤ C := by
  have hh : 0 ≤ ∑ e, kill e * q e^2 :=
    sum_nonneg fun _ _ => mul_nonneg (kill_nn _) (sq_nonneg _)
  have hk : 0 ≤ ∑ e, ∑ g, bond e g * (q e - q g)^2 :=
    sum_nonneg fun _ _ => expense_nn q _
  change (net W).form _ _ q ≤ _ at h
  rw [Network.form_dirichlet] at h
  change (∑ e, ∑ g, bond e g * (q e - q g)^2)/2 + (∑ e, kill e * q e^2) ≤ _ at h
  constructor <;> apply (div_le_iff₀ (by positivity)).mpr
  · linarith only [h,hh]
  · linarith only [h,hk]

def cross (q : Labels W) (f a b : Weights) :=
  (∑ e, ∑ g, bond e g * residue f a b e g * (q e-q g)) / Fintype.card (States W)

def boundary (q : Labels W) (f : Weights) :=
  (∑ e, kill e * f n (root e) * q e) / Fintype.card (States W)

theorem cross_sq {q : Labels W} (h : marked W q ≤ C * Fintype.card (States W))
    (f a b : Weights) :
    cross q f a b ^ 2 ≤ loss W f a b * (2*C) := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (graph_bounds h).1 (loss_nn ..))
  apply divided_square
  apply sum_sq_le_sum_mul_sum_of_sq_le_mul
  · exact fun _ _ => sum_nonneg fun _ _ => mul_nonneg (bond_nn ..) (sq_nonneg _)
  · exact fun _ _ => expense_nn q _
  intro e _
  exact sum_sq_le_sum_mul_sum_of_sq_le_mul _
    (fun _ _ => mul_nonneg (bond_nn ..) (sq_nonneg _))
    (fun _ _ => mul_nonneg (bond_nn ..) (sq_nonneg _))
    (fun _ _ => le_of_eq (by ring))

theorem boundary_sq {q : Labels W} (h : marked W q ≤ C * Fintype.card (States W))
    (f : Weights) :
    boundary q f ^ 2 ≤ wall W f * C := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (graph_bounds h).2 (wall_nn ..))
  apply divided_square
  exact sum_sq_le_sum_mul_sum_of_sq_le_mul _
    (fun _ _ => mul_nonneg (kill_nn _) (sq_nonneg _))
    (fun _ _ => mul_nonneg (kill_nn _) (sq_nonneg _))
    (fun _ _ => le_of_eq (by ring))

theorem paired_sq {q : Labels W} (h : marked W q ≤ C * Fintype.card (States W))
    (f a b : Weights) :
    (boundary q f - cross q f a b / 2)^2 ≤ 2 * (wall W f + loss W f a b) * C := by
  have hb := boundary_sq h f
  have hc := cross_sq h f a b
  linarith only [hb,hc,sq_nonneg (boundary q f + cross q f a b / 2),sq_nonneg (cross q f a b)]

theorem edge_identity (q : Labels W) (f a b : Weights) (e g : Rises W) :
    bond e g * (f n (root e) - f n (root g)) * (q e - q g) =
      a n (root e) * bond e g * (q e-q g) * (co ex (root e) - co ex (root g)) +
      b n (root e) * bond e g * (q e-q g) * (co ey (root e) - co ey (root g)) -
      bond e g * residue f a b e g * (q e-q g) := by
  simp only [co,ex,ey,residue,rem,error,inc,add_sub_cancel,Prod.fst_sub,Prod.snd_sub,
    Int.cast_sub,Int.cast_one,Int.cast_zero,one_mul,zero_mul,zero_add,add_zero]
  ring

theorem graph_identity {B : Background} (Q : Field B) (f a b : Weights) (n : ℕ) :
    interaction (Q n) (fun e => f n (root e)) - (flux a Q ex n + flux b Q ey n) =
      boundary (Q n) f - cross (Q n) f a b / 2 := by
  rw [interaction,Network.pairing_dirichlet]
  change ((∑ e, ∑ g, bond e g * (f n (root e) - f n (root g)) * (Q n e - Q n g)) / 2 +
    ∑ e, kill e * f n (root e) * Q n e) / Fintype.card (States (B n)) - _ = _
  simp only [edge_identity (Q n) f a b,sum_sub_distrib,
    sum_add_distrib,flux,boundary,cross]
  ring

end AlternatingHeight.Point.Cell.Taylor
