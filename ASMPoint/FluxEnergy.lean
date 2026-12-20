module

public import ASMPoint.FluxRange
public import ASMPoint.FluxWall

/-! The link square sum of the test error tends to zero. When the first
root is outside the test support, use the second root and reverse the link. -/

@[expose] public section
noncomputable section

open Filter ASM.Paper.Surface Finset
open scoped Topology Classical BigOperators
namespace AlternatingHeight.Point.Cell.Taylor
open Heat Contour Moves Green

variable {n A : ℕ} {W : ASM n} {e g : Rises W} {C c : ℝ}
    {z : Plane} {f a b : Weights}

def portion (f a b : Weights) (e g : Rises W) :=
  if live f a b n (root e) then cost f a b e g else 0

theorem portion_nn (f a b : Weights) (e g : Rises W) : 0 ≤ portion f a b e g :=
  ite_nonneg (cost_nn ..) le_rfl

theorem outside (he : ¬ live f a b n (root e)) (hg : ¬ live f a b n (root g)) :
    residue f a b e g = 0 := by
  simp only [live,not_or,not_not] at he hg
  simp [residue,rem,error,inc,add_sub_cancel,he.1,hg.1,he.2.1,he.2.2]

theorem cover (f a b : Weights) (e g : Rises W) :
    bond e g * residue f a b e g ^ 2 ≤ portion f a b e g + portion f a b g e := by
  have hh : bond e g * residue f a b e g ^ 2 ≤ cost f a b e g :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) (bond_nn ..)
  by_cases he : live f a b n (root e)
  · apply le_add_of_le_of_nonneg _ (portion_nn ..)
    rwa [portion,ite_eq_left he]
  by_cases hg : live f a b n (root g)
  · apply le_add_of_nonneg_of_le (portion_nn ..)
    rwa [portion,ite_eq_left hg,cost,bond_swap g e,add_comm]
  rw [outside he hg,zero_pow (by decide : 2 ≠ 0),mul_zero]
  exact add_nonneg (portion_nn ..) (portion_nn ..)

theorem portion_bound (hA : 0 < A) (hC : 0 < C)
    (ht : ∀ p, live f a b n p → Edge.RunTail (sites n) W p A C c) :
    (∑ e : Rises W, ∑ g, portion f a b e g) / Fintype.card (States W) ≤
    Edge.budgetCost A (12+48) C c * ∑ p ∈ sites n, rowBound f a b n p := by
  refine root_budget hA hC.le ht
    (fun p => mul_nonneg (by norm_num) (envelope_nn ..)) ?_
  intro e
  by_cases he : live f a b n (root e)
  · simp only [portion,ite_eq_left he]
    exact row_le hA f a b e
  simp [portion,he]

def loss (W : ASM n) (f a b : Weights) :=
  (∑ e : Rises W, ∑ g, bond e g * residue f a b e g ^ 2) / Fintype.card (States W)

theorem loss_nn (W : ASM n) (f a b : Weights) : 0 ≤ loss W f a b :=
  div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    mul_nonneg (bond_nn ..) (sq_nonneg _)) (Nat.cast_nonneg _)

theorem loss_bound (hA : 0 < A) (hC : 0 < C)
    (ht : ∀ p, live f a b n p → Edge.RunTail (sites n) W p A C c) :
    loss W f a b ≤ 2*(Edge.budgetCost A (12+48) C c *
      ((512*3^6)*(∑ p ∈ sites n, envelope f a b n p))) := by
  have h := portion_bound hA hC ht
  apply (div_le_div_of_nonneg_right
    (sum_le_sum fun e _ => sum_le_sum fun g _ => cover f a b e g)
      (Nat.cast_nonneg (Fintype.card (States W)))).trans
  simp only [sum_add_distrib]
  rw [show (∑ e : Rises W, ∑ g, portion f a b g e) =
    (∑ e : Rises W, ∑ g, portion f a b e g) from sum_comm,add_div,two_mul]
  simp only [rowBound,← mul_sum] at h
  exact add_le_add h h

theorem Regular.loss_zero (h : Regular z f a b) (B : Background) :
    Tendsto (fun n => loss (B n) f a b) atTop (𝓝 0) := by
  obtain ⟨A,C,c,hA,hC,ht⟩ := h.runs B
  have hh := ((h.total.const_mul (512*3^6)).const_mul
    (Edge.budgetCost A (12+48) C c)).const_mul 2
  simp only [mul_zero] at hh
  exact squeeze_zero' (Eventually.of_forall fun _ => loss_nn ..)
    (ht.mono fun _ hn => loss_bound hA hC hn) hh

end AlternatingHeight.Point.Cell.Taylor
