module

public import ASMPoint.SubMark

/-! A rise is compared with the descendant label at its own root. Weighting by the sampling density cancels the denominator in the joint labels. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ASM.Paper.Surface Finset
open scoped Topology Classical BigOperators
namespace AlternatingHeight.Point.Cell.Sublinear
open Heat Contour Moves Embed SmoothGrid Green

variable {n k : ℕ} {W : Background} {α : Fin k → Weights} {Q : Fin k → Field W}
  {X : Frame (W n)} {e : Rises (W n)} {t : Lattice}

theorem scalar_product (a d : ℝ) {L : ℝ} (hl : 0 < L) :
    |a*d| ≤ a^2 * L + d^2 / L := by
  rw [abs_mul,← sq_abs a,← sq_abs d]
  apply le_of_mul_le_mul_right _ hl
  rw [add_mul,div_mul_cancel₀ _ hl.ne']
  linarith only [sq_nonneg (|a| * L-|d|),
    mul_nonneg (mul_nonneg (abs_nonneg a) (abs_nonneg d)) hl.le]

theorem root_cancel (hs : 0 < sigma α n X.1) (he : e ∈ atRoot X.2 (X.1+t))
    (Q : Fin k → Field W) :
    sigma α n X.1 * |joint α Q n X e - moved α Q t n X| =
      |∑ i, α i n X.1 * (Q i n e - Descend.label (Q i n) e.lo (root e))| := by
  obtain ⟨hl,hp⟩ := mem_atRoot.mp he
  rw [joint,moved,← sub_div,abs_div,abs_of_pos hs,mul_div_cancel₀ _ hs.ne',hl,hp]
  simp only [mul_sub,sum_sub_distrib]

theorem anchor_charge (hs : 0 < sigma α n X.1) (he : e ∈ atRoot X.2 (X.1+t))
    (Q : Fin k → Field W) :
    sigma α n X.1 * ((net (W n)).mass e * |joint α Q n X e - moved α Q t n X|) ≤
      sigma α n X.1 * ((net (W n)).mass e * (net (W n)).len e ^ 6) +
        ∑ i, charge (Q i n) e := by
  rw [mul_left_comm,root_cancel hs he]
  apply (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs ..) (mass_nn _)).trans
  rw [mul_sum,sigma,sum_mul,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  have hh := scalar_product (α i n X.1)
    (Q i n e - Descend.label (Q i n) e.lo (root e)) (pow_pos ((net (W n)).len_pos e) 6)
  exact (mul_le_mul_of_nonneg_left hh (mass_nn e)).trans_eq (by unfold charge; ring)

def rawMismatch (α : Fin k → Weights) (Q : Fin k → Field W) (t : Lattice) : Obs W :=
  fun n X => ∑ e ∈ atRoot X.2 (X.1+t), (net (W n)).mass e *
    |joint α Q n X e - moved α Q t n X|

theorem raw_point (hs : 0 < sigma α n X.1) (Q : Fin k → Field W) (t : Lattice) :
    sigma α n X.1 * rawMismatch α Q t n X ≤
      sigma α n X.1 * pile X t 6 + ∑ i, rootCharge (Q i n) t X := by
  rw [rawMismatch,pile,mul_sum,mul_sum]
  simp only [rootCharge]
  conv_rhs => rhs; rw [sum_comm]
  rw [← sum_add_distrib]
  exact sum_le_sum fun e he => anchor_charge hs he Q

theorem raw_law (α : Fin k → Weights) (Q : Fin k → Field W) (t : Lattice) (D n : ℕ) :
    (mixture W α D n).law (rawMismatch α Q t n) ≤
      (mixture W α D n).law (fun X => pile X t 6) +
        ∑ i, 128 * marked (W n) (Q i n) / Fintype.card (States (W n)) := by
  rw [law_at,law_at]
  apply le_trans _ (add_le_add le_rfl
    (sum_le_sum fun i _ => rootCharge_sum (mixture W α D n).sites (Q i n) t))
  conv_rhs => rhs; rw [sum_comm]
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro p hp
  rw [mul_expect,mul_expect,← expect_sum_comm,← expect_add_distrib]
  exact expect_le_expect fun x _ =>
    raw_point (X:=(p,x)) (mem_mixture.mp hp).2.1 Q t

end AlternatingHeight.Point.Cell.Sublinear
