module

public import ASMPoint.SubProject
public import ASMPoint.FluxPair

/-! An area bound for the internal Dirichlet cost. Superposition costs no factor at sites of very small sampling density. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ASM.Paper.Surface Finset
open scoped Topology Classical BigOperators
namespace AlternatingHeight.Point.Cell
open Heat Contour Moves Embed SmoothGrid Green

open Sublinear

variable {n k R D r : ℕ} {V : ASM n} {W : Background} {ω : Ultrafilter ℕ}
  {z : Plane} {α : Fin k → Weights} {Q : Fin k → Field W}

theorem sum_root_le (S : Finset Lattice) (f : Labels V) (hf : ∀ e, 0 ≤ f e)
    (t : Lattice) :
    (∑ p ∈ S, 𝔼 x, ∑ e ∈ atRoot x (p+t), f e) ≤ (∑ e, f e) / Fintype.card (States V) := by
  simp only [Fintype.expect_eq_sum_div_card,atRoot_sum,← sum_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [sum_comm]
  apply sum_le_sum
  intro e _
  simp only [← sub_eq_iff_eq_add,sum_ite_eq]
  split
  · exact le_rfl
  exact hf _

theorem active_charge (S : Finset Lattice) (R : ℕ) (f : Labels V) (hf : ∀ e, 0 ≤ f e) :
    (∑ p ∈ S, 𝔼 x, ∑ e ∈ active (p,x) R, f e) ≤
      area R * ((∑ e, f e) / Fintype.card (States V)) := by
  apply (sum_le_sum fun p _ => expect_le_expect fun x _ =>
    cover_active (V:=V) (p,x) R (fun _ e => f e) (fun _ => hf)).trans
  dsimp only
  simp only [expect_sum_comm]
  rw [sum_comm]
  apply (sum_le_sum fun t _ => sum_root_le S f hf t).trans_eq
  rw [sum_const,nsmul_eq_mul,area_eq]

theorem joint_square (α : Fin k → Weights) (Q : Fin k → Field W) (X : Frame (W n))
    (e f : Rises (W n)) :
    sigma α n X.1 * (joint α Q n X e - joint α Q n X f)^2 ≤
      ∑ i, (Q i n e - Q i n f)^2 := by
  by_cases hs : sigma α n X.1 = 0
  · rw [hs,zero_mul]
    exact sum_nonneg fun _ _ => sq_nonneg _
  have hp : 0 < sigma α n X.1 := lt_of_le_of_ne (sigma_nn ..) (Ne.symm hs)
  have h := sum_mul_sq_le_sq_mul_sq univ (fun i => α i n X.1)
    (fun i => Q i n e - Q i n f)
  simp only [mul_sub,sum_sub_distrib] at h
  rw [joint,joint,← sub_div,div_pow,← mul_div_assoc,div_le_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_left h hp.le).trans_eq (by unfold sigma; ring)

theorem joint_charge (α : Fin k → Weights) (Q : Fin k → Field W) (X : Frame (W n))
    (R : ℕ) :
    sigma α n X.1 * fullCost X R (joint α Q n X) ≤
      ∑ i, fullCost X R (Q i n) := by
  simp only [fullCost,expense,mul_sum]
  conv_rhs => rw [sum_comm]
  apply sum_le_sum
  intro e _
  conv_rhs => rw [sum_comm]
  apply sum_le_sum
  intro f _
  rw [mul_left_comm,← mul_sum]
  exact mul_le_mul_of_nonneg_left (joint_square ..) (bond_nn ..)

theorem joint_law (α : Fin k → Weights) (Q : Fin k → Field W) (D R n : ℕ) :
    (mixture W α D n).law (fun X => fullCost X R (joint α Q n X)) ≤
      area R * ∑ i, ((∑ e, expense (Q i n) e) / Fintype.card (States (W n))) := by
  rw [law_at]
  simp only [mul_expect]
  apply (sum_le_sum fun p _ => expect_le_expect fun x _ =>
    joint_charge α Q (p,x) R).trans
  simp only [expect_sum_comm]
  rw [sum_comm,mul_sum]
  exact sum_le_sum fun i _ =>
    active_charge _ _ (expense (Q i n)) (expense_nn _)

theorem law_projectedCost (hω : (ω : Filter ℕ) ≤ atTop) (hp : Cluster ω z α Q) :
    ∃ C > (0:ℝ), ∀ R D r : ℕ, 2*R ≤ r → r ≤ D → ∀ᶠ n in (ω : Filter ℕ),
      let A := mixture W α D n
      A.law (fun X => insideCost X R r (A.project r (joint α Q n) X)) ≤ area R * C := by
  choose B hb he using fun i => (hp i).modest.energy
  refine ⟨1 + ∑ i, 2 * B i,add_pos_of_pos_of_nonneg one_pos
    (sum_nonneg fun i _ => mul_nonneg (by norm_num) (hb i).le),fun R D r hR hr => ?_⟩
  filter_upwards [eventually_all.mpr he,(eventually_gt_atTop 0).filter_mono hω] with n hn _
  apply (Ensemble.law_project (mixture W α D n) hr hR _).trans
  apply (joint_law ..).trans
  apply mul_le_mul_of_nonneg_left _ (area_pos R).le
  exact (sum_le_sum (fun i _ => (Taylor.graph_bounds (hn i)).1)).trans
    (le_add_of_nonneg_left zero_le_one)

end AlternatingHeight.Point.Cell
