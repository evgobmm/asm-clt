module

public import ASMPoint.Potential
public import ASMCLT.Heat.ExteriorDefs

/-! The logarithmic potential on the root of a rise is asymptotically constant in the increment pairing, even if the rise meets the averaging square only at its far end. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ASM.Paper.Surface Finset
open scoped Topology Classical BigOperators
namespace AlternatingHeight.Point
open Heat Contour Moves Real

namespace Green

variable {n : ℕ} {W : ASM n} {v : Lattice} {L : ℝ} {M : Matrix2}

def Matrix2.probe (M : Matrix2) (W : Background) (v : Centers) : Field W :=
  fun n e => M.potential n (v n) e.anchor

theorem hit {e : Rises W} (h : crop v (width n) e ≠ 0) :
    ∃ p ∈ Sweep.square v (width n), p ∈ e.support := by
  by_contra! he
  apply h
  rw [crop]
  exact expect_eq_zero fun p hp => ite_eq_right (he p hp)

theorem crossing {e : Rises W} (h : crop v (width n) e ≠ 0) :
    (rad (e.anchor-v):ℝ) ≤ 2*(net W).len e * width n := by
  obtain ⟨p,hp,he⟩ := hit h
  have hd := Edge.small_diam he e.anchor_mem
  have h₁ : rad (e.anchor-p) ≤ #e.support := by
    simp only [Sweep.Inside,abs_lt] at hd
    simp only [rad,Prod.fst_sub,Prod.snd_sub]
    omega
  have h₂ := radius.mp hp
  have hs := e.support_pos
  have hr := width_pos n
  have hh : rad (e.anchor-v) ≤ 2 * #e.support * width n := by
    apply (by rw [← sub_add_sub_cancel e.anchor p v]; exact rad_triangle _ _ :
      rad (e.anchor-v) ≤ rad (e.anchor-p) + rad (p-v)).trans
    nlinarith only [h₁,h₂, Nat.mul_le_mul_left (#e.support) (show 1 ≤ width n from hr),
      Nat.mul_le_mul_right (width n) (show 1 ≤ #e.support from hs)]
  rw [(Edge.bulk_four W).len]
  exact_mod_cast hh

theorem defect_nn (v : Lattice) (r : ℕ) (s κ : ℝ) (b : Rises W → ℝ) :
    0 ≤ defect v r s κ b :=
  div_nonneg (sum_nonneg fun e _ => mul_nonneg ((net W).mult_pos e).le
    (mul_nonneg (abs_nonneg _) (crop_mem ..).1)) (Nat.cast_nonneg _)

theorem defect_estimate (h : Geometry M.w L) (v : Lattice) (W : ASM n) :
    defect v (width n) (scale n) M.constant (fun e : Rises W => M.potential n v e.anchor) ≤
      |scale n * M.potential n v v - M.constant| * rising (W:=W) (crop v (width n)) +
        (M.constant * (scale n)^2 * (4*L)) *
          rising (fun e => (net W).len e * crop v (width n) e) := by
  rw [defect,← rising_scale,← rising_scale,← rising_add]
  apply rising_mono
  intro e
  by_cases he : crop v (width n) e = 0
  · simp [he]
  have hh := h.local_log (crossing he) (by
    rw [(Edge.bulk_four W).len]
    have hp : 1 ≤ (#e.support:ℝ) := by exact_mod_cast e.support_pos
    linarith only [hp])
  rw [← mul_assoc _ ((net W).len e),← add_mul]
  apply mul_le_mul_of_nonneg_right _ (crop_mem ..).1
  refine (abs_sub_le _ (scale n * M.potential n v v) _).trans ?_
  rw [add_comm]
  apply add_le_add le_rfl
  rw [center_value,Matrix2.potential,← mul_sub,← mul_sub,abs_mul,abs_mul]
  have hs : 0 ≤ scale n := by unfold scale; positivity
  have hm := M.coef_pos
  rw [abs_of_nonneg hs,abs_of_nonneg (mul_nonneg hm.le hs)]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh
    (mul_nonneg hm.le hs)) hs).trans_eq (by ring)

theorem flat {z : Plane} {x : ℕ → Plane} (hz : z ∈ liquid)
    (hx : Tendsto x atTop (𝓝 z)) (W : Background) (M : Matrix2) :
    FlatAt (location x) M.constant (M.probe W (location x)) := by
  obtain ⟨L,hL⟩ := geometry M.im_pos
  obtain ⟨B,_,hb⟩ := length_bound hz hx 1
  have hh := (((center_limit M (location x)).sub_const M.constant).abs.mul
    (local_activity hz hx W).mean).add
      (((scale_zero.pow 2).const_mul M.constant).mul_const (4*L) |>.mul_const B)
  simp only [sub_self,_root_.abs_zero,zero_mul,zero_pow (show 2 ≠ 0 by decide),
    mul_zero,zero_add] at hh
  refine squeeze_zero' (Eventually.of_forall fun n => defect_nn ..) ?_ hh
  filter_upwards [hb] with n hn
  have hm := M.coef_pos
  have hl := hL.pos
  apply (defect_estimate hL (location x n) (W n)).trans
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simpa only [pow_one] using hn (W n)

end Green
end AlternatingHeight.Point
