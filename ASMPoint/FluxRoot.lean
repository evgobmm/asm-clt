module

public import ASMPoint.Constitutive

/-! The translation-equivariant root used by the cell problem may differ
from the anchor in the scalar Green test. Their discrepancy vanishes in
the source pairing, by the first moment of rise length in the core. -/

@[expose] public section
noncomputable section

open Filter ASM.Paper.Surface Finset
open scoped Topology Classical BigOperators
namespace AlternatingHeight.Point.Cell
open Heat Contour Moves Green

variable {n : ℕ} {W : ASM n} {v : Lattice} {L : ℝ} {M : Matrix2}
    {z : Plane} {x : ℕ → Plane} {P D : ℝ → ℝ} {K : ℝ}

theorem root_crossing {e : Rises W} (h : crop v (width n) e ≠ 0) :
    (rad (root e-v):ℝ) ≤ 2*(net W).len e * width n := by
  obtain ⟨p,hp,he⟩ := hit h
  have h₁ : rad (root e-p) ≤ #e.support := radius.mp (Edge.small_diam he (rooted e)).mem
  have h₂ := radius.mp hp
  have hs := e.support_pos
  have hr := width_pos n
  have hh : rad (root e-v) ≤ 2 * #e.support * width n := by
    apply (by rw [← sub_add_sub_cancel (root e) p v]; exact rad_triangle _ _ :
      rad (root e-v) ≤ rad (root e-p) + rad (p-v)).trans
    nlinarith only [h₁,h₂,Nat.mul_le_mul_left (#e.support) (show 1 ≤ width n from hr),
      Nat.mul_le_mul_right (width n) (show 1 ≤ #e.support from hs)]
  rw [(Edge.bulk_four W).len]
  exact_mod_cast hh

def shiftTest (M : Matrix2) (v : Lattice) (e : Rises W) :=
  M.potential n v e.anchor - M.potential n v (root e)

theorem shift_cost (h : Geometry M.w L) (v : Lattice) (W : ASM n) :
    defect v (width n) (scale n) 0 (shiftTest (W:=W) M v) ≤
      (M.constant * (scale n)^2 * (8*L)) *
        rising (fun e : Rises W => (net W).len e * crop v (width n) e) := by
  rw [defect,← rising_scale]
  apply rising_mono
  intro e
  by_cases he : crop v (width n) e = 0
  · simp [he]
  have hk : 1 ≤ 2 * (net W).len e := by linarith only [len_one e]
  have h₁ := h.local_log (crossing he) hk
  have h₂ := h.local_log (root_crossing he) hk
  rw [sub_zero,← mul_assoc _ ((net W).len e)]
  apply mul_le_mul_of_nonneg_right _ (crop_mem ..).1
  rw [shiftTest,Matrix2.potential,Matrix2.potential,← mul_sub,abs_mul,
    abs_of_nonneg (scale_nn n),abs_mul,abs_of_nonneg (mul_nonneg M.coef_pos.le (scale_nn n))]
  have hh := (abs_sub_le _ (Real.log (Green.outer n) - Real.log (width n)) _).trans
    (add_le_add h₁ ((abs_sub_comm _ _).le.trans h₂))
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh
    (mul_nonneg M.coef_pos.le (scale_nn n))) (scale_nn _)).trans_eq (by ring)

theorem shift_flat (hz : z ∈ liquid) (hx : Tendsto x atTop (𝓝 z))
    (B : Background) (M : Matrix2) :
    FlatAt (W:=B) (location x) 0 (fun n => shiftTest M (location x n)) := by
  obtain ⟨L,hL⟩ := geometry M.im_pos
  obtain ⟨C,_,hc⟩ := length_bound hz hx 1
  have hh := (((scale_zero.pow 2).const_mul M.constant).mul_const (8*L)).mul_const C
  simp only [zero_pow (by decide : 2 ≠ 0),mul_zero,zero_mul] at hh
  refine squeeze_zero' (Eventually.of_forall fun _ => defect_nn ..) ?_ hh
  filter_upwards [hc] with n hn
  have hm := M.coef_pos
  have hl := hL.pos
  apply (shift_cost hL (location x n) (B n)).trans
  exact mul_le_mul_of_nonneg_left (by simpa only [pow_one] using hn (B n)) (by positivity)

theorem shift_zero (hz : z ∈ liquid) (hx : Tendsto x atTop (𝓝 z))
    (B : Background) (M : Matrix2) (hp : SmoothProbe P D K) :
    Tendsto (fun n => interaction (current B (location x) P n) (M.probe B (location x) n) -
      interaction (current B (location x) P n) (fun e => M.potential n (location x n) (root e)))
    atTop (𝓝 0) := by
  have he := (shift_flat hz hx B M).corrector (block_inside hz hx) (local_activity hz hx B) hp
  refine he.congr' (Eventually.of_forall fun n => ?_)
  simp only [interaction,Network.pairing,Matrix2.probe,shiftTest,sub_mul,
    sum_sub_distrib,sub_div]

end AlternatingHeight.Point.Cell
