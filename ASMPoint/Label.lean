module

public import ASMPoint.DualLimit

/-! Replacing the label at a site in the observation square by the label at the center, before summing over rises. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ASM.Paper.Surface Finset
open scoped Topology Classical BigOperators
namespace AlternatingHeight.Point
open Heat Contour Moves Descend Real

variable {n A a : ℕ} {v p : Lattice} {W : ASM n} {F : States W → ℝ}
    {q : Rises W → ℝ} {B C H c m : ℝ}

def u (q : Rises W → ℝ) (v : Lattice) := 𝔼 s, label q s v

def fourthCost (a : ℕ) (H c C : ℝ) :=
  √(√((4^4 * (8^4 * Edge.budgetCost a 8 H c)) * (4*(1+3*C))))

def localCost (n a : ℕ) (H c C : ℝ) :=
  √(unitCost a H c) + 4 * √(2*(width n:ℝ)+1) * (2^13 * fourthCost a H c C)

def siteError (W : ASM n) (v : Lattice) (C m : ℝ) :=
  factor C (fun s : States W => intensity v (width n) s - m)

def relativeCost (W : ASM n) (v : Lattice) (A a : ℕ) (H c C m : ℝ) :=
  scale n * localCost n a H c C + costBound A * siteError W v C m

theorem dual_one (q : Rises W → ℝ) (v : Lattice) : dual q (fun _ => 1) v = u q v := by
  simp only [dual,u,one_mul]

theorem average_dual (q : Rises W → ℝ) (v : Lattice) (n' : ℕ) :
    (𝔼 p ∈ Sweep.square v n', dual q (countAt p) v) =
       dual q (intensity v n') v := by
  simp only [dual,count_expect,expect_mul]
  rw [expect_comm]

theorem subtract_activity (q : Rises W → ℝ) (v : Lattice) (m : ℝ) :
    dual q (intensity v (width n)) v - m*u q v =
      dual q (fun s => intensity v (width n) s - m) v := by
  simp only [u,dual,mul_expect,sub_mul,expect_sub_distrib]

theorem factor_count (hC : 0 ≤ C) (h : Edge.RunTail (sites n) W p a H c) :
    factor C (countAt (W:=W) p) ≤ fourthCost a H c C :=
  sqrt_le_sqrt (sqrt_le_sqrt (mul_le_mul_of_nonneg_right (count_power h) (by positivity)))

theorem Buffered.read_shift (h : Buffered F q v A B C)
    (hr : ∀ p ∈ Sweep.square v (width n), Edge.RunTail (sites n) W p a H c) :
    |(𝔼 p ∈ Sweep.square v (width n), readAt q p) - dual q (intensity v (width n)) v| ≤
      4 * √(2*(width n:ℝ)+1) * (2^13 * fourthCost a H c C) * sd F := by
  rw [← average_dual,← expect_sub_distrib]
  apply (abs_expect_le ..).trans
  apply expect_le (square_ne _ _)
  intro p hp
  apply (h.near hp (countAt p)).trans
  have he := mul_le_mul_of_nonneg_left (factor_count h.inside.constant.le (hr p hp))
    (show 0 ≤ 4 * √(2*(width n:ℝ)+1) * (2^13 * sd F) by have := sd_pos F; positivity)
  linarith only [he]

theorem Buffered.observation (h : Buffered F q v A B C)
    (hr : ∀ p ∈ Sweep.square v (width n), Edge.RunTail (sites n) W p a H c) :
    |rising (fun e => crop v (width n) e * q e) - dual q (intensity v (width n)) v| ≤
       localCost n a H c C * sd F := by
  have hu : √(unitCost a H c * 𝔼 s, (F s)^2) ≤ √(unitCost a H c) * sd F := by
    rw [sqrt_mul' _ (expect_nonneg fun _ _ => sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left (sqrt_le_sqrt (le_add_of_nonneg_left zero_le_one))
      (sqrt_nonneg _)
  exact (abs_sub_le _ (𝔼 p ∈ Sweep.square v (width n), readAt q p) _).trans
    ((add_le_add ((block_reading _ h.resp hr).trans hu) (h.read_shift hr)).trans_eq
      (by unfold localCost; ring))

theorem Buffered.relative (h : Buffered F q v A B C)
    (hr : ∀ p ∈ Sweep.square v (width n), Edge.RunTail (sites n) W p a H c) (m : ℝ) :
    |scale n * rising (fun e => crop v (width n) e * q e) - m * (scale n * u q v)| ≤
      relativeCost W v A a H c C m * sd F := by
  rw [mul_left_comm m,← mul_sub,abs_mul,abs_of_nonneg
    (show 0 ≤ scale n from inv_nonneg.mpr (sqrt_nonneg _))]
  have h₁ := mul_le_mul_of_nonneg_left (abs_sub_le
    (rising (fun e => crop v (width n) e * q e)) (dual q (intensity v (width n)) v) (m*u q v))
      (show 0 ≤ scale n from inv_nonneg.mpr (sqrt_nonneg _))
  rw [mul_add,subtract_activity] at h₁
  apply h₁.trans
  rw [relativeCost,add_mul,mul_assoc (scale n)]
  exact add_le_add (mul_le_mul_of_nonneg_left (h.observation hr)
    (inv_nonneg.mpr (sqrt_nonneg _))) (h.center _)

end AlternatingHeight.Point
