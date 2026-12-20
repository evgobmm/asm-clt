module

public import ASMPoint.Average
public import ASMPoint.Stiffness

/-! An explicit inner radius for Section 13. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory
open scoped Classical Topology
namespace AlternatingHeight.Point

def root (n : ℕ) := Real.sqrt (Real.sqrt (Real.log n))

def width (n : ℕ) := ⌊(root n)^3⌋₊ + 1

theorem log_atTop : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem root_top : Tendsto root atTop atTop :=
  Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp log_atTop)

theorem root_sq (n : ℕ) : (root n)^2 = Real.sqrt (Real.log n) :=
  Real.sq_sqrt (Real.sqrt_nonneg _)

theorem root_fourth (n : ℕ) : (root n)^4 = Real.log n := by
  rw [show 4 = 2*2 by decide, pow_mul, root_sq]
  by_cases hn : n = 0
  · simp [hn]
  exact Real.sq_sqrt (Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn))

theorem width_pos (n : ℕ) : 0 < width n := Nat.succ_pos _

theorem width_le (n : ℕ) : (width n:ℝ) ≤ (root n)^3+1 := by
  unfold width root
  push_cast
  exact add_le_add_left (Nat.floor_le (by positivity)) _

theorem width_ge (n : ℕ) : (root n)^3 ≤ (width n:ℝ) := by
  unfold width
  push_cast
  exact (Nat.lt_floor_add_one _).le

theorem width_top : Tendsto width atTop atTop := by
  refine tendsto_atTop_mono (fun n => Nat.le_succ ⌊(root n)^3⌋₊) ?_
  exact tendsto_nat_floor_atTop.comp ((tendsto_pow_atTop (by decide : 3 ≠ 0)).comp root_top)

theorem width_small : Tendsto (fun n => (width n:ℝ) / Real.log n) atTop (𝓝 0) := by
  have hh := root_top.inv_tendsto_atTop.add log_atTop.inv_tendsto_atTop
  rw [zero_add] at hh
  refine squeeze_zero' ?_ ?_ hh
  · filter_upwards [log_atTop.eventually (eventually_gt_atTop 0)] with n hn
    exact div_nonneg (by positivity) hn.le
  filter_upwards [root_top.eventually (eventually_gt_atTop 0)] with n hn
  change (width n:ℝ)/Real.log n ≤ (root n)⁻¹ + (Real.log n)⁻¹
  rw [← root_fourth n]
  exact (div_le_div_of_nonneg_right (width_le _) (by positivity : 0 ≤ (root n)^4)).trans_eq
    (by field_simp)

theorem width_large : Tendsto (fun n : ℕ => Real.sqrt (Real.log n) / width n) atTop (𝓝 0) := by
  refine squeeze_zero (fun _ => by positivity) ?_ root_top.inv_tendsto_atTop
  intro n
  rw [← root_sq]
  change (root n)^2 / (width n:ℝ) ≤ (root n)⁻¹
  by_cases h : root n = 0
  · simp [h]
  have hn : 0 < root n := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm h)
  exact (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (width_ge n)).trans_eq
    (by field_simp)

theorem block_centered (n : ℕ) (p : ASM.Paper.Surface.Lattice) (r : ℕ) :
    (∫ M, block p r M ∂uniform n) = 0 := by
  simp only [block,latticeHeight,mean_uniform]
  rw [Finset.expect_comm]
  simp only [Finset.expect_sub_distrib,Fintype.expect_const,sub_self,Finset.expect_const_zero]

theorem average_centered (x : ℕ → Plane) (r : ℕ → ℕ) (n : ℕ) :
    (∫ M, average x r n M ∂uniform n) = 0 := by
  simp only [average, integral_div, block_centered, zero_div]

theorem of_block_stein
    (h : ∀ z ∈ liquid, ∀ x : ℕ → Plane, (∀ n, x n ∈ square) → Tendsto x atTop (𝓝 z) →
      Stein (average x width) (pointVariance ASM.Paper.candidate ASM.Paper.Surface.entropy z)) :
    OnePointFluctuations :=
  of_limits fun z hz x hx hx' =>
    limit_of_approximation (observation_close hx width_small) (h z hz x hx hx') (variance_pos hz).le

end AlternatingHeight.Point
