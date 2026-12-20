module

public import ASMPoint.Displacement
public import ASMCLT.Heat.ConcentrateMax

/-! Averaging (13.2) at any radius o(log n). The bound is uniform over
the closed square and uses the global extension of the corner table. -/

@[expose] public section
noncomputable section

open ASM.Paper.Surface Finset Filter MeasureTheory
open scoped Classical Topology BigOperators
namespace AlternatingHeight.Point
open Heat Moves Contour

variable {n r : ℕ} {p q : Lattice} {z : Plane}

theorem mean_uniform (F : ASM n → ℝ) :
    (∫ M, F M ∂uniform n) = 𝔼 M : ASM n, F M := by
  rw [uniformIntegral,Fintype.expect_eq_sum_div_card]

theorem square_expect {ι : Type} {S : Finset ι} (hs : S.Nonempty) (f : ι → ℝ) :
    (𝔼 i ∈ S, f i)^2 ≤ 𝔼 i ∈ S, (f i)^2 := by
  let m := 𝔼 i ∈ S, f i
  have h : 0 ≤ 𝔼 i ∈ S, ((f i)^2 - 2*m * f i + m^2) := by
    apply expect_nonneg
    intro i _
    nlinarith only [sq_nonneg (f i - m)]
  rw [expect_add_distrib,expect_sub_distrib,← mul_expect,expect_const hs] at h
  unfold m at h
  nlinarith only [h]

theorem centered_discretize (hn : 0 < n) (hz : z ∈ square) (M : ASM n) :
    |centered M z - latticeHeight (base n z) M| ≤ 4 := by
  simp only [centered, latticeHeight, mean_uniform]
  rw [sub_sub_sub_comm, ← expect_sub_distrib]
  apply (abs_sub ..).trans
  have h := (abs_expect_le _ _).trans
    (expect_le univ_nonempty (fun N _ => discretize hn hz N))
  exact (add_le_add (discretize hn hz M) h).trans (by norm_num)

def block (p : Lattice) (r : ℕ) (M : ASM n) :=
  𝔼 q ∈ Sweep.square p r, latticeHeight q M

theorem square_ne (p : Lattice) (r : ℕ) : (Sweep.square p r).Nonempty :=
  ⟨p, by simp [Sweep.mem_square]⟩

theorem block_error (n : ℕ) (p : Lattice) (r : ℕ) :
    (∫ M, (block p r M - latticeHeight p M)^2 ∂uniform n) ≤ 2*(r:ℝ) := by
  rw [mean_uniform]
  have h (M : ASM n) : (block p r M - latticeHeight p M)^2 ≤
      𝔼 q ∈ Sweep.square p r, (latticeHeight q M - latticeHeight p M)^2 := by
    have he := square_expect (square_ne p r) (fun q => latticeHeight q M - latticeHeight p M)
    rw [expect_sub_distrib, expect_const (square_ne p r)] at he
    exact he
  apply (expect_le_expect (fun M _ => h M)).trans
  rw [expect_comm]
  apply expect_le (square_ne p r)
  intro q hq
  rw [← mean_uniform]
  apply (lattice_difference p q n).trans
  rw [Sweep.tax_comm]
  exact_mod_cast Sweep.tax_center hq

def average (x : ℕ → Plane) (r : ℕ → ℕ) : Observable :=
  fun n M => block (base n (x n)) (r n) M / Real.sqrt (Real.log n)

theorem average_error {x : ℕ → Plane} {r : ℕ → ℕ} (hn : 0 < n) (hx : x n ∈ square) :
    second (observation x - average x r) n ≤ (32 + 4*(r n:ℝ)) / Real.log n := by
  have hl : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  let p := base n (x n)
  have h (M : ASM n) : (centered M (x n) - block p (r n) M)^2 ≤
      32 + 2 * (block p (r n) M - latticeHeight p M)^2 := by
    have hb := (sq_le_sq.mpr ((centered_discretize hn hx M).trans (le_abs_self _)))
    nlinarith only [hb, sq_nonneg (centered M (x n) + block p (r n) M - 2*latticeHeight p M)]
  simp only [second, Pi.sub_apply, observation, pointHeight, average, ← sub_div, div_pow,
    Real.sq_sqrt hl, integral_div]
  apply div_le_div_of_nonneg_right _ hl
  apply (integral_mono Integrable.of_finite Integrable.of_finite h).trans
  rw [integral_add Integrable.of_finite Integrable.of_finite,integral_const_mul,
    integral_const, probReal_univ, one_smul]
  linarith only [block_error n p (r n)]

theorem observation_close {x : ℕ → Plane} {r : ℕ → ℕ} (hx : ∀ n, x n ∈ square)
    (hr : Tendsto (fun n => (r n:ℝ) / Real.log n) atTop (𝓝 0)) :
    Close (observation x) (average x r) := by
  have h : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  unfold Close
  refine squeeze_zero' (Eventually.of_forall (second_nonneg _)) ?_
    (show Tendsto (fun n => (32 + 4*(r n:ℝ)) / Real.log n) atTop (𝓝 0) from ?_)
  · filter_upwards [eventually_gt_atTop 0] with n hn
    exact average_error hn (hx n)
  · simp only [add_div, mul_div_assoc]
    simpa only [mul_zero,add_zero] using ((tendsto_const_nhds (x := (32:ℝ))).div_atTop h).add (hr.const_mul 4)

end AlternatingHeight.Point
