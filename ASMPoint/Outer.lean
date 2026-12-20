module

public import ASMPoint.Scale

/-! The outer cutoff is sublinear in n but large compared with n / √(log n). This choice avoids a second chain of dyadic averages. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ASM.Paper.Surface Finset
open scoped Topology Classical BigOperators
namespace AlternatingHeight.Point
open Heat Contour Moves

namespace Green
open Real

def divisor (n : ℕ) := ⌊root n⌋₊ + 1

def outer (n : ℕ) := max (width n) (n/divisor n)

theorem divisor_pos (n : ℕ) : 0 < divisor n := Nat.succ_pos _

theorem width_outer (n : ℕ) : width n ≤ outer n := le_max_left ..

theorem outer_pos (n : ℕ) : 0 < outer n := (width_pos n).trans_le (width_outer n)

theorem divisor_top : Tendsto divisor atTop atTop :=
  tendsto_atTop_mono (fun n => Nat.le_succ ⌊root n⌋₊) (tendsto_nat_floor_atTop.comp root_top)

theorem outer_top : Tendsto outer atTop atTop := tendsto_atTop_mono width_outer width_top

theorem small_divisor : Tendsto (fun n => scale n * (divisor n:ℝ)) atTop (𝓝 0) := by
  have hh := root_top.inv_tendsto_atTop.add scale_zero
  rw [zero_add] at hh
  refine squeeze_zero' ?_ ?_ hh
  · filter_upwards [scale_positive] with n hn; exact mul_nonneg hn.le (Nat.cast_nonneg _)
  filter_upwards [root_top.eventually (eventually_gt_atTop 0)] with n hn
  have h : (divisor n:ℝ) ≤ root n + 1 := by
    simp only [divisor,Nat.cast_add,Nat.cast_one]
    exact add_le_add_left (Nat.floor_le hn.le) _
  change scale n * (divisor n:ℝ) ≤ (root n)⁻¹ + scale n
  rw [scale,← root_sq]
  apply (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ ((root n)^2)⁻¹)).trans_eq
  field_simp

theorem outer_sublinear : Tendsto (fun n : ℕ => (outer n:ℝ)/n) atTop (𝓝 0) := by
  have h := ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp divisor_top).inv_tendsto_atTop
  have hh := width_sublinear.max h
  rw [max_self] at hh
  refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_ hh
  filter_upwards [eventually_gt_atTop 0] with n hn
  have he : (↑(n/divisor n):ℝ)/n ≤ (divisor n:ℝ)⁻¹ := by
    rw [← one_div,div_le_div_iff₀ (by positivity) (by have := divisor_pos n; positivity),one_mul]
    exact_mod_cast Nat.div_mul_le_self n (divisor n)
  simp only [outer,Nat.cast_max,← max_div_div_right (by positivity : (0:ℝ) ≤ n)]
  exact max_le_max le_rfl he

theorem outer_ratio (n : ℕ) : (n:ℝ)/outer n ≤ 2 * (divisor n:ℝ) := by
  have h := outer_pos n
  rw [div_le_iff₀ (by positivity),mul_right_comm,mul_assoc]
  have ha : n < (n/divisor n+1)*divisor n :=
    (Nat.div_lt_iff_lt_mul (divisor_pos n)).mp (Nat.lt_succ_self _)
  have hd : n/divisor n + 1 ≤ 2*outer n := by
    have := (le_max_right (width n) (n/divisor n))
    unfold outer at h ⊢
    omega
  exact_mod_cast ha.le.trans ((Nat.mul_le_mul_right _ hd).trans_eq (Nat.mul_assoc ..))

theorem outer_scaled : Tendsto (fun n : ℕ => scale n * ((n:ℝ)/outer n)) atTop (𝓝 0) := by
  have hh := small_divisor.const_mul 2
  rw [mul_zero] at hh
  apply squeeze_zero' _ _ hh
  · filter_upwards [scale_positive] with n hn; positivity
  filter_upwards [scale_positive] with n hn
  exact (mul_le_mul_of_nonneg_left (outer_ratio n) hn.le).trans_eq (by ring)

theorem outer_within (A k : ℕ) (ha : 0 < A) :
    ∀ᶠ n in atTop, k * outer n + 1 ≤ n/A := by
  have hn := (outer_sublinear.const_mul (k:ℝ)).add
    ((tendsto_natCast_atTop_atTop (R:=ℝ)).inv_tendsto_atTop)
  rw [mul_zero,zero_add] at hn
  filter_upwards [hn.eventually_le_const (show 0 < 1/(A:ℝ) by positivity),
    eventually_gt_atTop 0] with n h hn
  change (k:ℝ) * ((outer n:ℝ) / n) + (n:ℝ)⁻¹ ≤ _ at h
  rw [← mul_div_assoc,← one_div (n:ℝ),← add_div,
    div_le_div_iff₀ (by positivity) (by positivity),one_mul] at h
  exact (Nat.le_div_iff_mul_le ha).mpr (by exact_mod_cast h)

theorem log_ratios :
    Tendsto (fun n : ℕ => (scale n)^2 * (log (outer n) - log (width n))) atTop (𝓝 1) := by
  have hs := (outer_scaled.mul scale_zero).add width_small
  rw [zero_mul,zero_add] at hs
  have hh := (tendsto_const_nhds (x := (1:ℝ))).sub hs
  rw [sub_zero] at hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hh tendsto_const_nhds ?_ ?_
  · filter_upwards [log_atTop.eventually (eventually_gt_atTop 0),
      eventually_gt_atTop 0] with n h hn
    have ho := outer_pos n
    have h₁ := log_le_self (show 0 ≤ (n:ℝ)/outer n by positivity)
    rw [log_div (by positivity) (by positivity),le_div_iff₀ (by positivity)] at h₁
    have h₂ := log_le_self (Nat.cast_nonneg (α:=ℝ) (width n))
    change 1 - (scale n * ((n:ℝ)/outer n) * scale n + (width n:ℝ)/log n) ≤ _
    rw [mul_right_comm (scale n),← sq,scale,inv_pow,sq_sqrt h.le]
    field_simp
    linarith only [h₁,
      mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (outer n))]
  filter_upwards [log_atTop.eventually (eventually_gt_atTop 0),outer_within 1 1 (by decide)] with n h hn
  have he : (outer n:ℝ) ≤ n := by exact_mod_cast (by omega : outer n ≤ n)
  have hw := log_nonneg (show (1:ℝ) ≤ width n by exact_mod_cast width_pos n)
  have ho := outer_pos n
  rw [scale,inv_pow,sq_sqrt h.le,inv_mul_le_iff₀ h,mul_one]
  exact (sub_le_self _ hw).trans (log_le_log (by positivity) he)

end Green
end AlternatingHeight.Point
