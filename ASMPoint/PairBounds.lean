module

public import ASMPoint.Shells

/-! Square-sum estimates for a forward difference and a second-order Taylor remainder. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ASM.Paper.Surface Finset
open scoped Topology Classical BigOperators
namespace AlternatingHeight.Point
open Heat Contour Moves Real Descend

namespace Green

variable {n r : ℕ} {p v t : Lattice} {X L : ℝ} {w : ℂ}
    {f : Lattice → ℝ}

def inc (t : Lattice) (f : Lattice → ℝ) (p : Lattice) := f (p+t) - f p

theorem unit_rad (ht : UnitDir t) : rad t = 1 := by
  rcases ht with rfl|rfl|rfl|rfl <;> simp

theorem translated_sum {S T : Finset Lattice} (ht : ∀ p ∈ S, p+t ∈ T)
    (he : (∑ p ∈ T, (f p)^2) ≤ X) : (∑ p ∈ S, (f (p+t))^2) ≤ X := by
  have hi : Set.InjOn (fun p => p+t) (S : Set Lattice) :=
    fun _ _ _ _ hh => add_right_cancel hh
  rw [← sum_image (f:=fun p => (f p)^2) hi]
  exact restricted (image_subset_iff.mpr ht) he

theorem LocalEnergy.difference (h : LocalEnergy n v f X) (ht : UnitDir t) :
    (∑ p ∈ box n v, (inc t f p)^2) ≤ (2*X)^2 := by
  obtain ⟨b,hb,he⟩ := h.grad
  have hx : box n v ⊆ Sweep.square v (2*outer n+1) := square_sub v (Nat.le_succ _)
  have hy (p) (hp : p ∈ box n v) : p+t ∈ Sweep.square v (2*outer n+1) :=
    translated_mem hp (unit_rad ht).le
  have hh (p) (hp : p ∈ box n v) :
      (inc t f p)^2 ≤ 2*((b (p+t))^2 + (b p)^2) := by
    rw [inc,← sq_abs]
    apply (pow_le_pow_left₀ (abs_nonneg _) (hb.step _ (hx hp) _ (hy p hp)
      (by rwa [add_sub_cancel_left])) 2).trans
    nlinarith only [sq_nonneg (b (p+t)-b p)]
  apply (sum_le_sum hh).trans
  rw [← mul_sum,sum_add_distrib]
  linarith only [restricted hx he,translated_sum hy he]

theorem Geometry.reduce (h : Geometry w L) (hL : 2*L^2 ≤ width n)
    {z : ℂ} (hz : ‖z‖ ≤ L) {E : ℝ}
    (hb : band n v p ≠ 0)
    (he : |E| ≤ ‖z / coord w (p-v)‖^2) :
    |E| ≤ (L^2/width n) * (L^2*inverse v p) := by
  have hr := (band_active hb).1.le
  have hd := h.divide (h.far hL hr).1 hz
  have hw := width_pos n
  rw [inverse,← div_eq_mul_inv]
  apply he.trans
  rw [sq]
  apply mul_le_mul _ hd (norm_nonneg _) (by positivity)
  exact hd.trans (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
    (by exact_mod_cast hr))

def errors (L : ℝ) (n : ℕ) := L^2/width n * L^2

theorem errors_zero (L : ℝ) : Tendsto (errors L) atTop (𝓝 0) := by
  have hh := ((((tendsto_natCast_atTop_atTop (R:=ℝ)).comp width_top).inv_tendsto_atTop
    ).const_mul (L^2)).mul_const (L^2)
  unfold errors
  simpa only [mul_zero,zero_mul,Function.comp_def,div_eq_mul_inv,Pi.inv_apply] using hh

theorem small_piece {E : ℝ} (h : band n v p ≠ 0 →
    |E| ≤ (L^2/width n) * (L^2*inverse v p)) :
    |scale n * (band n v p * E)| ≤ errors L n * major n v p := by
  have hs : 0 ≤ scale n := by unfold scale; positivity
  rw [abs_mul,abs_of_nonneg hs,abs_mul]
  by_cases hb : band n v p = 0
  · rw [hb,_root_.abs_zero,zero_mul,mul_zero]
    exact mul_nonneg (by unfold errors; positivity) (major_nn ..)
  apply (mul_le_mul_of_nonneg_left
    (mul_le_mul (band_small ..) (h hb) (abs_nonneg _) zero_le_one) hs).trans_eq
  unfold errors major
  ring

theorem box_subset (n : ℕ) (h : 2*outer n+1 ≤ n) (v : Lattice) :
    box n v ⊆ Sweep.square v n := square_sub _ (by omega)

theorem pair_error (h : LocalEnergy n v f X) (ht : UnitDir t) (hn : 1 ≤ log n)
    (ho : 2*outer n+1 ≤ n)
    {E : Lattice → ℝ} (he : ∀ p ∈ box n v, band n v p ≠ 0 →
      |E p| ≤ (L^2/width n) * (L^2*inverse v p)) :
    |scale n * (∑ p ∈ box n v, (band n v p * E p) * inc t f p)| ≤
      errors L n * 4 * (2*X) := by
  simp only [mul_sum,← mul_assoc (scale n) (band n v _ * _)]
  exact product_sum _ _ _ (by unfold errors; positivity) (mul_nonneg (by norm_num) h.nn)
    (major_bound hn (box_subset n ho v) (fun p hp => small_piece (he p hp))) (h.difference ht)

end Green
end AlternatingHeight.Point
