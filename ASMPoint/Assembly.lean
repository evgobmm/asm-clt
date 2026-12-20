module

public import ASMPoint.Flat

/-! The point theorem follows from the local identification of the weak flux, Proposition 13.3. This separates the constant-coefficient calculation from the random medium. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ASM.Paper.Surface Finset
open scoped Topology Classical BigOperators
namespace AlternatingHeight.Point
open Heat Contour Moves Real

namespace Green

variable {z : Plane} {x : ℕ → Plane} {P D : ℝ → ℝ} {K : ℝ} {W : Background}

def WeakFlux (W : Background) (v : Centers) (M : Matrix2) :=
  ∀ P D K, SmoothProbe P D K →
    Tendsto (fun n => interaction (current W v P n) (M.probe W v n) -
      M.pairing n (v n) (readings W v P n)) atTop (𝓝 0)

theorem fundamental (hz : z ∈ liquid) (hx : Tendsto x atTop (𝓝 z))
    (h : WeakFlux W (location x) (effective hz)) :
    FundamentalTest W (location x) z := by
  refine ⟨(effective hz).probe W (location x),?_,?_⟩
  · rw [← effective_constant hz]
    exact flat hz hx W (effective hz)
  intro P D K hp
  obtain ⟨X,hX⟩ := regular_mean hz hx W hp
  have hh := (h P D K hp).add ((effective hz).evaluate hX)
  simpa only [sub_add_sub_cancel,zero_add,scaledMean,readings] using hh

theorem point_of_weak (W : Background)
    (h : ∀ (z : Plane) (hz : z ∈ liquid) (x : ℕ → Plane), Tendsto x atTop (𝓝 z) →
      WeakFlux W (location x) (effective hz)) :
    OnePointFluctuations :=
  of_fundamental W fun z hz x hx => fundamental hz hx (h z hz x hx)

theorem bounded_flat {v : Centers} {b : Field W} {m B : ℝ}
    (h : LocalMass W v m) (hb : ∀ᶠ n in atTop, ∀ e, |b n e| ≤ B) :
    FlatAt v 0 b := by
  have hh := (scale_zero.mul_const B).mul h.mean
  rw [zero_mul,zero_mul] at hh
  refine squeeze_zero' (Eventually.of_forall fun n => defect_nn ..) ?_ hh
  filter_upwards [hb,scale_positive] with n hn hs
  rw [defect,← rising_scale]
  apply rising_mono
  intro e
  rw [sub_zero,abs_mul,abs_of_pos hs]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hn e) hs.le)
    (crop_mem ..).1

theorem Matrix2.uniform_beta (M : Matrix2) {L : ℝ} (h : Geometry M.w L)
    {t : Lattice} (ht : UnitDir t) (n : ℕ) (v p : Lattice) :
    |M.beta n v t p| ≤ M.constant * scale n * (L^2 / width n) := by
  have hm := M.coef_pos
  have hs : 0 ≤ scale n := by unfold scale; positivity
  by_cases hb : band n v p = 0
  · simp only [beta,hb,zero_mul,mul_zero,_root_.abs_zero]
    positivity
  have hr := (band_active hb).1
  have hp := width_pos n
  have hd : ‖coord M.w t‖ ≤ L := (h.upper t).trans_eq (by rw [unit_rad ht]; simp)
  have he := h.divide (show p-v ≠ 0 from mt rad_eq.mpr (by omega)) hd
  rw [beta,abs_mul,abs_neg,abs_of_pos hm,abs_mul,abs_of_nonneg hs,mul_assoc,abs_mul]
  apply mul_le_mul_of_nonneg_left _ hm.le
  apply mul_le_mul_of_nonneg_left _ hs
  exact (mul_le_of_le_one_left (abs_nonneg _) (band_small ..)).trans
    ((Complex.abs_re_le_norm _).trans (he.trans (div_le_div_of_nonneg_left
      (sq_nonneg _) (by positivity) (by exact_mod_cast hr.le))))

theorem local_corrector (hz : z ∈ liquid) (hx : Tendsto x atTop (𝓝 z))
    (hp : SmoothProbe P D K) {b : Field W} {B : ℝ}
    (h : ∀ᶠ n in atTop, ∀ e, |b n e| ≤ B) (M : Matrix2) {t : Lattice} (ht : UnitDir t) :
    Tendsto (fun n => interaction (current W (location x) P n)
      (fun e => M.beta n (location x n) t e.anchor * b n e)) atTop (𝓝 0) := by
  obtain ⟨L,hL⟩ := geometry M.im_pos
  have hm := local_activity hz hx W
  refine FlatAt.corrector (b:=fun n e => M.beta n (location x n) t e.anchor * b n e)
    (bounded_flat (B:=M.constant * 1 * (L^2 / 1) * B) hm ?_) (block_inside hz hx) hm hp
  filter_upwards [h,scale_small] with n hn hs e
  rw [abs_mul]
  have hp := M.coef_pos
  apply mul_le_mul _ (hn e) (abs_nonneg _) (by positivity)
  apply (M.uniform_beta hL ht n (location x n) e.anchor).trans
  have hs' := hs.1
  have hc := hs.2
  gcongr
  exact_mod_cast width_pos n

end Green
end AlternatingHeight.Point
