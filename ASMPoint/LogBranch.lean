module

public import ASMPoint.Circulation

/-! The jumps of the angular potential and the log radius have the same complex derivative. A quadratic Taylor error suffices. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ASM.Paper.Surface Finset
open scoped Topology Classical BigOperators
namespace AlternatingHeight.Point
open Heat Contour Moves

open scoped Real
namespace Green
open Complex

variable {w : ℂ} {p : Lattice}

theorem log_turn {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0) {s : ℝ}
    (hs : s = 2*π ∨ s = 0) (h : -π < arg x - arg y + s ∧ arg x - arg y + s ≤ π) :
    log (x / y) = log x - log y + s * I := by
  have he : exp (s * I) = 1 := by
    rcases hs with rfl|rfl
    · push_cast; exact exp_two_pi_mul_I
    · simp
  have h₁ : exp (log x - log y + s * I) = x / y := by
    rw [exp_add,he,mul_one,exp_sub,exp_log hx,exp_log hy]
  have h₂ : (log x - log y + s * I).im = arg x - arg y + s := by
    simp [log_im]
  rw [← h₁]
  exact log_exp (h.1.trans_eq h₂.symm) (h₂.trans_le h.2)

theorem fluxX_log (hw : 0 < w.im) (hp : p ≠ 0) (he : p ≠ ey) :
    fluxX w p = -(log (1 + -(w / coord w p))).im := by
  have hx := coord_ne hw (sub_ne_zero.mpr he)
  have hy := coord_ne hw hp
  have hs : slit p = 2 * π ∨ slit p = 0 := by unfold slit; split <;> simp
  have h := cross_row hw p
  rw [show -fluxX w p = angle w (p-ey) - angle w p + slit p by unfold fluxX; ring] at h
  have hd : (1 : ℂ) + -(w / coord w p) = coord w (p-ey) / coord w p := by
    rw [coord_sub,coord_y,sub_div,div_self hy,sub_eq_add_neg]
  rw [hd,log_turn hx hy hs h]
  simp only [add_im,sub_im,mul_im,log_im,ofReal_re,I_im,mul_one,I_re,mul_zero,
    add_zero,fluxX,angle]
  ring

theorem fluxY_log (hw : 0 < w.im) (hp : p ≠ 0) (he : p ≠ ex) :
    fluxY w p = (log (1 + -(1 / coord w p))).im := by
  have hx := coord_ne hw (sub_ne_zero.mpr he)
  have hy := coord_ne hw hp
  have h := same_row hw hp
  have hd : (1 : ℂ) + -(1 / coord w p) = coord w (p-ex) / coord w p := by
    rw [coord_sub,coord_x,sub_div,div_self hy,sub_eq_add_neg]
  rw [hd,log_turn hx hy (Or.inr rfl : (0:ℝ) = 2*π ∨ (0:ℝ) = 0)
    (by rwa [add_zero])]
  simp only [ofReal_zero,zero_mul,add_zero,sub_im,log_im,fluxY,angle]

theorem log_taylor {z : ℂ} (hz : ‖z‖ ≤ 1/2) :
    ‖log (1+z)-z‖ ≤ ‖z‖^2 := by
  apply (norm_log_one_add_sub_self_le (hz.trans_lt (by norm_num))).trans
  have h : 0 < 1-‖z‖ := by linarith
  rw [← div_eq_mul_inv,div_le_iff₀ (by norm_num),div_le_iff₀ h]
  nlinarith only [mul_le_mul_of_nonneg_left hz (sq_nonneg ‖z‖)]

theorem fluxX_error (hw : 0 < w.im) (hp : p ≠ 0) (he : p ≠ ey)
    (hs : ‖w / coord w p‖ ≤ 1/2) :
    |fluxX w p - (w / coord w p).im| ≤ ‖w / coord w p‖^2 := by
  have h := (abs_im_le_norm _).trans
    (log_taylor (show ‖-(w / coord w p)‖ ≤ 1/2 by rwa [norm_neg]))
  rw [sub_im,neg_im,norm_neg] at h
  rw [fluxX_log hw hp he,neg_sub_left,abs_neg,add_comm]
  simpa only [sub_neg_eq_add] using h

theorem fluxY_error (hw : 0 < w.im) (hp : p ≠ 0) (he : p ≠ ex)
    (hs : ‖1 / coord w p‖ ≤ 1/2) :
    |fluxY w p + (1 / coord w p).im| ≤ ‖1 / coord w p‖^2 := by
  have h := (abs_im_le_norm _).trans
    (log_taylor (show ‖-(1 / coord w p)‖ ≤ 1/2 by rwa [norm_neg]))
  rw [fluxY_log hw hp he]
  simpa only [sub_im,add_im,neg_im,sub_neg_eq_add,norm_neg] using h

def ell (w : ℂ) (p : Lattice) := Real.log ‖coord w p‖

theorem ell_change {t : Lattice} (hp : coord w p ≠ 0) (ht : coord w (p+t) ≠ 0) :
    ell w (p+t) - ell w p = (log (1+coord w t / coord w p)).re := by
  have hd : (1:ℂ) + coord w t / coord w p = coord w (p+t) / coord w p := by
    rw [coord_add,add_div,div_self hp]
  rw [hd,log_re,norm_div,Real.log_div (norm_ne_zero_iff.mpr ht) (norm_ne_zero_iff.mpr hp)]
  rfl

theorem ell_error {t : Lattice} (hp : coord w p ≠ 0) (ht : coord w (p+t) ≠ 0)
    (hs : ‖coord w t / coord w p‖ ≤ 1/2) :
    |ell w (p+t) - ell w p - (coord w t / coord w p).re| ≤ ‖coord w t / coord w p‖^2 := by
  rw [ell_change hp ht,← sub_re]
  exact (abs_re_le_norm _).trans (log_taylor hs)

theorem ell_bound {t : Lattice} (hp : coord w p ≠ 0) (ht : coord w (p+t) ≠ 0)
    (hs : ‖coord w t / coord w p‖ ≤ 1/2) :
    |ell w (p+t) - ell w p| ≤ 3/2 * ‖coord w t / coord w p‖ := by
  rw [ell_change hp ht]
  exact (abs_re_le_norm _).trans (norm_log_one_add_half_le_self hs)

end Green
end AlternatingHeight.Point
