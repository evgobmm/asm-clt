module

public import ASMPoint.Circulation
public import ASMPoint.Radial

/-! Uniform comparison of the square radius with the elliptic radius. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ASM.Paper.Surface Finset
open scoped Topology Classical BigOperators
namespace AlternatingHeight.Point
open Heat Contour Moves

namespace Green

variable {w : ℂ} {L : ℝ} {p q : Lattice} {r : ℕ}

structure Geometry (w : ℂ) (L : ℝ) : Prop where
  im : 0 < w.im
  one : 1 ≤ L
  norm : ‖w‖ ≤ L
  upper : ∀ p : Lattice, ‖coord w p‖ ≤ L * rad p
  lower : ∀ p : Lattice, (rad p:ℝ) ≤ L * ‖coord w p‖

theorem rad_real (p : Lattice) :
    (rad p:ℝ) = max |(p.1:ℝ)| |(p.2:ℝ)| := by
  unfold rad
  simp only [Nat.cast_max,Nat.cast_natAbs,Int.cast_abs]

theorem geometry (hw : 0 < w.im) : ∃ L, Geometry w L := by
  let h := 1/w.im
  have hh : 0 < h := by unfold h; positivity
  let L := 1+‖w‖+h+h*‖w‖
  have hL : 1+‖w‖ ≤ L := by
    unfold L
    linarith only [hh,mul_nonneg hh.le (norm_nonneg w)]
  refine ⟨L,hw,(le_add_of_nonneg_right (norm_nonneg _)).trans hL,
    (le_add_of_nonneg_left zero_le_one).trans hL,?_,?_⟩
  · intro p
    have h₁ : |(p.1:ℝ)| ≤ rad p := by rw [rad_real]; exact le_max_left ..
    have h₂ : |(p.2:ℝ)| ≤ rad p := by rw [rad_real]; exact le_max_right ..
    apply (norm_add_le (p.1:ℂ) (p.2*w)).trans
    rw [norm_mul,Complex.norm_intCast,Complex.norm_intCast]
    apply (add_le_add h₁ (mul_le_mul_of_nonneg_right h₂ (norm_nonneg _))).trans
    exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right hL (Nat.cast_nonneg (rad p)))
  intro p
  have h₁ : |(p.2:ℝ)| ≤ h * ‖coord w p‖ := by
    unfold h
    rw [one_div,inv_mul_eq_div,le_div_iff₀ hw,← abs_of_pos hw,← abs_mul,← coord_im]
    exact Complex.abs_im_le_norm _
  have h₂ : |(p.1:ℝ)| ≤ ‖coord w p‖ + |(p.2:ℝ)| * ‖w‖ := by
    have he := (abs_sub (coord w p).re ((p.2:ℝ)*w.re)).trans
      (add_le_add (Complex.abs_re_le_norm _) (by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (abs_nonneg _)
        : |(p.2:ℝ)*w.re| ≤ |(p.2:ℝ)| * ‖w‖))
    simpa only [coord_re,add_sub_cancel_right] using he
  rw [rad_real]
  apply max_le
  · apply (h₂.trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right h₁ (norm_nonneg _)))).trans
    have hm : 1+h*‖w‖ ≤ L := by unfold L; linarith [norm_nonneg w]
    exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right hm (norm_nonneg (coord w p)))
  have hm : h ≤ L := by
    unfold L
    linarith [norm_nonneg w, mul_nonneg hh.le (norm_nonneg w)]
  exact h₁.trans (mul_le_mul_of_nonneg_right hm (norm_nonneg _))

namespace Geometry

variable (h : Geometry w L)
include h

theorem pos : 0 < L := zero_lt_one.trans_le h.one

theorem divide {z : ℂ} (hp : p ≠ 0) (hz : ‖z‖ ≤ L) :
    ‖z / coord w p‖ ≤ L^2/(rad p:ℝ) := by
  have hr := Nat.pos_of_ne_zero (mt rad_eq.mp hp)
  rw [norm_div,div_le_div_iff₀ (norm_pos_iff.mpr (coord_ne h.im hp)) (by positivity)]
  exact (mul_le_mul hz (h.lower p) (by positivity) h.pos.le).trans_eq (by ring)

theorem far {s : ℕ} (hs : 2*L^2 ≤ s) (hp : s ≤ rad p) :
    p ≠ 0 ∧ p ≠ ex ∧ p ≠ ey ∧ L^2/(rad p:ℝ) ≤ 1/2 := by
  have h₂ : 2 ≤ s := by
    exact_mod_cast (show (2:ℝ) ≤ s by nlinarith [h.one])
  have hh : 2 ≤ rad p := h₂.trans hp
  refine ⟨fun he => by simp [he] at hh,fun he => by simp [he] at hh,
    fun he => by simp [he] at hh,?_⟩
  rw [div_le_div_iff₀ (by exact_mod_cast (by omega : 0 < rad p)) (by norm_num),one_mul,mul_comm]
  exact hs.trans (by exact_mod_cast hp)

end Geometry
end Green
end AlternatingHeight.Point
