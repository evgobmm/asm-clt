module

public import ASMPoint.Geometry
public import ASMPoint.Flux
public import ASMPoint.LogBranch

/-! Size of the boundary source from a cutoff at radius r. It is supported in the square of radius 2r and has density O(r⁻²). -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ASM.Paper.Surface Finset
open scoped Topology Classical BigOperators
namespace AlternatingHeight.Point
open Heat Contour Moves

namespace Green

variable {w : ℂ} {L : ℝ} {p q v t : Lattice} {r : ℕ}

namespace Geometry

variable (h : Geometry w L)
include h

theorem fluxX_le (hs : 2*L^2 ≤ r) (hp : r ≤ rad p) :
    |fluxX w p| ≤ 2*(L^2 / r) := by
  obtain ⟨hp',_,hy,he⟩ := h.far hs hp
  have hd := h.divide hp' h.norm
  have h₂ : ‖-(w / coord w p)‖ ≤ 1/2 := by rw [norm_neg]; exact hd.trans he
  rw [fluxX_log h.im hp' hy,abs_neg]
  apply ((Complex.abs_im_le_norm _).trans (Complex.norm_log_one_add_half_le_self h₂)).trans
  rw [norm_neg]
  have hr : 0 < (r:ℝ) := lt_of_lt_of_le (by have := h.pos; positivity) hs
  exact mul_le_mul (by norm_num) (hd.trans (div_le_div_of_nonneg_left (sq_nonneg _)
    hr (by exact_mod_cast hp))) (norm_nonneg _) (by norm_num)

theorem fluxY_le (hs : 2*L^2 ≤ r) (hp : r ≤ rad p) :
    |fluxY w p| ≤ 2*(L^2 / r) := by
  obtain ⟨hp',hx,_,he⟩ := h.far hs hp
  have hd := h.divide (z:=1) hp' (by simpa only [norm_one] using h.one)
  have h₂ : ‖-((1:ℂ) / coord w p)‖ ≤ 1/2 := by rw [norm_neg]; exact hd.trans he
  rw [fluxY_log h.im hp' hx]
  apply ((Complex.abs_im_le_norm _).trans (Complex.norm_log_one_add_half_le_self h₂)).trans
  rw [norm_neg]
  have hr : 0 < (r:ℝ) := lt_of_lt_of_le (by have := h.pos; positivity) hs
  exact mul_le_mul (by norm_num) (hd.trans (div_le_div_of_nonneg_left (sq_nonneg _)
    hr (by exact_mod_cast hp))) (norm_nonneg _) (by norm_num)

omit h in
theorem source_piece {ϕ : Lattice → ℝ} (hr : 0 < r) (ht : rad t = 1)
    (hb : ∀ p, r ≤ rad p → |ϕ p| ≤ 2*(L^2/r)) :
    |(disc v r (p-t) - disc v r p) * ϕ (p-t-v)| ≤ 2*L^2/(r:ℝ)^2 := by
  by_cases he : disc v r p = disc v r (p-t)
  · rw [he,sub_self,zero_mul,_root_.abs_zero]; positivity
  have h₁ := disc_change v p t r
  rw [ht,Nat.cast_one] at h₁
  rw [abs_mul,abs_sub_comm]
  exact (mul_le_mul h₁ (hb _ (active_disc hr ht he).1)
    (abs_nonneg _) (by positivity)).trans_eq (by ring)

theorem source_le (hs : 2*L^2 ≤ r) (v p : Lattice) :
    |ringSource w v r p| ≤ 4*L^2/(r:ℝ)^2 := by
  have hr : 0 < r := Nat.cast_pos.mp (lt_of_lt_of_le (by have := h.pos; positivity) hs)
  apply (abs_add_le ..).trans
  exact (add_le_add (source_piece hr rad_x (fun _ => h.fluxX_le hs))
    (source_piece hr rad_y (fun _ => h.fluxY_le hs))).trans_eq (by ring)

theorem source_l2 (hs : 2*L^2 ≤ r) (v : Lattice) :
    (∑ p ∈ Sweep.square v (2*r), (ringSource w v r p)^2) ≤ (20*L^2/r)^2 := by
  let b := 4*L^2/(r:ℝ)^2
  have hb (p) (_ : p ∈ Sweep.square v (2*r)) : (ringSource w v r p)^2 ≤ b^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (h.source_le hs v p) _
  apply (sum_le_sum hb).trans
  rw [sum_const,nsmul_eq_mul,Triangle.card_square]
  push_cast
  have hr := (show (1:ℝ) ≤ r by nlinarith [h.one])
  have h₁ : (2*(2*(r:ℝ))+1)^2 ≤ (5*(r:ℝ))^2 := by gcongr; linarith
  apply (mul_le_mul_of_nonneg_right h₁ (sq_nonneg b)).trans_eq
  unfold b
  have hr' : 0 < (r:ℝ) := zero_lt_one.trans_le hr
  field_simp
  ring

end Geometry
end Green
end AlternatingHeight.Point
