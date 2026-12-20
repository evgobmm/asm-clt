module

public import ASMPoint.LocalEnergy
public import ASMPoint.RingBound

/-! The outer cutoff reads an average of order N/R. The inner cutoff reads the point up to order √r. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ASM.Paper.Surface Finset
open scoped Topology Classical BigOperators
namespace AlternatingHeight.Point
open Heat Contour Moves Real

namespace Green
open scoped Real

variable {w : ℂ} {L X : ℝ} {f : Lattice → ℝ} {v : Lattice} {n r : ℕ}

def shellValue (w : ℂ) (v : Lattice) (r : ℕ) (f : Lattice → ℝ) :=
  ∑ p ∈ Sweep.square v (2*r), ringSource w v r p * f p

theorem shell_sum (w : ℂ) (v : Lattice) (hr : 0 < r) :
    shellValue w v r (fun _ => 1) = 2*π := by
  rw [← source_mass w v hr (le_refl (2*r+1)),shellValue,
    ← source_sum w v hr (Nat.le_succ _) (fun _ => 1)]
  simp only [mul_one]

theorem shell_diff (w : ℂ) (v : Lattice) (hr : 0 < r) (f : Lattice → ℝ) :
    shellValue w v r f - 2*π*f v = shellValue w v r (fun p => f p - f v) := by
  rw [← shell_sum w v hr]
  simp only [shellValue,mul_sub,mul_one,sum_sub_distrib,sum_mul]

theorem square_bound {g : Lattice → ℝ} {Y : ℝ}
    (hg : ∀ p ∈ Sweep.square v r, |g p| ≤ Y) :
    (∑ p ∈ Sweep.square v r, g p ^ 2) ≤ ((2*(r:ℝ)+1)*Y)^2 := by
  apply (sum_le_sum fun p hp => show (g p)^2 ≤ Y^2 by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hg p hp) 2).trans_eq
  rw [sum_const,nsmul_eq_mul,Triangle.card_square,mul_pow]
  push_cast
  rfl

namespace Geometry
variable (h : Geometry w L)
include h

theorem boundary (hs : 2*L^2 ≤ outer n) (he : LocalEnergy n v f X) :
    |shellValue w v (outer n) f| ≤ (n:ℝ)/outer n * (20*L^2*X) := by
  exact (product_sum _ _ _ (by positivity) (mul_nonneg (Nat.cast_nonneg _) he.nn)
    (h.source_l2 hs v) he.val).trans_eq (by ring)

theorem central (hs : 2*L^2 ≤ width n) (he : LocalEnergy n v f X) :
    |shellValue w v (width n) f - 2*π*f v| ≤ √(2*(width n:ℝ)+1) * (800*L^2*X) := by
  rw [shell_diff w v (width_pos n)]
  have hh := he.nn
  apply (product_sum _ _ _ (by positivity) (by positivity) (h.source_l2 hs v)
    (square_bound (fun _ => he.point))).trans
  push_cast
  have hr := width_pos n
  have hb : 2*(2*(width n:ℝ))+1 ≤ 5*(width n:ℝ) := by
    linarith only [show (1:ℝ) ≤ width n by exact_mod_cast hr]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hb (by positivity :
    0 ≤ 8*√(2*(width n:ℝ)+1)*X)) (by positivity : 0 ≤ 20*L^2/width n)).trans_eq
  field_simp
  ring

end Geometry
end Green
end AlternatingHeight.Point
