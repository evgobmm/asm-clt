module

public import ASMPoint.Angular

/-! The square-summable dominating weight for a logarithmic test. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ASM.Paper.Surface Finset
open scoped Topology Classical BigOperators
namespace AlternatingHeight.Point
open Heat Contour Moves Real

namespace Green

variable {n r : ℕ} {p v : Lattice} {X : ℝ}

def inverse (v p : Lattice) := (rad (p-v):ℝ)⁻¹

theorem shell_card (v : Lattice) (r : ℕ) :
    #(Sweep.square v (r+1) \ Sweep.square v r) = 8*(r+1) := by
  rw [card_sdiff_of_subset (square_sub v (show r ≤ r+1 by omega)),Triangle.card_square,
    Triangle.card_square,Nat.sub_eq_of_eq_add]
  ring

theorem shell_sum_eq (v : Lattice) (r : ℕ) :
    (∑ p ∈ Sweep.square v (r+1), (inverse v p)^2) =
      8 / ((r:ℝ)+1) + ∑ p ∈ Sweep.square v r, (inverse v p)^2 := by
  rw [← sum_sdiff (s₁:=Sweep.square v r) (square_sub v (show r ≤ r+1 by omega))]
  have h (p : Lattice) (hp : p ∈ (Sweep.square v (r+1) \ Sweep.square v r)) :
      (inverse v p)^2 = (((r:ℝ)+1)⁻¹)^2 := by
    obtain ⟨h₁,h₂⟩ := Finset.mem_sdiff.mp hp
    rw [radius] at h₁ h₂
    rw [inverse,show rad (p-v) = r+1 from by omega,Nat.cast_add,Nat.cast_one]
  rw [sum_congr rfl h,sum_const,nsmul_eq_mul,shell_card]
  push_cast
  field_simp

theorem annulus_l2 (v : Lattice) (r : ℕ) :
    (∑ p ∈ Sweep.square v r, (inverse v p)^2) ≤ 8*(1+log r) := by
  induction r with
  | zero =>
    have he : Sweep.square v 0 = {v} := by
      ext p; simp [radius,rad_eq,sub_eq_zero]
    rw [he]
    norm_num [inverse]
  | succ r ih =>
    rw [shell_sum_eq,Nat.cast_succ]
    by_cases hr : r = 0
    · subst r
      have he : Sweep.square v 0 = {v} := by
        ext p; simp [radius,rad_eq,sub_eq_zero]
      rw [he]
      norm_num [inverse]
    have hr' : 0 < (r:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hr)
    have h := one_sub_inv_le_log_of_pos (show 0 < ((r:ℝ)+1)/r by positivity)
    rw [log_div (by positivity) (by positivity),inv_div] at h
    have hh : 1 / ((r:ℝ)+1) ≤ log ((r:ℝ)+1) - log r := by
      calc _ = 1 - r / ((r:ℝ)+1) := by field_simp; ring
           _ ≤ _ := h
    rw [show 8 / ((r:ℝ)+1) = 8 * (1 / ((r:ℝ)+1)) by ring]
    linarith only [hh,ih]

def major (n : ℕ) (v p : Lattice) := scale n * inverse v p

theorem major_nn (n : ℕ) (v p : Lattice) : 0 ≤ major n v p := by
  unfold major scale inverse
  positivity

theorem major_l2 {s : Finset Lattice} (hl : 1 ≤ log n) (hs : s ⊆ Sweep.square v n) :
    (∑ p ∈ s, (major n v p)^2) ≤ 4^2 := by
  simp only [major,mul_pow,← mul_sum,scale,inv_pow,sq_sqrt (zero_le_one.trans hl)]
  rw [inv_mul_le_iff₀ (zero_lt_one.trans_le hl)]
  exact (restricted hs (annulus_l2 v n)).trans (by linarith)

theorem major_bound {s : Finset Lattice} {g : Lattice → ℝ}
    (hl : 1 ≤ log n) (hs : s ⊆ Sweep.square v n)
    (hg : ∀ p ∈ s, |g p| ≤ X * major n v p) :
    (∑ p ∈ s, (g p)^2) ≤ (X*4)^2 := by
  apply (sum_le_sum fun p hp => show (g p)^2 ≤ (X*major n v p)^2 by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hg p hp) _).trans
  simp only [mul_pow,← mul_sum]
  exact mul_le_mul_of_nonneg_left (major_l2 hl hs) (sq_nonneg _)

end Green
end AlternatingHeight.Point
