module

public import ASMPoint.Radial

/-! Linear cutoffs on a square annulus. Their discrete derivatives are supported on the annulus and bounded by the reciprocal radius. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ASM.Paper.Surface Finset
open scoped Topology Classical BigOperators
namespace AlternatingHeight.Point
open Heat Contour Moves

namespace Green

variable {p v : Lattice} {r d : ℕ}

def cone (r : ℕ) (i : ℕ) : ℝ := max 0 (min 1 ((2*r - (i:ℝ))/r))

def disc (v : Lattice) (r : ℕ) (p : Lattice) : ℝ := cone r (rad (p-v))

theorem cone_nonneg (r i : ℕ) : 0 ≤ cone r i := le_max_left ..

theorem cone_le (r i : ℕ) : cone r i ≤ 1 :=
  max_le zero_le_one (min_le_left ..)

theorem cone_one (hr : 0 < r) (hi : d ≤ r) : cone r d = 1 := by
  have hh : (d:ℝ) ≤ r := by exact_mod_cast hi
  unfold cone
  rw [min_eq_left ((le_div_iff₀ (by positivity)).mpr (by linarith)),max_eq_right zero_le_one]

theorem cone_zero (hi : 2*r ≤ d) : cone r d = 0 := by
  have hh : 2*(r:ℝ) ≤ d := by exact_mod_cast hi
  exact max_eq_left ((min_le_right ..).trans
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)))

theorem cone_change (r i j : ℕ) :
    |cone r i - cone r j| ≤ |(i:ℝ)-j|/r := by
  unfold cone
  rw [← Real.dist_eq]
  apply (LipschitzWith.id.const_max 0).dist_le_mul _ _ |>.trans
  simp only [NNReal.coe_one,one_mul]
  apply (LipschitzWith.id.const_min 1).dist_le_mul _ _ |>.trans
  simp only [NNReal.coe_one,one_mul,Real.dist_eq,← sub_div,abs_div,Nat.abs_cast,
    sub_sub_sub_cancel_left,abs_sub_comm]
  exact le_rfl

theorem disc_base (v : Lattice) (hr : 0 < r) : disc v r v = 1 := by
  simp [disc,cone_one hr]

theorem disc_compact (v : Lattice) (r : ℕ) : CompactAt (disc v r) v (2*r) :=
  fun _ h => cone_zero h.le

theorem disc_change (v p t : Lattice) (r : ℕ) :
    |disc v r p - disc v r (p-t)| ≤ (rad t:ℝ)/r := by
  have h := rad_change (p-v) (p-t-v)
  rw [show p-v-(p-t-v) = t by abel] at h
  exact (cone_change ..).trans (div_le_div_of_nonneg_right h (by positivity))

theorem active_disc {t : Lattice} (hr : 0 < r) (ht : rad t = 1)
    (h : disc v r p ≠ disc v r (p-t)) :
    r ≤ rad (p-t-v) ∧ rad (p-t-v) ≤ 2*r ∧ rad (p-v) ≤ 2*r := by
  have h₁ := radial (p-v) (p-t-v)
  rw [show p-v-(p-t-v) = t by abel,ht] at h₁
  have h₂ := radial (p-t-v) (p-v)
  rw [show p-t-v-(p-v) = -t by abel,rad_neg,ht] at h₂
  have he : ¬(rad (p-v) ≤ r ∧ rad (p-t-v) ≤ r) :=
    fun he => h ((cone_one hr he.1).trans (cone_one hr he.2).symm)
  have hf : ¬(2*r ≤ rad (p-v) ∧ 2*r ≤ rad (p-t-v)) :=
    fun hf => h ((cone_zero hf.1).trans (cone_zero hf.2).symm)
  omega

end Green
end AlternatingHeight.Point
