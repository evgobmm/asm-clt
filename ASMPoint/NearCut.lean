module

public import ASMPoint.NearNeighbors

/-! A polynomial truncation for nearby interactions. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ASM.Paper.Surface Finset
open scoped Topology Classical BigOperators
namespace AlternatingHeight.Point
open Heat Contour Moves Embed SmoothGrid

namespace Cell

variable {n m l r k : ℕ} {W : ASM n} {V : ASM m} {U : ASM l}
  {X : Frame W} {Y : Frame V} {Z : Frame U}
  {a b c d : States W} {a' b' c' d' : States V} {p q : Lattice}
variable {e f : Rises W} {e' f' : Rises V}
variable {R : ℕ} {u : Rises W} {P : Plan} {A : Ensemble W} {H : Data W}
variable {ω : Ultrafilter ℕ} {B : Background} {z : Plane} {D : ℕ}
  {α : Fin k → Green.Weights} {Q : Fin k → Field B}
variable {L j : ℕ} {κ Λ : ℝ}
open Green
namespace Near

/-- Only a polynomial estimate matters. We can use arbitrarily high moments. -/
structure Cut (d R : ℕ) : Prop where
  high : 1024 ≤ d
  small : d^80 ≤ R
  tall : ∀ i, d < i → R ≤ i^80

theorem choose_cut : ∀ᶠ R : ℕ in atTop, ∃ d, Cut d R := by
  filter_upwards [eventually_ge_atTop (1024^80:ℕ)] with R h
  let P (i : ℕ) := i^80 ≤ R
  have ha : 1024 ≤ R := le_trans (by decide) h
  refine ⟨Nat.findGreatest P R,Nat.le_findGreatest (P:=P) ha h,
    Nat.findGreatest_spec (P:=P) ha h,?_⟩
  intro i hi
  by_contra! h'
  have hi' : 1 ≤ i := Nat.succ_le_of_lt (Nat.zero_le _ |>.trans_lt hi)
  have hl : i ≤ R := (le_self_pow₀ hi' (by decide : 80 ≠ 0)).trans h'.le
  exact hi.not_ge (Nat.le_findGreatest (P:=P) hl h'.le)

variable {d₀ : ℕ}

theorem Cut.one (h : Cut d₀ R) : 1 ≤ d₀ := (by decide : 1 ≤ 1024).trans h.high

theorem Cut.pow_le (h : Cut d₀ R) {i : ℕ} (hi : i ≤ 80) :
    d₀ ^ i ≤ R := (pow_le_pow_right₀ h.one hi).trans h.small

theorem Cut.tower (h : Cut d₀ R) : (2*d₀^2+1)^2 ≤ R := by
  have hw : 1 ≤ d₀^2 := one_le_pow₀ h.one
  calc
    _ ≤ (3*d₀^2)^2 := Nat.pow_le_pow_left (by omega) _
    _ = 9*d₀^4 := by ring
    _ ≤ d₀*d₀^4 := Nat.mul_le_mul_right _ (le_trans (by decide) h.high)
    _ = d₀^5 := by ring
    _ ≤ _ := h.pow_le (by decide)

theorem Cut.real_high (h : Cut d₀ R) : 1024 ≤ (d₀:ℝ) := by exact_mod_cast h.high
theorem Cut.real_one (h : Cut d₀ R) : 1 ≤ (d₀:ℝ) := by exact_mod_cast h.one

theorem Cut.area_le (h : Cut d₀ R) {l : ℕ} (hl : l ≤ 2*d₀^2) :
    area l ≤ (d₀:ℝ)^5 := by
  have he : (l:ℝ) ≤ 2*(d₀:ℝ)^2 := by exact_mod_cast hl
  calc
    _ ≤ (5*(d₀:ℝ)^2)^2 := pow_le_pow_left₀ (by positivity)
      (by linarith only [he,one_le_pow₀ (n:=2) h.real_one]) _
    _ = 25*(d₀:ℝ)^4 := by ring
    _ ≤ (d₀:ℝ)*d₀^4 := mul_le_mul_of_nonneg_right (le_trans (by norm_num)
      h.real_high) (by positivity)
    _ = _ := by ring

def ceilingMass (d : ℕ) := 512 * (d:ℝ)^36

theorem ceiling_nn (d : ℕ) : 0 ≤ ceilingMass d := by unfold ceilingMass; positivity

theorem Cut.size_le (h : Cut d₀ R) : size (d₀^2) ≤ (d₀:ℝ)^23 := by
  have hh : limit (2*d₀^2) ≤ (d₀:ℝ)^11 := by
    calc
      _ ≤ (d₀:ℝ)*((d₀:ℝ)^5)^2 := mul_le_mul
        (le_trans (by norm_num) h.real_high)
        (pow_le_pow_left₀ (area_pos _).le (h.area_le le_rfl) 2) (sq_nonneg _)
        (Nat.cast_nonneg _)
      _ = _ := by ring
  have hc : 1 + 2 * limit (2*d₀^2) ≤ 3*(d₀:ℝ)^11 := by
    linarith only [hh,one_le_pow₀ (n:=11) h.real_one]
  have := limit_nn (2*d₀^2)
  calc
    _ ≤ 2 * (3 * (d₀:ℝ)^11) * d₀^11 := mul_le_mul
      (mul_le_mul_of_nonneg_left hc (by norm_num)) hh this (by positivity)
    _ = 6*(d₀:ℝ)^22 := by ring
    _ ≤ (d₀:ℝ)*d₀^22 := mul_le_mul_of_nonneg_right
      (le_trans (by norm_num) h.real_high) (by positivity)
    _ = _ := by ring

end Near

end Cell
end AlternatingHeight.Point
