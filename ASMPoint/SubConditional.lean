module

public import ASMPoint.SubGrowth

/-! Reading a shifted label conditionally on a tile. Its expected absolute displacement is the correlation with the sign of that conditional increment. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ASM.Paper.Surface Finset
open scoped Topology Classical BigOperators
namespace AlternatingHeight.Point.Cell.Sublinear
open Heat Contour Moves Embed SmoothGrid Green

open Medium

variable {W : Background} {ω : Ultrafilter ℕ} {z : Plane} {k n r D : ℕ}
  {α : Fin k → Weights} {Q : Fin k → Field W} {F : Obs W} {ε : ℝ}

def moved (α : Fin k → Weights) (Q : Fin k → Field W) (t : Lattice) : Obs W :=
  fun n X => (∑ i, α i n X.1 * Descend.label (Q i n) X.2 (X.1+t)) / sigma α n X.1

def offsetRead (α : Fin k → Weights) (Q : Fin k → Field W) (t : Lattice) : Obs W :=
  fun n X => moved α Q t n X - datum α Q n X

theorem law_at (W : Background) (α : Fin k → Weights) (D n : ℕ)
    (F : Frame (W n) → ℝ) :
    (mixture W α D n).law F =
      ∑ p ∈ (mixture W α D n).sites, sigma α n p * 𝔼 x, F (p,x) := by
  rw [Ensemble.law_sum]
  apply sum_congr rfl
  intro p _
  dsimp only [mixture]
  rw [Fintype.expect_eq_sum_div_card,← mul_div_assoc,div_mul_eq_mul_div]

theorem law_at_full (hi : ∀ p, 0 < sigma α n p → p ∈ (mixture W α D n).sites)
    (F : Frame (W n) → ℝ) :
    (mixture W α D n).law F =
      ∑ p ∈ sites n, sigma α n p * 𝔼 x, F (p,x) := by
  rw [law_at]
  apply sum_subset (fun _ hp => (mem_mixture.mp hp).1)
  intro p _ hp
  rw [le_antisymm (not_lt.mp (mt (hi p) hp)) (sigma_nn ..),zero_mul]

theorem law_response (hi : ∀ p, 0 < sigma α n p → p ∈ (mixture W α D n).sites)
    (Q : Fin k → Field W) (t : Lattice) (F : Obs W) :
    (mixture W α D n).law (fun X => F n X * offsetRead α Q t n X) =
      ∑ i, correlate (α i) (Q i) t F n := by
  rw [law_at_full hi]
  simp only [correlate]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro p _
  by_cases hp : sigma α n p = 0
  · simp only [hp,zero_mul,sigma_zero.mp hp,sum_const_zero]
  simp only [difference,dual,← expect_sub_distrib,mul_expect,← expect_sum_comm]
  apply expect_congr rfl
  intro x _
  simp only [offsetRead,moved,datum,← sub_div,← sum_sub_distrib]
  rw [← mul_div_assoc,mul_div_cancel₀ _ hp,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

def signedUnit (u : ℝ) := if 0 ≤ u then (1:ℝ) else -1

theorem signedUnit_mul (u : ℝ) : signedUnit u * u = |u| := by
  unfold signedUnit
  split
  · rw [one_mul,abs_of_nonneg ‹0 ≤ u›]
  · rw [neg_one_mul,abs_of_neg (lt_of_not_ge ‹¬0 ≤ u›)]

def vote (α : Fin k → Weights) (D r : ℕ) (U : Obs W) : Obs W :=
  fun n X => signedUnit ((mixture W α D n).conditional r X (U n))

theorem vote_unit (α : Fin k → Weights) (D r : ℕ) (U : Obs W) :
    UnitTest (vote α D r U) := by
  refine ⟨⟨r+1,fun n X Y h => ?_⟩,fun n X => ?_⟩
  · simp only [vote,Ensemble.conditional,Ensemble.total,Ensemble.group_eq h]
  · unfold vote signedUnit
    split <;> norm_num

theorem vote_pair (α : Fin k → Weights) (D r : ℕ) (U : Obs W) (n : ℕ) :
    (mixture W α D n).law (fun X => |(mixture W α D n).conditional r X (U n)|) =
      (mixture W α D n).law (fun X => vote α D r U n X * U n X) := by
  have h (X : Frame (W n)) (_ : X ∈ (mixture W α D n).space) :
      ∀ Y ∈ (mixture W α D n).group r X, vote α D r U n X = vote α D r U n Y :=
    fun Y hy => by
      simp only [vote,Ensemble.conditional,Ensemble.total,Ensemble.group_eq (Ensemble.mem.mp hy).2]
  rw [← Ensemble.law_pair _ r _ _ h]
  exact Ensemble.law_congr fun _ _ => (signedUnit_mul _).symm

end AlternatingHeight.Point.Cell.Sublinear
