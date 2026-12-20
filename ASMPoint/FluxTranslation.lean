module

public import ASMPoint.FluxTotals

/-! Moving a signed sampling weight by a fixed lattice displacement.
Cauchy–Schwarz uses the full marked energy only once. -/

@[expose] public section
noncomputable section

open Filter ASM.Paper.Surface Finset
open scoped Topology Classical BigOperators
namespace AlternatingHeight.Point.Cell
open Heat Contour Moves Green

namespace Centering
open Sublinear

variable {n k r R L D : ℕ} {V : ASM n} {W : Background} {ω : Ultrafilter ℕ}
  {z : Plane} {α : Fin k → Weights} {Q : Fin k → Field W} {P : Plan} {κ : ℝ}
  {h t : Lattice} {b : Field W} {A : Ensemble V} {e f : Rises V}
variable {C M : ℝ} {q : Labels V}

def signed (L : ℕ) (g : Lattice → ℝ) (h : Lattice) (b q : Labels V) :=
  (∑ e, ∑ f, g (root e) * (q e - q f) * finiteLink L h b e f) /
    (Fintype.card (States V) : ℝ)

theorem signed_term {b : Labels V}
    (hb : FitsPair L e f → |testDiff h b e f| ≤ C) (u v : ℝ) :
    (u*v*finiteLink L h b e f)^2 ≤
      u^2 * capacity L e f * (bond e f * v^2 * C^2) := by
  rw [link_formula]
  by_cases hf : FitsPair L e f
  · have hc := capacity_nn L e f
    have ht := pow_le_pow_left₀ (abs_nonneg _) (hb hf) 2
    rw [sq_abs] at ht
    calc
      _ = u^2 * capacity L e f * (capacity L e f * v^2 * (testDiff h b e f)^2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul
        (mul_le_mul_of_nonneg_right (capacity_le ..) (sq_nonneg _)) ht (sq_nonneg _)
        (mul_nonneg (bond_nn ..) (sq_nonneg _))) (mul_nonneg (sq_nonneg _) hc)
  simp [capacity_zero hf]

theorem signed_square
    (hq : marked V q ≤ M * Fintype.card (States V))
    {b : Labels V} (hb : ∀ e f, FitsPair L e f → |testDiff h b e f| ≤ C)
    (g : Lattice → ℝ) :
    (signed L g h b q)^2 ≤
      (roomBound L (rowSize L) * ∑ p ∈ sites n, (g p)^2) * (2*M*C^2) := by
  have hk := mul_le_mul_of_nonneg_right (Taylor.graph_bounds hq).1 (sq_nonneg C)
  simp only [div_mul_eq_mul_div,sum_mul] at hk
  apply le_trans _ (mul_le_mul (capacity_sum L g V) hk
    (div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
      mul_nonneg (mul_nonneg (bond_nn ..) (sq_nonneg _)) (sq_nonneg _)) (Nat.cast_nonneg _))
    (mul_nonneg (roomBound_nn L (rowSize_pos _).le) (sum_nonneg fun _ _ => sq_nonneg _)))
  apply Taylor.divided_square
  have h₁ (e f : Rises V) := mul_nonneg (sq_nonneg (g (root e))) (capacity_nn L e f)
  have h₂ (e f : Rises V) := mul_nonneg (mul_nonneg (bond_nn e f) (sq_nonneg (q e-q f)))
    (sq_nonneg C)
  apply sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun e _ => sum_nonneg fun f _ => h₁ e f)
    (fun e _ => sum_nonneg fun f _ => h₂ e f)
  intro e _
  exact sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun f _ => h₁ e f) (fun f _ => h₂ e f)
    (fun f _ => signed_term (hb e f) _ _)

theorem signed_limit {g : Weights} {q : Field W}
    (hω : (ω : Filter ℕ) ≤ atTop) (hq : Modest ω q) (L : ℕ) (h : Lattice)
    (hb : Cell.Local b) (hg : Tiny g) :
    Tendsto (fun n => signed L (g n) h (b n) (q n)) (ω : Filter ℕ) (𝓝 0) := by
  obtain ⟨M,hM,hm⟩ := hq.energy
  obtain ⟨C,hC,hc⟩ := Sublinear.coefficient L h hb
  have hz : Tendsto (fun n => ∑ p ∈ sites n, (g n p)^2) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hg (ε/2) (half_pos hε)] with n hn
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (sum_nonneg fun _ _ => sq_nonneg _)]
    exact (hn _).trans_lt (half_lt_self hε)
  have hu := ((hz.const_mul (roomBound L (rowSize L))).mul_const (2*M*C^2)).mono_left hω
  rw [mul_zero,zero_mul] at hu
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hm,hu.eventually_lt_const (pow_pos hε 2)] with n hn ht
  rw [Real.dist_eq,sub_zero,← Real.sqrt_sq_eq_abs,Real.sqrt_lt' hε]
  exact (signed_square hn (hc n) _).trans_lt ht

end Centering
end AlternatingHeight.Point.Cell
