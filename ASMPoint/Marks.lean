module

public import ASMPoint.Fourth
public import ASMCLT.Heat.SpatialBoardCell

/-! Control of the reading error across all lengths. Weighting the finite splitting
estimate by h⁻⁶ gives a telescoping bound with no logarithmic loss. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ASM.Paper.Surface Finset
open scoped Topology Classical BigOperators
namespace AlternatingHeight.Point
open Heat Contour Moves Descend

variable {n : ℕ} {W : ASM n}

private theorem telescope (k : ℕ) :
    64 * ((k:ℝ)+1)^4 / ((k:ℝ)+1)^6 ≤
      128 * ((1 - 1/((k:ℝ)+1+1)) - (1 - 1/((k:ℝ)+1))) := by
  have h : 64 / ((k:ℝ)+1)^2 ≤
      128 * ((1 - 1/((k:ℝ)+1+1)) - (1 - 1/((k:ℝ)+1))) := by
    field_simp
    linarith [Nat.cast_nonneg (α := ℝ) k]
  exact (show _ = 64 / ((k:ℝ)+1)^2 by field_simp).le.trans h

theorem by_length {ι : Type} (S : Finset ι) (d : ι → ℕ) (L : ι → ℝ) (C : ℝ)
    (hd : ∀ i ∈ S, 0 < d i) (hC : 0 ≤ C)
    (h : ∀ (k : ℕ) (T : Finset ι), T ⊆ S → (∀ i ∈ T, d i ≤ k) →
      (∑ i ∈ T, L i) ≤ 64 * (k:ℝ)^4 * C)
    (N : ℕ) (hN : ∀ i ∈ S, d i ≤ N) :
    (∑ i ∈ S, L i / (d i:ℝ)^6) ≤ 128 * C := by
  have hh (k : ℕ) : (∑ i ∈ S with d i ≤ k, L i / (d i:ℝ)^6) ≤
      128 * (1 - 1/((k:ℝ)+1)) * C := by
    induction k with
    | zero =>
      have he : (S.filter (fun i => d i ≤ 0)) = ∅ := by
        ext i
        simp only [mem_filter,notMem_empty,iff_false]
        exact fun hi => (hd i hi.1).not_ge hi.2
      rw [he]; simp
    | succ k ih =>
      let U := {i ∈ S | d i ≤ k+1}
      let T := {i ∈ S | d i = k+1}
      have h₁ : U.filter (fun i => d i ≤ k) = S.filter (fun i => d i ≤ k) := by
        ext i
        by_cases hi : i ∈ S <;> simp [U,hi]; omega
      have h₂ : U.filter (fun i => ¬ d i ≤ k) = T := by
        ext i
        by_cases hi : i ∈ S <;> simp [U,T,hi]; omega
      have he : (∑ i ∈ T, L i / (d i:ℝ)^6) = (∑ i ∈ T, L i) / (↑(k+1:ℕ):ℝ)^6 := by
        rw [sum_div]
        apply sum_congr rfl
        intro i hi
        rw [(mem_filter.mp hi).2]
      rw [← sum_filter_add_sum_filter_not U (fun i => d i ≤ k),h₁,h₂,he]
      have hT := h (k+1) T (filter_subset _ _) (fun i hi => (mem_filter.mp hi).2.le)
      apply (add_le_add ih (div_le_div_of_nonneg_right hT (by positivity))).trans
      push_cast
      rw [mul_div_right_comm _ C]
      linarith only [mul_le_mul_of_nonneg_right (telescope k) hC]
  specialize hh N
  rw [filter_true_of_mem hN] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by norm_num)
    (sub_le_self _ (by positivity))) hC)

theorem all_marks (q : Rises W → ℝ) (p : Lattice) (hq : 0 ≤ marked W q) :
    (∑ e : Rises W with p ∈ e.support, (net W).mass e *
      (q e - label q e.lo p)^2 / (#e.support:ℝ)^6) ≤ 128 * marked W q := by
  refine by_length _ (fun e : Rises W => #e.support)
    (fun e => (net W).mass e * (q e - label q e.lo p)^2) _
    (fun e _ => e.support_pos) hq ?_ n (fun e _ => e.support_bound)
  intro k T hT hk
  exact SpatialBoard.mark_error q (fun _ => p) (fun e he => (mem_filter.mp (hT he)).2) hk

end AlternatingHeight.Point
