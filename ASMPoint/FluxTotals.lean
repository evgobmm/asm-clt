module

public import ASMPoint.FluxExpansion
public import ASMPoint.SubLinkRow

/-! A bounded row supported on short rises gives a bounded observation
at each root. -/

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

variable {C : ℝ} {F : Labels V}

def roomBound (L : ℕ) (C : ℝ) := (roomSize L : ℝ) * C

theorem roomBound_nn (L : ℕ) (hc : 0 ≤ C) : 0 ≤ roomBound L C :=
  mul_nonneg (Nat.cast_nonneg _) hc

theorem total_at (hc : 0 ≤ C) (hs : ∀ e, L < #e.support → F e = 0) (hf : ∀ e, F e ≤ C)
    (x : States V) (p : Lattice) :
    ∑ e ∈ atRoot x p, F e ≤ roomBound L C := by
  let S := (atRoot x p).filter fun e => #e.support ≤ L
  have hin : S ⊆ atRoot x p := filter_subset (fun e : Rises V => #e.support ≤ L) _
  have hsub : S ⊆ room (p,x) L := by
    intro e he
    obtain ⟨hh,hl⟩ := mem_filter.mp he
    obtain ⟨h₁,h₂⟩ := mem_atRoot.mp hh
    rw [← h₁,← h₂]
    exact mem_room.mpr (short_inside hl)
  rw [← sum_subset hin (fun e he h => hs e (lt_of_not_ge
    (fun hx => h (mem_filter.mpr ⟨he,hx⟩))))]
  apply (sum_le_sum fun e _ => hf e).trans
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr ((card_le_card hsub).trans (room_size ..))) hc

theorem mean_at (hc : 0 ≤ C) (hs : ∀ e, L < #e.support → F e = 0)
    (hf : ∀ e, |F e| ≤ C) (p : Lattice) :
    |𝔼 x : States V, ∑ e ∈ atRoot x p, F e| ≤ roomBound L C := by
  exact (abs_expect_le ..).trans (expect_le univ_nonempty fun x _ =>
    (abs_sum_le_sum_abs ..).trans (total_at (F:=fun e => |F e|) hc
      (fun e he => by rw [hs e he,_root_.abs_zero]) hf x p))

theorem total (g : Lattice → ℝ) (hg : ∀ p, 0 ≤ g p) (hc : 0 ≤ C)
    (hs : ∀ e, L < #e.support → F e = 0) (hf : ∀ e, F e ≤ C) :
    (∑ e, g (root e) * F e) / Fintype.card (States V) ≤
      roomBound L C * ∑ p ∈ sites n, g p := by
  rw [Taylor.roots_sum,sum_div,mul_sum]
  refine sum_le_sum fun p _ => ?_
  rw [← Fintype.expect_eq_sum_div_card,mul_comm (roomBound L C)]
  apply expect_le univ_nonempty
  intro x _
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (total_at hc hs hf x p) (hg p))
  rw [mul_sum]
  exact sum_le_sum fun e he => (congrArg (· * F e)
    (congrArg g (mem_atRoot.mp he).2)).le

theorem capacity_sum (L : ℕ) (g : Lattice → ℝ) (V : ASM n) :
    (∑ e : Rises V, ∑ f, g (root e)^2 * capacity L e f) / Fintype.card (States V) ≤
      roomBound L (rowSize L) * ∑ p ∈ sites n, (g p)^2 := by
  have hs (e : Rises V) (he : L < #e.support) : ∑ f, capacity L e f = 0 :=
    sum_eq_zero fun _ _ => capacity_zero fun h => he.not_ge h.1
  have ht := total (V:=V) (L:=L) (F:=fun e => ∑ f, capacity L e f) (fun p => (g p)^2)
    (fun _ => sq_nonneg _) (rowSize_pos L).le hs (capacity_row L)
  simp only [mul_sum] at ht ⊢
  exact ht

end Centering
end AlternatingHeight.Point.Cell
