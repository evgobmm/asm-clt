module

public import ASMPoint.Injury

/-! Summing local polynomial costs over roots of active rises. -/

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
variable {R : ℕ}

variable {L j : ℕ} {C c : ℝ}

def atRoot (x : States W) (p : Lattice) :=
   univ.filter fun e : Rises W => e.lo = x ∧ root e = p

theorem mem_atRoot : e ∈ atRoot a p ↔ e.lo = a ∧ root e = p :=
  mem_filter.trans (and_iff_right (mem_univ e))

theorem root_subset (a : States W) (p) : atRoot a p ⊆ Edge.cluster a p 1 := by
  intro e he
  obtain ⟨h,rfl⟩ := mem_atRoot.mp he
  exact Edge.mem_cluster.mpr ⟨.inl h,_,rooted _,square_center ..⟩

theorem roots_le (hL : 0 < L) (a : States W) (p) :
    (#(atRoot a p) : ℝ) ≤ Edge.load L a.val p :=
  (Nat.cast_le.mpr (card_le_card (root_subset a p))).trans
    ((Edge.Close.refl _).card_load hL one_pos (one_le_pow₀ (budget_high hL _ _)))

theorem polynomial_cost (hL : 0 < L) (X : Frame W) (R j) :
    ∑ e ∈ active X R, loadAt L e ^ j ≤
      ∑ y ∈ Sweep.square X.1 R, Edge.load L X.2.val y ^ (j+1) := by
  have cover : active X R ⊆ (Sweep.square X.1 R).biUnion (atRoot X.2) :=
    fun e he => mem_biUnion.mpr ⟨root e,(mem_active.mp he).2.1,
      mem_atRoot.mpr ⟨(mem_active.mp he).1,rfl⟩⟩
  have hn (e : Rises W) : 0 ≤ loadAt L e ^ j := by unfold loadAt Edge.load; positivity
  have dis : (↑(Sweep.square X.1 R) : Set Lattice).PairwiseDisjoint (atRoot X.2) := by
    intro i _ j _ hij
    exact disjoint_left.mpr fun e hi hj => hij
      ((mem_atRoot.mp hi).2.symm.trans (mem_atRoot.mp hj).2)
  refine (sum_le_sum_of_subset_of_nonneg cover (fun e _ _ => hn e)).trans ?_
  rw [sum_biUnion dis]
  apply sum_le_sum
  intro y _
  have h (e) (he : e ∈ atRoot X.2 y) : loadAt L e ^ j = Edge.load L X.2.val y ^ j := by
    obtain ⟨ha,hb⟩ := mem_atRoot.mp he
    rw [loadAt,ha,hb]
  rw [sum_congr rfl h,sum_const,nsmul_eq_mul,pow_succ']
  exact mul_le_mul_of_nonneg_right (roots_le hL _ _) (by unfold Edge.load; positivity)

def area (R : ℕ) : ℝ := ((2:ℝ)*R+1)^2
theorem area_pos (R) : 0 < area R := by unfold area; positivity
theorem area_eq (p : Lattice) (R) : (#(Sweep.square p R) : ℝ) = area R := by
  rw [Triangle.card_square,area]
  push_cast
  rfl

theorem polynomial_avg (hL : 0 < L) (ht : ∀ y ∈ Sweep.square p R, Edge.RunTail (sites n) W y L C c)
    (j : ℕ) :
    (𝔼 a : States W, ∑ e ∈ active (p,a) R, loadAt L e ^ j) ≤
    area R * Edge.budgetCost L (12*(j+1)) C c := by
  refine (expect_le_expect (fun a _ => polynomial_cost hL (p,a) R j)).trans ?_
  dsimp only
  rw [expect_sum_comm]
  refine (sum_le_sum (fun y hy => (ht y hy).load_moment (j+1))).trans_eq ?_
  rw [sum_const,nsmul_eq_mul,area_eq]

end Cell
end AlternatingHeight.Point
