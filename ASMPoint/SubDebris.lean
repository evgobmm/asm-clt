module

public import ASMPoint.SubCost
public import ASMPoint.VariationCost
public import ASMPoint.Harm
public import ASMPoint.SubPrimitive

/-! Changes that create or destroy anchors have total expected squared cost of order the sampling area. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ASM.Paper.Surface Finset
open scoped Topology Classical BigOperators
namespace AlternatingHeight.Point.Cell
open Heat Contour Moves Embed SmoothGrid Green

open Sublinear

variable {n k R D r L : ℕ} {V : ASM n} {W : Background} {ω : Ultrafilter ℕ}
  {z : Plane} {p : Lattice} {C c : ℝ} {α : Fin k → Weights} {Q : Fin k → Field W}

theorem debris_harm (p : Lattice) (R r : ℕ) (V : ASM n) :
    ∑ x : States V, debris (p,x) R r ≤ harm p R V := by
  have h (x : States V) : within (p,x) r ⊆ univ.filter (fun u : Rises V => u.lo = x) :=
    fun _ hu => mem_filter.mpr ⟨mem_univ _,(mem_within.mp hu).1⟩
  apply (sum_le_sum (s:=univ) fun x _ =>
    sum_le_sum_of_subset_of_nonneg (f:=fun u => damage p R u ^ 2)
      (h x) (fun _ _ _ => sq_nonneg _)).trans_eq
  simp only [sum_filter]
  rw [sum_comm]
  simp [harm]

theorem debris_at (hL : 0 < L)
    (ht : ∀ y ∈ Sweep.square p R, Edge.RunTail (sites n) V y L C c) (r : ℕ) :
    (𝔼 x : States V, debris (p,x) R r) ≤
      area R * (64 * Edge.budgetCost L (12*(4+1)) C c) := by
  have h := (debris_harm p R r V).trans (harm_bound hL p R V)
  have h' := div_le_div_of_nonneg_right h
    (show 0 ≤ (Fintype.card (States V):ℝ) by positivity)
  rw [mul_div_assoc,← Fintype.expect_eq_sum_div_card,← Fintype.expect_eq_sum_div_card] at h'
  exact h'.trans ((mul_le_mul_of_nonneg_left (polynomial_avg hL ht 4)
    (by norm_num : (0:ℝ) ≤ 64)).trans_eq (by ring))

theorem local_debris (hp : Cluster ω z α Q) :
    ∃ M > (0:ℝ), ∀ R : ℕ, ∀ᶠ n in atTop, ∀ p, sigma α n p ≠ 0 → ∀ r,
      (𝔼 x : States (W n), debris (p,x) R r) ≤ area R * M := by
  cases isEmpty_or_nonempty (Fin k) with
  | inl h =>
    exact ⟨1,one_pos,fun _ => Eventually.of_forall fun _ _ hσ =>
      False.elim (hσ (by simp [sigma]))⟩
  | inr h =>
    obtain ⟨L,C,c,hL,_,_,ht⟩ :=
      nearby_runs (hp (Classical.choice h)).weight.wet (fun i => (hp i).weight) W
    refine ⟨max 1 (64 * Edge.budgetCost L (12*(4+1)) C c),
      lt_max_of_lt_left one_pos,fun R => ?_⟩
    filter_upwards [(Sweep.square 0 R).eventually_all.mpr fun t _ => ht t] with n hn p hs r
    have hu (y) (hy : y ∈ Sweep.square p R) :
        Edge.RunTail (sites n) (W n) y L C c := by
      have hh := hn (y-p) (by simpa [radius] using hy) p hs
      rwa [add_sub_cancel] at hh
    exact (debris_at hL hu r).trans (mul_le_mul_of_nonneg_left
      (le_max_right ..) (area_pos R).le)

theorem law_debris (hp : Cluster ω z α Q) :
    ∃ M > (0:ℝ), ∀ R : ℕ, ∀ᶠ n in atTop, ∀ D r,
      (mixture W α D n).law (fun X => debris X R r) ≤ area R * M := by
  obtain ⟨M,hM,hm⟩ := local_debris hp
  obtain ⟨B,hB,hb⟩ := active_bound (fun i => (hp i).weight)
  refine ⟨B*M,mul_pos hB hM,fun R => ?_⟩
  filter_upwards [hm R,hb] with n hn hu D r
  rw [law_at,mul_left_comm]
  have hs : (mixture W α D n).sites ⊆ sites n := fun _ h => (mem_mixture.mp h).1
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    ((sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => sigma_nn ..)).trans hu)
    (mul_pos (area_pos R) hM).le)
  rw [sum_mul]
  exact sum_le_sum fun p he =>
    mul_le_mul_of_nonneg_left (hn p (mem_mixture.mp he).2.1.ne' r) (sigma_nn ..)

end AlternatingHeight.Point.Cell
