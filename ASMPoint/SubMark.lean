module

public import ASMPoint.SubAnchor

/-! All roots can be charged simultaneously to the marked energy. This avoids a factor equal to the number of possible sampling sites. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ASM.Paper.Surface Finset
open scoped Topology Classical BigOperators
namespace AlternatingHeight.Point.Cell.Sublinear
open Heat Contour Moves Embed SmoothGrid Green

variable {n : ℕ} {V : ASM n}

def charge (q : Labels V) (e : Rises V) :=
  (net V).mass e * (q e - Descend.label q e.lo (root e))^2 / ((net V).len e)^6

def rootCharge (q : Labels V) (t : Lattice) (X : Frame V) :=
  ∑ e ∈ atRoot X.2 (X.1+t), charge q e

theorem charge_nn (q : Labels V) (e : Rises V) : 0 ≤ charge q e :=
  div_nonneg (mul_nonneg (mass_nn _) (sq_nonneg _)) (pow_nonneg ((net V).len_pos _).le _)

theorem charge_sum (q : Labels V) : ∑ e, charge q e ≤ 128 * marked V q := by
  have hq : 0 ≤ marked V q :=
    (net V).form_nonneg _ _ (fun i => ((rates V).coeff_pos i).le) q
  simp only [charge,(Edge.bulk_four V).len]
  refine by_length _ (fun e : Rises V => #e.support)
    (fun e => (net V).mass e * (q e - Descend.label q e.lo (root e))^2) _
    (fun e _ => e.support_pos) hq ?_ n (fun e _ => e.support_bound)
  intro k T _ hk
  exact SpatialBoard.mark_error q root (fun e _ => rooted e) hk

theorem atRoot_sum (p : Lattice) (f : Labels V) :
    (∑ x : States V, ∑ e ∈ atRoot x p, f e) =
      ∑ e, if root e = p then f e else 0 := by
  simp only [atRoot,sum_filter,ite_and]
  rw [sum_comm]
  simp

theorem rootCharge_sum (S : Finset Lattice) (q : Labels V) (t : Lattice) :
    (∑ p ∈ S, 𝔼 x, rootCharge q t (p,x)) ≤ 128 * marked V q / Fintype.card (States V) := by
  simp only [rootCharge,Fintype.expect_eq_sum_div_card,atRoot_sum,← sum_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply le_trans _ (charge_sum q)
  rw [sum_comm]
  apply sum_le_sum
  intro e _
  simp only [← sub_eq_iff_eq_add,sum_ite_eq]
  split
  · exact le_rfl
  exact charge_nn ..

variable {W : Background} {z : Plane} {k : ℕ} {α : Fin k → Weights}

theorem pile_bound (hz : z ∈ liquid) (ha : ∀ i, Medium.Weight z (α i)) (W : Background)
    (j m : ℕ) :
    ∃ B > (0:ℝ), ∀ t : Lattice, ∀ D : ℕ, ∀ᶠ n in atTop,
      (mixture W α D n).law (fun X => pile X t j ^ m) ≤ B := by
  obtain ⟨A,C,c,_,_,_,ht⟩ := nearby_runs hz ha W
  obtain ⟨M,hM,hs⟩ := active_bound ha
  let K := max 1 (4^m * (8^m * Edge.budgetCost A ((2+(j+1))*m) C c))
  have hK : 0 < K := lt_max_of_lt_left one_pos
  refine ⟨M*K,mul_pos hM hK,fun t D => ?_⟩
  filter_upwards [hs,ht t,mixture_full ha W D] with n hn hu hi
  rw [law_at_full hi]
  apply le_trans _ (mul_le_mul_of_nonneg_right hn hK.le)
  rw [sum_mul]
  apply sum_le_sum
  intro p _
  by_cases hp : sigma α n p = 0
  · rw [hp,zero_mul,zero_mul]
  exact mul_le_mul_of_nonneg_left ((pile_moment (hu p hp) _ _).trans (le_max_right ..))
    (sigma_nn ..)

end AlternatingHeight.Point.Cell.Sublinear
