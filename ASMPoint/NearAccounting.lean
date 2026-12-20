module

public import ASMPoint.NearNeighbors

/-! A bound on the multiplicity with which one internal move is used. -/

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

def ticket (P : Plan) (A : Ensemble W) (r : ℕ) (H : Data W) (p : Lattice)
    (u : Rises W) :=
  if u.support ⊆ Sweep.square p r then
    mass P (before p u) * variation P p (A.project r H (before p u)) u / (net W).len u
  else 0

theorem ticket_nn (P : Plan) (A : Ensemble W) (r : ℕ) (H : Data W) (p : Lattice)
    (u : Rises W) : 0 ≤ ticket P A r H p u :=
  ite_nonneg (div_nonneg (mul_nonneg (mass_pos ..).le (variation_nn ..))
    ((net W).len_pos u).le) le_rfl

theorem ticket_sum (P : Plan) (A : Ensemble W) (r : ℕ) (H : Data W) (p : Lattice) :
    ∑ u, ticket P A r H p u =
      ∑ x : States W, movement P (p,x) r (A.project r H (p,x)) := by
  have hh (x : States W) :
      movement P (p,x) r (A.project r H (p,x)) =
        ∑ u : Rises W, if u.lo = x then ticket P A r H p u else 0 := by
    rw [movement,within,sum_filter]
    apply sum_congr rfl
    intro u _
    by_cases h : u.lo = x
    · subst x
      simp only [ticket,before,true_and,ite_true]
    · simp [h]
  simp only [hh]
  rw [sum_comm]
  simp

def portion (P : Plan) (A : Ensemble W) (r : ℕ) (H : Data W)
    (L : ℕ) (p : Lattice) (e : Rises W) :=
  ∑ u : Rises W, if e ∈ fan L u then ticket P A r H p u else 0

theorem portion_nn (P : Plan) (A : Ensemble W) (r : ℕ) (H : Data W) (L : ℕ)
    (p : Lattice) (e : Rises W) : 0 ≤ portion P A r H L p e :=
  sum_nonneg fun _ _ => ite_nonneg (ticket_nn ..) le_rfl

theorem portion_le (hm : e ∈ fan L u) (P : Plan) (A : Ensemble W) (r : ℕ)
    (H : Data W) (p : Lattice) : ticket P A r H p u ≤ portion P A r H L p e := by
  rw [portion,← sum_filter]
  exact single_le_sum (f:=ticket P A r H p) (fun _ _ => ticket_nn ..)
    (mem_filter.mpr ⟨mem_univ _,hm⟩)

theorem portion_sum (P : Plan) (A : Ensemble W) (r : ℕ)
    (H : Data W) (L : ℕ) (p : Lattice) :
    ∑ e, portion P A r H L p e ≤
      size L * ∑ x : States W, movement P (p,x) r (A.project r H (p,x)) := by
  rw [← ticket_sum,mul_sum]
  unfold portion
  rw [sum_comm]
  apply sum_le_sum
  intro u _
  rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (fan_card L u) (ticket_nn ..)

theorem portion_law (P : Plan) (A : Ensemble W) (r : ℕ) (H : Data W) (L : ℕ) :
    A.law (fun X => ∑ e ∈ active X P.R, portion P A r H L X.1 e) ≤
      size L * A.law (fun X => movement P X r (A.project r H X)) := by
  rw [Ensemble.law_sum,Ensemble.law_sum,mul_sum]
  apply sum_le_sum
  intro p hp
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (A.pos _ hp).le
  refine le_trans ?_ (portion_sum P A r H L p)
  have hh (x : States W) : active (p,x) P.R ⊆ univ.filter (fun e : Rises W => e.lo = x) :=
    fun _ he => mem_filter.mpr ⟨mem_univ _,(mem_active.mp he).1⟩
  apply (sum_le_sum (s:=univ) fun x _ => sum_le_sum_of_subset_of_nonneg
    (f:=portion P A r H L p) (hh x) (fun _ _ _ => portion_nn ..)).trans_eq
  simp only [sum_filter]
  rw [sum_comm]
  simp

end Near

end Cell
end AlternatingHeight.Point
