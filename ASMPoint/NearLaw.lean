module

public import ASMPoint.NearChange
public import ASMPoint.SubLinkRow

/-! The total cost of changing both base fillings at every contributing link. -/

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

def mismatch (P : Plan) (A : Ensemble W) (r : ℕ) (H : Data W)
    (w : Rises W → Rises W → ℝ) (X : Frame W) :=
  ∑ e ∈ active X P.R, ∑ f, w e f *
    (centerData P A r H X f - primitive P A r H X f)^2

structure Bounded (w : Rises W → Rises W → ℝ) (L : ℕ) (Λ : ℝ) : Prop where
  nn : ∀ e f, 0 ≤ w e f
  row : ∀ e, ∑ f, w e f ≤ Λ
  localize : ∀ e f, w e f ≠ 0 → #e.support ≤ L ∧ Junction (origin e) L e f

def fee (L : ℕ) (Λ : ℝ) := Λ * 4 * area L * size L

theorem fee_nn (L) (ht : 0 ≤ Λ) : 0 ≤ fee L Λ := by
  have := size_nn L
  have := area_pos L
  unfold fee
  positivity

theorem mismatch_law (hR : 2*P.R ≤ r) (hL : P.R+L ≤ r)
    (hr : r ≤ A.D) (hh : Ensemble.BySite H)
    {w : Rises W → Rises W → ℝ} (hw : Bounded w L Λ) (hΛ : 0 ≤ Λ) :
    A.law (mismatch P A r H w) ≤ fee L Λ / P.m *
      A.law (fun X => movement P X r (A.project r H X)) := by
  let c := Λ * (4 * (area L / P.m))
  have hc : 0 ≤ c := mul_nonneg hΛ (mul_nonneg (by norm_num)
    (div_nonneg (area_pos _).le P.pos.le))
  refine le_trans (b:= c*A.law (fun X =>
    ∑ e ∈ active X P.R, portion P A r H L X.1 e)) ?_ ?_
  · rw [← Ensemble.law_mul]
    apply Ensemble.law_le
    intro X hx
    rw [mismatch,mul_sum]
    apply sum_le_sum
    intro e he
    let V := 4 * (area L / P.m) * portion P A r H L X.1 e
    have hv : 0 ≤ V := mul_nonneg (mul_nonneg (by norm_num)
      (div_nonneg (area_pos _).le P.pos.le)) (portion_nn ..)
    change _ ≤ Λ * (4 * (area L / P.m)) * _
    rw [mul_assoc Λ]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (hw.row e) hv)
    rw [sum_mul]
    apply sum_le_sum
    intro f _
    by_cases hw' : w e f = 0
    · simp only [hw',zero_mul,le_refl]
    have hp := hw.localize e f hw'
    exact mul_le_mul_of_nonneg_left (vertical hx hh hr hR he hL hp.1 hp.2) (hw.nn ..)
  refine (mul_le_mul_of_nonneg_left (portion_law P A r H L) hc).trans_eq ?_
  unfold c fee
  ring

open Sublinear

theorem capacity_bounded (L : ℕ) :
    Bounded (capacity (V:=W) L) L (rowSize L) := by
  refine ⟨capacity_nn L,capacity_row L,fun e f h =>
    ⟨(pair_of_capacity ((capacity_nn L e f).lt_of_ne h.symm)).1,capacity_junction h⟩⟩

theorem tuned_fee (hκ : 0 < κ) {C ε : ℝ} (he : 0 < ε) :
    ∀ᶠ R : ℕ in atTop, ∀ P : Plan, Tuned P κ → P.R = R → C / P.m ≤ ε := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (C / ε / κ))] with R h P hp hR
  have h' : C/ε/κ ≤ area P.R := h.trans (by
    rw [hR,area]
    nlinarith only [sq_nonneg (R:ℝ),Nat.cast_nonneg (α:=ℝ) R])
  rw [div_le_iff₀ P.pos,hp.floor]
  rw [div_le_iff₀ hκ,div_le_iff₀ he] at h'
  exact h'.trans_eq (by ring)

end Near

end Cell
end AlternatingHeight.Point
