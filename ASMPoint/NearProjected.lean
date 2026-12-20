module

public import ASMPoint.NearSquare
public import ASMPoint.NearLaw

/-! Local projected energy at the common averaging center. -/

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
open Charges Sublinear
variable {d₀ a₀ : ℕ}

theorem kept_bounded (ha : 0 < a₀) (d₀ : ℕ) :
    Bounded (kept (W:=W) a₀ d₀) (d₀^2) (ceilingMass d₀) :=
  ⟨kept_nn a₀ d₀,kept_limit ha d₀,fun _ _ h => kept_info ha h⟩

theorem Cut.fee_le (h : Cut d₀ R) : fee (d₀^2) (ceilingMass d₀) ≤ R := by
  have h' : ceilingMass d₀ ≤ (d₀:ℝ)^37 := by
    rw [ceilingMass,pow_succ' _ 36]
    exact mul_le_mul_of_nonneg_right (le_trans (by norm_num) h.real_high) (by positivity)
  have hm := h.area_le (l:=d₀^2) (by omega)
  calc
    _ ≤ (d₀:ℝ)^37 * d₀ * d₀^5 * d₀^23 :=
      mul_le_mul (mul_le_mul (mul_le_mul h' (le_trans (by norm_num) h.real_high)
        (by norm_num) (by positivity)) hm (area_pos _).le
        (by positivity)) h.size_le (size_nn _) (by positivity)
    _ = (d₀:ℝ)^66 := by ring
    _ ≤ _ := by exact_mod_cast h.pow_le (i:=66) (by decide)

theorem threshold (hκ : 0 < κ) :
    ∀ᶠ R : ℕ in atTop, ∀ P : Plan, Tuned P κ → P.R = R → (R:ℝ) ≤ P.m := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1 / κ))]
    with R h P ht hR
  rw [ht.floor,hR]
  have hh := (div_le_iff₀' hκ).mp h
  apply le_trans (le_mul_of_one_le_left (Nat.cast_nonneg _) hh)
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hκ.le
  unfold area
  nlinarith [Nat.cast_nonneg (α:=ℝ) R]

theorem row_law (ha : 0 < a₀) (hd : Cut d₀ P.R) (ht : (P.R:ℝ) ≤ P.m)
    (hR : 2*P.R ≤ r) (hr : r ≤ A.D) (hh : Ensemble.BySite H) :
    A.law (fun X => ∑ e ∈ active X P.R, row a₀ d₀ P A r H X.1 e) ≤
      2 * A.law (fun X => insideCost X P.R r (A.project r H X)) +
      2 * A.law (fun X => movement P X r (A.project r H X)) := by
  have hL : P.R + d₀^2 ≤ r := by have := hd.pow_le (i:=2) (by decide); omega
  have hm := mismatch_law hR hL hr hh (kept_bounded ha d₀) (ceiling_nn _)
  have hc : fee (d₀^2) (ceilingMass d₀) / P.m ≤ 1 :=
    (div_le_one P.pos).mpr (hd.fee_le.trans ht)
  have hv : 0 ≤ A.law (fun X => movement P X r (A.project r H X)) :=
    sum_nonneg fun X hx => mul_nonneg (Ensemble.weight_pos hx).le (sum_nonneg fun u _ =>
      div_nonneg (mul_nonneg (mass_pos ..).le (variation_nn ..)) ((net W).len_pos _).le)
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (hm.trans (mul_le_of_le_one_left hv hc)) (by norm_num : (0:ℝ) ≤ 2)))
  rw [← Ensemble.law_mul,← Ensemble.law_mul,← Ensemble.law_add]
  refine Ensemble.law_le fun X _ => ?_
  rw [insideCost,mismatch,mul_sum,mul_sum,← sum_add_distrib]
  exact sum_le_sum fun _ he => split_row ha he hL A H

end Near

end Cell
end AlternatingHeight.Point
