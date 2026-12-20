module

public import ASMPoint.NearCut
public import ASMPoint.FluxOmitted

/-! Truncating the noncommuting interactions by a local run bound. -/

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

def kept (a₀ d₀ : ℕ) (e f : Rises W) :=
  if Edge.budget a₀ e.lo.val (root e) ≤ d₀ then nearby e f else 0

theorem kept_nn (a₀ d₀ : ℕ) (e f : Rises W) : 0 ≤ kept a₀ d₀ e f :=
  ite_nonneg (nearby_nn ..) le_rfl

theorem kept_limit (ha : 0 < a₀) (d₀ : ℕ) (e : Rises W) :
    ∑ f, kept a₀ d₀ e f ≤ ceilingMass d₀ := by
  by_cases hx : Edge.budget a₀ e.lo.val (root e) ≤ d₀
  · simp only [kept,ite_eq_left hx]
    exact (nearby_le ha e).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hx) _) (by norm_num))
  simpa only [kept,ite_eq_right hx,sum_const_zero] using ceiling_nn d₀

theorem kept_ok (h : kept a₀ d₀ e f ≠ 0) :
    Edge.budget a₀ e.lo.val (root e) ≤ d₀ ∧ ¬ Remote e f ∧
    0 < bond e f ∧ kept a₀ d₀ e f = bond e f := by
  have h₁ : Edge.budget a₀ e.lo.val (root e) ≤ d₀ := by
    by_contra hh
    exact h (ite_eq_right hh)
  have h₂ : ¬LocalBond.atHome e f := by
    intro hh
    apply h
    rw [kept,ite_eq_left h₁,nearby,ite_eq_left hh]
  have h₃ : kept a₀ d₀ e f = bond e f := by
    rw [kept,ite_eq_left h₁,nearby,ite_eq_right h₂]
  exact ⟨h₁,fun hr => h₂ (.inr hr),(bond_nn ..).lt_of_ne (h₃ ▸ h.symm),h₃⟩

theorem kept_shield (ha : 0 < a₀) (h : kept a₀ d₀ e f ≠ 0) :
    Shield (origin e) (d₀^2) e :=
  of_budget ha (core_origin _ _) (rooted e)
    (square_sub _ (Nat.pow_le_pow_left (kept_ok h).1 _))

theorem kept_info (ha : 0 < a₀) (h : kept a₀ d₀ e f ≠ 0) :
    #e.support ≤ d₀^2 ∧ Junction (origin e) (d₀^2) e f := by
  obtain ⟨h₁,h₂,h₃,-⟩ := kept_ok h
  exact ⟨(Nat.cast_le (α:=ℝ)).mp (size_le ha e) |>.trans
    (h₁.trans (le_self_pow₀ ((budget_high ha _ _).trans h₁) (by decide))),
    (junction (kept_shield ha h) h₃).resolve_right h₂⟩

theorem kept_inner (ha : 0 < a₀) (he : e ∈ active X R)
    (hL : R + d₀^2 ≤ r) (h : kept a₀ d₀ e f ≠ 0) :
    Inside X r f ∧ kept a₀ d₀ e f = innerLink X r e f := by
  have hm := kept_info ha h
  have hf := FitsPair.see (f:=f) ⟨hm.1,hm.2.1⟩ he hL
  refine ⟨hf,(kept_ok h).2.2.2.trans (Shield.inner ?_ hf).symm⟩
  apply of_budget ha _ (rooted e)
  · intro p hp
    exact subdomain (mem_active.mp he).2.1 hL
      (square_sub _ (Nat.pow_le_pow_left (kept_ok h).1 _) hp)
  rw [(mem_active.mp he).1]
  exact core_origin _ _

end Near

end Cell
end AlternatingHeight.Point
