module

public import ASMPoint.Assembly
public import ASMPoint.WeightedLaw
public import ASMPoint.Roster

/-! The local response and the two directional tests in the point limit. -/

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

variable {ω : Ultrafilter ℕ} {B : Background} {z : Plane}

def co (h p : Lattice) : ℝ := (h.1 : ℝ)*p.1 + (h.2 : ℝ)*p.2

def slope (a : Green.Weights) (Q : Field B) (h : Lattice) (n : ℕ) :=
  ∑ p ∈ sites n, a n p * (u (Q n) (p+h) - u (Q n) p)

def flux (a : Green.Weights) (Q : Field B) (h : Lattice) (n : ℕ) :=
  (∑ e, ∑ f, a n (root e) * bond e f * (Q n e - Q n f) *
    (co h (root e) - co h (root f))) / (2 * Fintype.card (States (B n)) : ℝ)

structure Modest (ω : Ultrafilter ℕ) (Q : Field B) : Prop where
  energy : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in (ω : Filter ℕ),
    marked (B n) (Q n) ≤ C * Fintype.card (States (B n))
  poly : ∃ j : ℕ, ∀ᶠ n in (ω : Filter ℕ), ∀ e, |Q n e| ≤ (n:ℝ)^j

structure Probe (ω : Ultrafilter ℕ) (z : Plane) (a : Green.Weights) (Q : Field B) : Prop where
  weight : Medium.Weight z a
  modest : Modest ω Q
  flat : ∀ (b : Field B) (C : ℝ), (∀ᶠ n in (ω : Filter ℕ), ∀ e, |b n e| ≤ C) →
    Tendsto (fun n => interaction (Q n) (fun e => a n (root e) * b n e))
      (ω : Filter ℕ) (𝓝 0)

def Universal (ω : Ultrafilter ℕ) (B : Background) (z : Plane) :=
  ∀ (k : ℕ) (a : Fin k → Green.Weights) (Q : Fin k → Field B),
    (∀ i, Probe ω z (a i) (Q i)) →
    (∀ t, t = ex ∨ t = ey → Tendsto (fun n => ∑ i, slope (a i) (Q i) t n)
      (ω : Filter ℕ) (𝓝 0)) →
    ∀ t, t = ex ∨ t = ey → Tendsto (fun n => ∑ i, flux (a i) (Q i) t n)
      (ω : Filter ℕ) (𝓝 0)

def Calibrated (ω : Ultrafilter ℕ) (B : Background) (z : Plane) (M : Green.Matrix2) :=
  ∀ h, h = ex ∨ h = ey ∨ h = ex+ey →
    ∃ (a : Green.Weights) (Q : Field B), Probe ω z a Q ∧
      Tendsto (slope a Q ex) (ω : Filter ℕ) (𝓝 (h.1 : ℝ)) ∧
      Tendsto (slope a Q ey) (ω : Filter ℕ) (𝓝 (h.2 : ℝ)) ∧
      Tendsto (flux a Q h) (ω : Filter ℕ)
        (𝓝 (M.a * (h.1:ℝ)^2 + 2 * M.b * h.1 * h.2 + M.d * (h.2:ℝ)^2))

end Cell
end AlternatingHeight.Point
