module

public import ASMPoint.Mixture
public import ASMPoint.FluxCorrector

/-! Bounded local tests and their dual pairings with marked link currents. -/

@[expose] public section
noncomputable section

open Filter ASM.Paper.Surface Finset
open scoped Topology Classical BigOperators
namespace AlternatingHeight.Point.Cell
open Heat Contour Moves Green

variable {ω : Ultrafilter ℕ} {B : Background} {z : Plane}
    {n k : ℕ} {W : ASM n} {b : Field B}

def Local (b : Field B) : Prop :=
  ∃ r : ℕ, ∃ L > (0:ℝ), ∀ n, (∀ e, |b n e| ≤ L) ∧
    (∀ e, r < #e.support → b n e = 0) ∧
    (∀ e f, Match r (origin e) (origin f) → Twin (origin e) (origin f) e f →
      b n e = b n f)

def testDiff (h : Lattice) (b : Labels W) (e f : Rises W) :=
  co h (root e) - co h (root f) + (b e - b f)

def cross (α : Fin k → Weights) (h : Lattice) (b d : Field B) (n : ℕ) :=
  (∑ e, ∑ f, sigma α n (root e) * bond e f * (d n e - d n f) *
    testDiff h (b n) e f) / (Fintype.card (States (B n)) : ℝ)

def pairing (α : Fin k → Weights) (Q : Fin k → Field B) (h : Lattice)
    (b : Field B) (n : ℕ) :=
  (∑ e, ∑ f, (∑ i, α i n (root e) * (Q i n e - Q i n f)) * bond e f *
    testDiff h (b n) e f) / (Fintype.card (States (B n)) : ℝ)

def testEnergy (α : Fin k → Weights) (h : Lattice) (b : Field B) (n : ℕ) :=
  (∑ e, ∑ f, sigma α n (root e) * bond e f *
    (testDiff h (b n) e f)^2) / (Fintype.card (States (B n)) : ℝ)

end AlternatingHeight.Point.Cell
