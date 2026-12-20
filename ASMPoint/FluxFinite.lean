module

public import ASMPoint.FluxTest

/-! Restriction of the pairing to links observable in a fixed window. -/

@[expose] public section
noncomputable section

open Filter ASM.Paper.Surface Finset
open scoped Topology Classical BigOperators
namespace AlternatingHeight.Point.Cell
open Heat Contour Moves Green

variable {B : Background} {n k : ℕ} {W : ASM n}

def finiteLink (L : ℕ) (h : Lattice) (b : Labels W) (e f : Rises W) :=
  if #e.support ≤ L ∧ Inside (origin e) L f then
    innerLink (origin e) L e f * testDiff h b e f else 0

def crossAt (L : ℕ) (α : Fin k → Weights) (h : Lattice) (b d : Field B) (n : ℕ) :=
  (∑ e, ∑ f, sigma α n (root e) * (d n e - d n f) *
    finiteLink L h (b n) e f) / (Fintype.card (States (B n)) : ℝ)

def pairingAt (L : ℕ) (α : Fin k → Weights) (Q : Fin k → Field B) (h : Lattice)
    (b : Field B) (n : ℕ) :=
  (∑ e, ∑ f, (∑ i, α i n (root e) * (Q i n e - Q i n f)) *
    finiteLink L h (b n) e f) / (Fintype.card (States (B n)) : ℝ)

end AlternatingHeight.Point.Cell
