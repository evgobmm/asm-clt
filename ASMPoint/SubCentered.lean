module

public import ASMPoint.SubPrimitive
public import ASMPoint.FluxFinite

/-! Pairing with a common averaging center for both ends of each link. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ASM.Paper.Surface Finset
open scoped Topology Classical BigOperators
namespace AlternatingHeight.Point.Cell
open Heat Contour Moves Embed SmoothGrid Green

variable {n : ℕ} {V : ASM n}

def centerPair (L R : ℕ) (h : Lattice) (b : Labels V) (A : Ensemble V) (H : Data V) :=
  A.law (fun X => ∑ e ∈ active X R, ∑ f, (H X e - H X f) * finiteLink L h b e f) / area R

def centerData (P : Plan) (A : Ensemble V) (r : ℕ) (H : Data V) : Data V :=
  fun X e => primitive P A r H (X.1,e.lo) e

end AlternatingHeight.Point.Cell
