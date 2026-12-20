module

public import ASMCLT.Heat.JetMatrix
public import ASMCLT.Heat.SparseLower
public import ASMCLT.Heat.RecoverTrial

@[expose] public section

/-! Identification of the four-rule matrix and the Gaussian trial
estimate for every continuous test. -/

noncomputable section
open ASM.Paper ASM.Paper.Surface Filter MeasureTheory

namespace AlternatingHeight.Heat
open Moves Edge Effective.Rigid Radial

variable {U : Ultrafilter ℕ} (W : ∀ n, ASM n)

theorem normalized (hl : (U : Filter ℕ) ≤ atTop) : Sparse.Prediction U W 1 := by
  obtain ⟨a,_,ha⟩ := prediction W hl
  have he := Sparse.normalize (Sparse.upper_of_finite hl ha Sparse.upper) (Sparse.lower hl ha)
  exact he ▸ ha

end AlternatingHeight.Heat
