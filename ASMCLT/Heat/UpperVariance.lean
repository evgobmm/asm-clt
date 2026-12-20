module

public import ASMCLT.Heat.UpperRecovery

@[expose] public section

/-! Upper variance recovery and the one-square trials close the global
fluctuation estimate once the physical matrix is identified. -/

noncomputable section
open ASM.Paper.Surface Filter

namespace AlternatingHeight.Heat.UpperVariance

theorem global (W : ∀ n, ASM n)
    (h : ∀ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ atTop → Sparse.Prediction U W 1) :
    GlobalFluctuations :=
  global_of_recovery W h recovery

end AlternatingHeight.Heat.UpperVariance
