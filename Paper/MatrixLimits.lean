module

public import ASMCLT.Statement
public import ASMCLT.Heat.Identified
public import ASMCLT.Heat.UpperVariance
public import ASMPoint.Comparison

@[expose] public section

/-! Global and local limits in matrix coordinates. The global result allows
continuous tests on the entire closed square. -/

open AlternatingHeight AlternatingHeight.Heat

/-- Joint central limit theorem for integrated ASM heights, including convergence of second moments. -/
theorem ASM.Paper.central_limit_theorem : AlternatingHeight.GlobalFluctuations :=
  UpperVariance.global (fun _ => Classical.ofNonempty) fun _ hl => normalized _ hl

/-- One-point central limit theorem and variance asymptotics for uniform ASM heights. -/
theorem ASM.Paper.one_point_central_limit_theorem : AlternatingHeight.OnePointTheorem :=
  AlternatingHeight.Point.one_point_theorem
