module

public import ASMPoint.NearTotal
public import ASMPoint.SubApproximation
public import ASMPoint.FluxUnique

/-! One-point convergence along arbitrary sequences approaching the liquid region. -/

@[expose] public section

namespace AlternatingHeight.Point

/-- Theorem 1.2 for the explicit limit shape and the entropy of rectangular fillings. -/
theorem one_point : OnePointFluctuations :=
  Cell.point_of_trials (fun _ => Classical.ofNonempty) fun _ hz _ hω _ _ _ hp hb =>
    ⟨Cell.Near.energy hω hz hp, Cell.remote_energy hω hz hp,
      fun L h _ hl _ he => Cell.finite_approximation hω hp hb L h hl he⟩

/-- Theorem 1.2 with the surface and entropy specified by their limits in Section 1.1. -/
theorem one_point_paper : PaperOnePointFluctuations :=
  paper_of_one_point one_point

end AlternatingHeight.Point
