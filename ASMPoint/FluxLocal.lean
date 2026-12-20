module

public import ASMPoint.SubPrimitive
public import ASMPoint.FluxTest

/-! Every finite average of projected primitives is a bounded local test.
A single view covering the largest shell suffices. -/

@[expose] public section
noncomputable section

open Filter ASM.Paper.Surface Finset
open scoped Topology Classical BigOperators
namespace AlternatingHeight.Point.Cell
open Heat Contour Moves Green

theorem dtest_local {W : Background} {k : ℕ} (α : Fin k → Weights)
    (Q : Fin k → Field W) (P : Plan) (J : ℕ) : Local (dtest α Q P J) := by
  have hk := P.nonneg
  refine ⟨P.R + 2*shellScale P.R J,P.K+1,by positivity,fun n => ⟨?_,?_,?_⟩⟩
  · exact fun e => (dtest_bound ..).trans (le_add_of_nonneg_right zero_le_one)
  · intro e he
    have hx : ¬ #e.support ≤ P.R := by omega
    simp [dtest,dshell,dbox,dterm,hx]
  intro e f hm ht
  unfold dtest
  refine expect_congr rfl fun j hj => ?_
  have hj' : shellScale P.R j ≤ shellScale P.R J :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (mem_range.mp hj).le)
  unfold dshell
  refine expect_congr rfl fun r hr => ?_
  obtain ⟨hr₁,hr₂⟩ := mem_Ico.mp hr
  have hs := shellScale_ge P.R j
  unfold dbox
  refine expect_congr rfl fun t hv => ?_
  rw [dterm,dterm,ht.length]
  split
  · exact primitive_eq (hm.focus hv (l:=r) (by omega)) (by omega) (ht.focus_base t) _ _
  rfl

end AlternatingHeight.Point.Cell
