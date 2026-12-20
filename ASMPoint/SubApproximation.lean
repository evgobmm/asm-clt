module

public import ASMPoint.SubApproxCenter
public import ASMPoint.FluxCentered
public import ASMPoint.FluxAverage

/-! Local approximation of the pairing on any fixed family of finite links. The error is uniform over finite dyadic averages once the tuning and the anchor radius have been selected. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ASM.Paper.Surface Finset
open scoped Topology Classical BigOperators
namespace AlternatingHeight.Point.Cell
open Heat Contour Moves Embed SmoothGrid Green

variable {k : ℕ} {W : Background} {ω : Ultrafilter ℕ} {z : Plane}
  {α : Fin k → Weights} {Q : Fin k → Field W} {b : Field W} {ε : ℝ}

theorem finite_approximation (hω : (ω : Filter ℕ) ≤ atTop) (hp : Cluster ω z α Q)
    (hm : Balanced ω α Q) (L : ℕ) (h : Lattice) (hb : Cell.Local b) (he : 0 < ε) :
    ∀ᶠ κ : ℝ in 𝓝[>] 0, ∀ᶠ R : ℕ in atTop, ∀ P : Plan, Tuned P κ → P.R = R →
      ∀ J : ℕ, 0 < J → ∀ᶠ n in (ω : Filter ℕ),
      |crossAt L α h b (dtest α Q P J) n - pairingAt L α Q h b n| ≤ ε := by
  have ht : 0 < ε/3 := by positivity
  filter_upwards [center_cross hω hp L h hb ht,
    Sublinear.center_approximation hω hp hm L h hb ht] with κ h₁ h₂
  filter_upwards [eventually_ge_atTop L,h₁,h₂] with R hR h₁ h₂ P hP heq J hJ
  subst R
  apply average_cross L α Q h b P hJ
  intro D r hr hD
  have hu := (center_pairing hω hp L h hb P.R D hR).abs
  rw [_root_.abs_zero] at hu
  filter_upwards [h₁ P hP rfl D r,h₂ P hP rfl D r hr hD,hu.eventually_le_const ht]
    with n hn₁ hn₂ hn₃
  let A := mixture W α D n
  let c := centerPair L P.R h (b n) A
  apply (abs_sub_le _ (c (centerData P A r (joint α Q n))) _).trans
  refine (add_le_add hn₁ ((abs_sub_le _ (c (joint α Q n)) _).trans
    (add_le_add hn₂ hn₃))).trans_eq ?_
  ring

end AlternatingHeight.Point.Cell
