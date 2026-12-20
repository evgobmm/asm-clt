module

public import ASMPoint.Statement
public import ASMCLT.Heat.JetQuarter
public import ASMCLT.Heat.TiltPullChain

@[expose] public section

noncomputable section
open ASM.Paper ASM.Paper.Surface ASM.Paper.Stationary
open Filter MeasureTheory
open scoped Topology Real

namespace AlternatingHeight.Point
open Heat

/-- A positive quadratic form in two dimensions has positive determinant.
Testing it on (−b,a) gives a times the determinant, where (a,b) is its first row. -/
theorem det_positive {A : Plane →L[ℝ] Plane →L[ℝ] ℝ}
    (h : ∀ v : Plane, v ≠ 0 → 0 < A v v) :
    0 < A (1, 0) (1, 0) * A (0, 1) (0, 1) - A (1, 0) (0, 1) * A (0, 1) (1, 0) := by
  let i : Plane := (1, 0)
  let j : Plane := (0, 1)
  let a := A i i
  let b := A i j
  have ha : 0 < a := h i (by simp [i])
  let v := (-b) • i + a • j
  have hv : v ≠ 0 := by
    intro hv
    have := congrArg Prod.snd hv
    exact ha.ne' (by simpa [v, i, j] using this)
  have hq : A v v = a * (a * A j j - b * A j i) := by
    simp only [v, a, b, map_add, map_smul, add_apply,
      smul_apply, smul_eq_mul]
    ring
  apply pos_of_mul_pos_right _ ha.le
  exact hq ▸ h v hv

/-- The coefficient is defined pointwise throughout the liquid, including both midlines. -/
theorem regular {z : Plane} (hz : z ∈ liquid) :
    HasStiffness candidate entropy z ∧ 0 < stiffnessDet candidate entropy z := by
  obtain ⟨_, hc, hp⟩ := SmoothGrid.liquid_regular hz
  have he : ContDiffAt ℝ 2 entropy (grad candidate z) := by
    simpa [tension] using (Tension.interior_C2 hp).neg
  refine ⟨⟨hc, hp, (he.eventually (by simp)).mono fun _ h => h.differentiableAt (by decide),
    (he.fderiv_right (m := 1) (by decide)).differentiableAt_one⟩, ?_⟩
  obtain ⟨a, b, ha, _, hab⟩ := Tension.full_bounds (Tension.depth_iff.mpr hp)
  apply det_positive
  intro v hv
  have h := ((hab _ le_rfl).2.2 v).1
  have ht : fderiv ℝ tension = -fderiv ℝ entropy := by
    funext q
    simp only [tension, fderiv_neg, Pi.neg_apply]
  rw [ht, fderiv_neg] at h
  exact lt_of_lt_of_le (mul_pos (by positivity) (sq_pos_of_pos (norm_pos_iff.mpr hv))) h

theorem variance_pos {z : Plane} (hz : z ∈ liquid) :
    0 < pointVariance candidate entropy z :=
  inv_pos.mpr (mul_pos (by positivity) (Real.sqrt_pos_of_pos (regular hz).2))

/-- It suffices to prove the stochastic limits for the explicit surface and entropy. -/
theorem of_limits
    (h : ∀ z ∈ liquid, ∀ x : ℕ → Plane, (∀ n, x n ∈ square) → Tendsto x atTop (𝓝 z) →
      PointLimit x (pointVariance candidate entropy z)) : OnePointFluctuations := by
  refine ⟨fun _ => inferInstance, fredholmDefined, quarterValue, entropy, lowerShape,
    entropy_spec, ?_⟩
  rw [surface_eq]
  exact fun z hz => ⟨(regular hz).1, (regular hz).2, h z hz⟩

end AlternatingHeight.Point
