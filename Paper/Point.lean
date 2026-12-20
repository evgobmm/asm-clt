module

public import Paper.Heights
public import Paper.Stiffness
public import ASMPoint.Complete

/-! The two deterministic limits and the local central limit theorem in §1. -/

@[expose] public section
noncomputable section

open MeasureTheory Filter ProbabilityTheory
open scoped Topology Classical
open AlternatingHeight (PinnedEntropy pointVariance stiffnessDet)

namespace ASMFluctuations.Bridge

theorem square_eq : S = AlternatingHeight.square := by
  ext z
  exact ⟨fun h => ⟨⟨h.1.1, h.2.1⟩, h.1.2, h.2.2⟩,
    fun h => ⟨⟨h.1.1, h.2.1⟩, h.1.2, h.2.2⟩⟩

theorem shape (c : FieldOnPlane) : isLimitShape c ↔ AlternatingHeight.UniformLimitShape c := by
  unfold isLimitShape AlternatingHeight.UniformLimitShape
  simp only [mean_eq, C_eq, square_eq]
  apply forall_congr'
  intro ε
  apply forall_congr'
  intro _
  suffices (fun n : ℕ => ∫ M, if ∃ z ∈ AlternatingHeight.square,
        ε < |AlternatingHeight.height M z / n - c z| then (1 : ℝ) else 0
      ∂AlternatingHeight.uniform n) =
      (fun n : ℕ => (AlternatingHeight.uniform n).real {M | ∃ z ∈ AlternatingHeight.square,
        ε < |AlternatingHeight.height M z / n - c z|}) by rw [this]
  funext n
  exact integral_indicator_one (Set.toFinite _).measurableSet

theorem data {c₀ e : FieldOnPlane} (hc : AlternatingHeight.IsLowerShape c₀)
    (he : AlternatingHeight.IsEntropy e) : model (AlternatingHeight.surface c₀) (-e) :=
  ⟨ensemble_nonempty, (shape _).mpr (AlternatingHeight.Point.shape_of_lower hc),
    surface_tension (AlternatingHeight.Point.pinned_of_entropy he),
    regularity (AlternatingHeight.Point.shape_of_lower hc) (AlternatingHeight.Point.pinned_of_entropy he)⟩

theorem entropy_of_tension {τ : FieldOnPlane} (hτ : isSurfaceTension τ) :
    PinnedEntropy (-τ) := by
  intro p hp
  simpa only [filling_count, Pi.neg_apply] using (hτ p hp).2

theorem sigma_eq (c τ : FieldOnPlane) (z : Point) :
    sigmaSq c τ z = pointVariance c (-τ) z := by
  have h : (A c τ z).det = stiffnessDet c (-τ) z := by
    have hA (i j : Fin 2) := matrix_apply c (-τ) z i j
    simp only [neg_neg] at hA
    simp [Matrix.det_fin_two, hA, axis, stiffnessDet]
  rw [sigmaSq, h, pointVariance]

/-- The sequence of observation points is allowed to leave the liquid region. -/
theorem point {c τ : FieldOnPlane} (hm : model c τ) {z : Point} (hz : z ∈ D)
    {u : ℕ → Point} (hu : ∀ n, u n ∈ S) (ht : Tendsto u atTop (𝓝 z)) :
    0 < sigmaSq c τ z ∧
    convergesInLaw (fun n h => centered n h (u n) / Real.sqrt (Real.log n))
      (gaussianReal 0 (sigmaSq c τ z).toNNReal) ∧
    Tendsto (fun n => mean n (fun h => centered n h (u n) ^ 2) / Real.log n)
      atTop (𝓝 (sigmaSq c τ z)) := by
  obtain ⟨_, hd, hl⟩ := AlternatingHeight.Point.one_point_paper.at_shape
    ((shape c).mp hm.2.1) (entropy_of_tension hm.2.2.1) hz
  rw [sigma_eq]
  refine ⟨by unfold pointVariance; positivity, ?_⟩
  simp only [square_eq] at hu
  simp only [convergesInLaw, mean_eq, centered_eq]
  exact hl u hu ht

end ASMFluctuations.Bridge
