module

public import ASMPoint.Complete

/-! The two limits in Section 1.1 and the positive-size convention of Theorem 1.2. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped BoundedContinuousFunction Classical ContDiff Real Topology

namespace AlternatingHeight

/-! ## The deterministic limits of §1.1 -/

/-- Uniform convergence in probability of the rescaled corner sums on the closed square. -/
def IsLimitShape (c : Plane → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → Tendsto
    (fun n : ℕ => uniform (n + 1)
      {M | ∃ z ∈ square, ε < |height M z / ((n + 1 : ℕ) : ℝ) - c z|})
    atTop (𝓝 0)

/-- Number of legal square patches with boundary heights given by the floor of the affine plane. -/
def planeBoundaryCount (p : Plane) (n : ℕ) : ℕ :=
  Fintype.card {T : Patch n n // legalPatch T ∧
    ∀ i j : Fin (n + 1), (i = 0 ∨ i = Fin.last n ∨ j = 0 ∨ j = Fin.last n) →
      ((T i j).val : ℤ) = ⌊p.1 * (i.val : ℝ) + p.2 * (j.val : ℝ)⌋}

/-- Entropy per cell for each interior slope, using natural logarithms. -/
def IsSlopeEntropy (e : Plane → ℝ) : Prop :=
  ∀ p ∈ openSquare, (∀ n : ℕ, 0 < planeBoundaryCount p (n + 1)) ∧
    Tendsto (fun n : ℕ =>
      Real.log (planeBoundaryCount p (n + 1) : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2)
      atTop (𝓝 (e p))

/-! ## Fluctuations at one point -/

/-- Coefficient of logarithmic variance growth in the corner-sum normalization. -/
def onePointVariance (c e : Plane → ℝ) (z : Plane) : ℝ :=
  (2 * π * Real.sqrt (stiffnessDet c e z))⁻¹

/-- Convergence in law against bounded continuous functions and convergence of the scaled variance. -/
def OnePointLimit (zN : ℕ → Plane) (v : ℝ) : Prop :=
  (∀ φ : ℝ →ᵇ ℝ, Tendsto
    (fun n : ℕ => ∫ M,
      φ (centered M (zN (n + 1)) / Real.sqrt (Real.log ((n + 1 : ℕ) : ℝ))) ∂uniform (n + 1))
    atTop (𝓝 (∫ t, φ t ∂gaussianReal 0 (Real.toNNReal v)))) ∧
  Tendsto (fun n : ℕ =>
    (∫ M, centered M (zN (n + 1)) ^ 2 ∂uniform (n + 1)) / Real.log ((n + 1 : ℕ) : ℝ))
    atTop (𝓝 v)

/-- A common surface and entropy determine the limit along every sequence approaching a liquid point. -/
def OnePointTheorem : Prop :=
  (∀ n : ℕ, IsProbabilityMeasure (uniform (n + 1))) ∧
  ∃ c e : Plane → ℝ, IsLimitShape c ∧ IsSlopeEntropy e ∧
    ∀ z ∈ liquid, HasStiffness c e z ∧ 0 < stiffnessDet c e z ∧
      ∀ zN : ℕ → Plane, (∀ n, zN n ∈ square) → Tendsto zN atTop (𝓝 z) →
        OnePointLimit zN (onePointVariance c e z)

namespace Point

theorem shape_limit {c : Plane → ℝ} (hc : UniformLimitShape c)
    (hm : ∀ n : ℕ, IsProbabilityMeasure (uniform (n + 1))) : IsLimitShape c := by
  intro ε hε
  have h := ENNReal.tendsto_ofReal ((hc ε hε).comp (tendsto_add_atTop_nat 1))
  rw [ENNReal.ofReal_zero] at h
  apply h.congr
  intro n
  let _ := hm n
  exact ofReal_measureReal (measure_ne_top _ _)

theorem plane_count (p : Plane) (n : ℕ) : planeBoundaryCount p n = pinnedCount n p := by
  have h (T : Patch n n) :
      (∀ i j : Fin (n+1), (i = 0 ∨ i = Fin.last n ∨ j = 0 ∨ j = Fin.last n) →
       ((T i j).val : ℤ) = ⌊p.1 * i.val + p.2 * j.val⌋) ↔ planeBoundary p T := by
    unfold planeBoundary
    exact forall_congr' fun _ => forall_congr' fun _ => imp_congr (by tauto) Iff.rfl
  exact Fintype.card_congr (Equiv.subtypeEquivRight fun T => and_congr_right fun _ => h T)

theorem slope_limit {e : Plane → ℝ} (he : PinnedEntropy e) : IsSlopeEntropy e := by
  intro p hp
  simp only [plane_count]
  exact ⟨fun n => pinnedCount_pos ⟨⟨hp.1.1.le,hp.1.2.le⟩,hp.2.1.le,hp.2.2.le⟩ (n+1),
    (he p hp).comp (tendsto_add_atTop_nat 1)⟩

theorem positive_sizes {x : ℕ → Plane} {v : ℝ} (hx : PointLimit x v) :
    OnePointLimit x v :=
  ⟨fun φ => (hx.1 φ).comp (tendsto_add_atTop_nat 1),hx.2.comp (tendsto_add_atTop_nat 1)⟩

/-- The limit is unchanged by any choice of representatives for the two deterministic limits. -/
theorem at_limits {c e : Plane → ℝ} (hc : IsLimitShape c) (he : IsSlopeEntropy e)
    {z : Plane} (hz : z ∈ liquid) :
    HasStiffness c e z ∧ 0 < stiffnessDet c e z ∧
      ∀ x : ℕ → Plane, (∀ n, x n ∈ square) → Tendsto x atTop (𝓝 z) →
        OnePointLimit x (onePointVariance c e z) := by
  have hs : UniformLimitShape c := by
    intro ε hε
    rw [← tendsto_add_atTop_iff_nat 1]
    have h := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hc ε hε)
    rw [ENNReal.toReal_zero] at h
    exact h
  have ht : PinnedEntropy e := by
    intro p hp
    rw [← tendsto_add_atTop_iff_nat 1]
    simpa only [plane_count] using (he p hp).2
  obtain ⟨hr,hd,hl⟩ := one_point_paper.at_shape hs ht hz
  exact ⟨hr,hd,fun x hx hlim => positive_sizes (hl x hx hlim)⟩

theorem one_point_theorem : OnePointTheorem := by
  obtain ⟨hm,c,e,hc,he,_⟩ := one_point_paper
  have h := shape_limit hc hm
  have h' := slope_limit he
  exact ⟨hm,c,e,h,h',fun _ hz => at_limits h h' hz⟩

end Point
end AlternatingHeight
