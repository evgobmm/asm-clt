module

public import ASMPoint.Counting
public import ASMPoint.Stiffness

/-! The one-point theorem using the uniform limit in probability and the
fixed-boundary entropy from Section 1.1 of the paper. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory
open scoped BigOperators Classical Topology

namespace AlternatingHeight

/-- Convergence in probability in the uniform norm on the unit square. -/
def UniformLimitShape (c : Plane → ℝ) : Prop :=
  ∀ ε > (0 : ℝ), Tendsto (fun n : ℕ => (uniform n).real
    {M | ∃ z ∈ square, ε < |height M z / (n : ℝ) - c z|}) atTop (𝓝 0)

/-- Theorem 1.2 with both deterministic inputs specified by their defining limits. -/
def PaperOnePointFluctuations : Prop :=
  (∀ n : ℕ, IsProbabilityMeasure (uniform (n + 1))) ∧
  ∃ c e : Plane → ℝ, UniformLimitShape c ∧ PinnedEntropy e ∧
    ∀ z ∈ liquid, HasStiffness c e z ∧ 0 < stiffnessDet c e z ∧
      ∀ x : ℕ → Plane, (∀ n, x n ∈ square) → Tendsto x atTop (𝓝 z) →
        PointLimit x (pointVariance c e z)

namespace Point

open ASM.Paper ASM.Paper.Surface Heat.Embed

theorem height_code {n : ℕ} (M : ASM n) (z : Plane) :
    bilinearHeight n (AlternatingHeight.code M) z = height M z / n := by
  unfold bilinearHeight height scaledCorner hat
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h : cornerSum (AlternatingHeight.code M) i.val j.val = corner M i j :=
    Ordered.read_node M (i,j)
  rw [h,max_comm 0,max_comm 0]
  ring

theorem shape_deviation (ε : ℝ) (n : ℕ) :
    (uniform n).real {M | ∃ z ∈ square, ε < |height M z / (n : ℝ) - candidate z|} =
      𝔼 M : ASM n, shapeBad ε M := by
  let S : Set (ASM n) := {M | ∃ z ∈ square, ε < |height M z / (n : ℝ) - candidate z|}
  have hs : MeasurableSet S := S.toFinite.measurableSet
  have hf : S.indicator (1 : ASM n → ℝ) = shapeBad ε := by
    funext M
    have h : M ∈ S ↔ Deviation candidate n ε (AlternatingHeight.code M) := by
      constructor
      · rintro ⟨z,hz,ht⟩
        have hz' : z ∈ ASM.Paper.square := ⟨⟨hz.1.1,hz.2.1⟩,hz.1.2,hz.2.2⟩
        exact ⟨⟨z,hz'⟩,by rw [height_code]; exact ht⟩
      · rintro ⟨⟨z,hz⟩,ht⟩
        exact ⟨z,⟨⟨hz.1.1,hz.2.1⟩,hz.1.2,hz.2.2⟩,by rw [← height_code]; exact ht⟩
    simp only [Set.indicator,h,Pi.one_apply,shapeBad]
  rw [← integral_indicator_one hs,hf,uniformIntegral,Fintype.expect_eq_sum_div_card]

theorem uniform_limit_shape : UniformLimitShape candidate := by
  intro ε hε
  refine Metric.tendsto_nhds.mpr fun δ hδ => ?_
  filter_upwards [shapeBad_eventually hε (half_pos hδ)] with n hn
  rw [Real.dist_eq,sub_zero,abs_of_nonneg measureReal_nonneg,shape_deviation]
  exact hn.trans_lt (half_lt_self hδ)

theorem shape_of_lower {c₀ : Plane → ℝ} (hc : IsLowerShape c₀) :
    UniformLimitShape (surface c₀) := by
  have h : c₀ = quarterValue := by
    funext p
    have h₁ := hc p
    have h₂ := lowerShape p
    by_cases hp : p ∈ lowerLiquid
    · rw [ite_eq_left hp] at h₁ h₂
      obtain ⟨q,hq,_,ha⟩ := h₁
      obtain ⟨r,_,hu,hb⟩ := h₂
      rw [ha,hu q hq,hb]
    rw [ite_eq_right hp] at h₁ h₂
    exact h₁.trans h₂.symm
  rw [h,surface_eq]
  exact uniform_limit_shape

theorem pinned_of_entropy {e : Plane → ℝ} (he : IsEntropy e) : PinnedEntropy e := by
  intro p hp
  have hp' : p ∈ square := ⟨⟨hp.1.1.le,hp.1.2.le⟩,hp.2.1.le,hp.2.2.le⟩
  rw [(he p hp').unique (entropy_spec p hp')]
  exact pinned_entropy p hp

theorem paper_of_one_point (h : OnePointFluctuations) : PaperOnePointFluctuations := by
  obtain ⟨hm,_,c₀,e,hc,he,hl⟩ := h
  exact ⟨hm,surface c₀,e,shape_of_lower hc,pinned_of_entropy he,hl⟩

end Point
end AlternatingHeight
