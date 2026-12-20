module

public import ASMPoint.FluxPaper

/-! The deterministic inputs of Theorem 1.2 are uniquely specified where
their derivatives are taken, regardless of how they are extended. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace AlternatingHeight

variable {c d e f : Plane → ℝ}

theorem UniformLimitShape.unique (hc : UniformLimitShape c) (hd : UniformLimitShape d) :
    Set.EqOn c d square := by
  intro z hz
  by_contra h
  have ht := abs_pos.mpr (sub_ne_zero.mpr h)
  let ε := |c z - d z| / 3
  have hε : 0 < ε := by unfold ε; positivity
  obtain ⟨n, hn⟩ := (((hc ε hε).add (hd ε hε)).eventually
    (gt_mem_nhds (show (0 : ℝ) + 0 < 1 by norm_num))).exists
  let S (g : Plane → ℝ) : Set (ASM n) :=
    {M | ∃ x ∈ square, ε < |height M x / (n : ℝ) - g x|}
  have hu : S c ∪ S d = Set.univ := by
    apply Set.eq_univ_of_forall
    intro M
    by_cases ha : ε < |height M z / (n : ℝ) - c z|
    · exact Or.inl ⟨z, hz, ha⟩
    refine Or.inr ⟨z, hz, ?_⟩
    have ha' := le_of_not_gt ha
    rw [abs_sub_comm] at ha'
    unfold ε at ha' ⊢
    linarith only [ht, ha', abs_sub_le (c z) (height M z / (n : ℝ)) (d z)]
  have hb := measureReal_union_le (μ := uniform n) (S c) (S d)
  rw [hu, probReal_univ] at hb
  exact (not_lt.mpr hb) hn

theorem PinnedEntropy.unique (he : PinnedEntropy e) (hf : PinnedEntropy f) :
    Set.EqOn e f openSquare :=
  fun p hp => tendsto_nhds_unique (he p hp) (hf p hp)

/-- The one-point limits hold for any surface and entropy with the specified
uniform limit in probability and asymptotic counts of pinned squares. -/
theorem PaperOnePointFluctuations.at_shape (h : PaperOnePointFluctuations)
    (hc : UniformLimitShape c) (he : PinnedEntropy e) {z : Plane} (hz : z ∈ liquid) :
    HasStiffness c e z ∧ 0 < stiffnessDet c e z ∧
      ∀ x : ℕ → Plane, (∀ n, x n ∈ square) → Tendsto x atTop (𝓝 z) →
        PointLimit x (pointVariance c e z) := by
  obtain ⟨_,d,f,hd,hf,hl⟩ := h
  obtain ⟨⟨hs,hp,he₁,he₂⟩,hdet,hlim⟩ := hl z hz
  have ho : IsOpen openSquare := isOpen_Ioo.prod isOpen_Ioo
  have hcd : c =ᶠ[𝓝 z] d := by
    filter_upwards [ho.mem_nhds hz.1] with x hx
    exact hc.unique hd ⟨⟨hx.1.1.le, hx.1.2.le⟩, hx.2.1.le, hx.2.2.le⟩
  have hg : grad c z = grad d z := by rw [grad, grad, hcd.fderiv_eq (𝕜 := ℝ)]
  have hef : e =ᶠ[𝓝 (grad d z)] f := by
    filter_upwards [ho.mem_nhds hp] with p hp'
    exact he.unique hf hp'
  have hess : fderiv ℝ e =ᶠ[𝓝 (grad d z)] fderiv ℝ f := hef.fderiv
  have hm : stiffnessDet c e z = stiffnessDet d f z := by
    have hA : stiffness c e z = stiffness d f z := by
      rw [stiffness, stiffness, hg, hess.fderiv_eq (𝕜 := ℝ)]
    simp only [stiffnessDet,hA]
  rw [pointVariance, hm]
  refine ⟨?_,hdet,hlim⟩
  rw [HasStiffness, hg]
  refine ⟨hs.congr_of_eventuallyEq hcd,hp,?_,he₂.congr_of_eventuallyEq hess⟩
  filter_upwards [he₁,hef.eventuallyEq_nhds] with p h₁ h₂
  exact h₁.congr_of_eventuallyEq h₂

end AlternatingHeight
