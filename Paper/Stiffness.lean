module

public import Paper.Definitions
public import ASMPoint.FluxUnique
public import ASMCLT.Heat.JetQuarter
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! The slope Hessian and its quadratic form. Regularity holds on the whole
liquid region, including both midlines and their intersection. -/

@[expose] public section
noncomputable section

open Filter
open scoped Matrix Topology

namespace ASMFluctuations.Bridge

theorem grad_eq (c : FieldOnPlane) (z : Point) :
    grad c z = AlternatingHeight.grad c z := by
  simp [grad, axis, AlternatingHeight.grad]

theorem matrix_apply (c e : FieldOnPlane) (z : Point) (i j : Fin 2) :
    A c (-e) z i j = AlternatingHeight.stiffness c e z (axis i) (axis j) := by
  have h : fderiv ℝ (-e) = -fderiv ℝ e := funext fun _ => fderiv_neg
  rw [A, Matrix.of_apply, grad_eq, h, fderiv_neg, AlternatingHeight.stiffness]

theorem matrix_quad (c τ : FieldOnPlane) (z : Point) (x : Fin 2 → ℝ) :
    x ⬝ᵥ (A c τ z *ᵥ x) =
      fderiv ℝ (fderiv ℝ τ) (grad c z) (x 0, x 1) (x 0, x 1) := by
  have hv : ((x 0, x 1) : Point) = x 0 • axis 0 + x 1 • axis 1 := by
    ext <;> simp [axis]
  rw [hv]
  simp only [A, Matrix.of_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
  ring

variable {c τ : FieldOnPlane} {z : Point}

theorem matrix_continuousAt (hg : ContinuousAt (grad c) z)
    (hτ : ContDiffAt ℝ 2 τ (grad c z)) :
    ContinuousAt (A c τ) z := by
  have hh : ContinuousAt (fun w => fderiv ℝ (fderiv ℝ τ) (grad c w)) z :=
    (((hτ.fderiv_right (m := 1) (by decide)).fderiv_right
      (m := 0) (by decide)).continuousAt).comp hg
  change ContinuousAt (fun w (i j : Fin 2) =>
    fderiv ℝ (fderiv ℝ τ) (grad c w) (axis i) (axis j)) z
  exact continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j =>
    (hh.clm_apply continuousAt_const).clm_apply continuousAt_const

theorem matrix_posDef (hτ : ContDiffAt ℝ 2 τ (grad c z))
    (hp : ∀ v : Point, v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ τ) (grad c z) v v) :
    (A c τ z).PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · apply Matrix.IsHermitian.ext
    intro i j
    rw [star_trivial]
    exact (hτ.isSymmSndFDerivAt (by simp)).eq (axis j) (axis i)
  intro x hx
  rw [star_trivial, matrix_quad]
  refine hp _ (fun he => hx ?_)
  funext i
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · exact congrArg Prod.fst he
  · exact congrArg Prod.snd he

open AlternatingHeight.Heat

/-- The limits in §1.1 fix the derivatives locally, independently of the chosen
extensions of the shape and entropy outside their domains. -/
theorem regularity {c e : FieldOnPlane}
    (hc : AlternatingHeight.UniformLimitShape c) (he : AlternatingHeight.PinnedEntropy e) :
    (∀ z ∈ D, DifferentiableAt ℝ c z ∧ grad c z ∈ openSquare) ∧
    (∀ p ∈ openSquare, ContDiffAt ℝ 2 (-e) p) ∧
    ContinuousOn (A c (-e)) D ∧ (∀ z ∈ D, (A c (-e) z).PosDef) := by
  have ho : IsOpen openSquare := isOpen_Ioo.prod isOpen_Ioo
  have hc' {z : Point} (hz : z ∈ D) : c =ᶠ[𝓝 z] ASM.Paper.candidate := by
    filter_upwards [ho.mem_nhds hz.1] with x hx
    exact hc.unique AlternatingHeight.Point.uniform_limit_shape (Tension.mem_square hx)
  have hg {z : Point} (hz : z ∈ D) :
      grad c =ᶠ[𝓝 z] AlternatingHeight.grad ASM.Paper.candidate := by
    filter_upwards [(hc' hz).fderiv (𝕜 := ℝ)] with x hx
    rw [grad_eq, AlternatingHeight.grad, hx]
    rfl
  have hloc {p : Point} (hp : p ∈ openSquare) : -e =ᶠ[𝓝 p] tension := by
    filter_upwards [ho.mem_nhds hp] with q hq
    exact congrArg Neg.neg (he.unique AlternatingHeight.Point.pinned_entropy hq)
  have hr (z : Point) (hz : z ∈ D) : DifferentiableAt ℝ c z ∧ grad c z ∈ openSquare := by
    obtain ⟨hd, hp⟩ := (SmoothGrid.liquid_regular hz).2
    exact ⟨hd.congr_of_eventuallyEq (hc' hz), (hg hz).eq_of_nhds.symm ▸ hp⟩
  have hτ (p : Point) (hp : p ∈ openSquare) : ContDiffAt ℝ 2 (-e) p :=
    (Tension.interior_C2 hp).congr_of_eventuallyEq (hloc hp)
  refine ⟨hr, hτ, ?_, ?_⟩
  · intro z hz
    have hgc := (SmoothGrid.liquid_grad_continuous hz).congr_of_eventuallyEq (hg hz)
    exact (matrix_continuousAt hgc (hτ _ (hr z hz).2)).continuousWithinAt
  intro z hz
  have hp := (hr z hz).2
  apply matrix_posDef (hτ _ hp)
  have hess : fderiv ℝ (-e) =ᶠ[𝓝 (grad c z)] fderiv ℝ tension := (hloc hp).fderiv
  rw [hess.fderiv_eq (𝕜 := ℝ)]
  obtain ⟨a, b, ha, _, hab⟩ := Tension.full_bounds (Tension.depth_iff.mpr hp)
  intro v hv
  exact lt_of_lt_of_le (mul_pos (by positivity) (sq_pos_of_pos (norm_pos_iff.mpr hv)))
    (((hab _ le_rfl).2.2 v).1)

end ASMFluctuations.Bridge
