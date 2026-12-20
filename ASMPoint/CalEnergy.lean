module

public import ASMPoint.Metric
public import ASMCLT.Heat.Identified

/-! The macroscopic quadratic form in a neighborhood of a liquid point.
We use its continuous version, including at the center. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ASM.Paper.Surface Finset
open scoped Topology Classical BigOperators
namespace AlternatingHeight.Point.Cell.Cal
open Heat Moves

variable {z : Plane} {f : Plane → ℝ} {U : Ultrafilter ℕ}

def rate (x ξ : Plane) := (activity x)^2 * Radial.stiffness x ξ ξ

def cost (f : Plane → ℝ) := ∫ x, rate x (grad f x)

theorem rate_cont (hz : z ∈ liquid) (ξ : Plane) :
    ContinuousAt (Function.uncurry rate) (z,ξ) := by
  have hm : ContinuousAt activity z := Sparse.four_cont hz
  have hs : ContinuousAt Radial.stiffness z :=
    (Tension.continuous_hessian (SmoothGrid.liquid_regular hz).2.2).comp
      (SmoothGrid.liquid_grad_continuous hz)
  unfold Function.uncurry rate
  fun_prop

theorem rate_smul (x ξ : Plane) (a : ℝ) :
    rate x (a • ξ) = a^2 * rate x ξ := by
  simp only [rate,map_smul,smul_apply,smul_eq_mul]
  ring

theorem rate_matrix (hz : z ∈ liquid) (s t : ℝ) :
    rate z (s,t) =
      (Green.effective hz).a * s^2 + 2 * (Green.effective hz).b * s * t +
      (Green.effective hz).d * t^2 := by
  have he : ((s,t) : Plane) = s • ((1,0) : Plane) + t • ((0,1) : Plane) := by
    ext <;> simp
  rw [rate,Radial.stiffness_eq,he]
  change (activity z)^2 * Green.A z _ _ = _
  simp only [Green.effective,map_add,map_smul,add_apply,smul_apply,
    smul_eq_mul,Green.symmetric hz]
  ring

theorem cost_on {Ω : Set Plane} (hf : Effective.Test Ω f) :
    cost f = ∫ x in Ω, rate x (grad f x) := by
  symm
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
  have he : fderiv ℝ f x = 0 := image_eq_zero_of_notMem_tsupport
    (fun h => hx (hf.2.2 (tsupport_fderiv_subset ℝ h)))
  have hg : grad f x = 0 := by ext <;> simp [grad,he]
  simp [rate,hg]

private theorem product {N : Fin 2 → Fin 2 → ℝ} (x : Plane) (f : Plane → ℝ)
    (h : ∀ i j, N i j = activity x ^ 2 * Radial.matrix Radial.stiffness x i j) :
    Effective.dot N (Effective.grad Radial.axes f x) (Effective.grad Radial.axes f x) =
      rate x (grad f x) := by
  have hv : grad f x = (Effective.grad Radial.axes f x 0) • Radial.axes 0 +
      (Effective.grad Radial.axes f x 1) • Radial.axes 1 := by
    ext <;> simp [grad,Effective.grad,Radial.axes]
  rw [hv]
  simp only [rate,Effective.dot,Fin.sum_univ_two,h,Radial.matrix,map_add,map_smul,
    add_apply,smul_apply,smul_eq_mul]
  ring

theorem form_cost (W : Background) (hl : (U : Filter ℕ) ≤ atTop)
    (hf : Effective.Test liquid f) :
    Edge.physicalForm U (fun n => rates (W n)) f f = cost f := by
  obtain ⟨M,hM,hA⟩ := Heat.normalized W hl
  rw [Edge.eval_on hM open_liquid (Set.Subset.refl liquid) hf hf,cost_on hf]
  apply integral_congr_ae
  let o : Plane := (1/2,1/2)
  have he : ∀ᵐ x ∂volume.restrict liquid, x ≠ o := by apply ae_iff.mpr; simp
  have ha := (ae_restrict_iff' (open_liquid.sdiff (isClosed_singleton (x := o))).measurableSet).mp hA
  filter_upwards [ae_restrict_mem open_liquid.measurableSet,he,ae_restrict_of_ae ha] with x hx hn hm
  apply product x f
  intro i j
  simpa only [activity,one_mul] using hm ⟨hx,hn⟩ i j

end AlternatingHeight.Point.Cell.Cal
