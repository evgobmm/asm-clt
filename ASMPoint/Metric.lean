module

public import ASMPoint.LogBranch
public import ASMPoint.Evaluation

/-! The affine coordinate which reduces the constant-coefficient operator to the planar Laplacian. The orientation fixes both signs in the flux law. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ASM.Paper.Surface Finset
open scoped Topology Classical BigOperators
namespace AlternatingHeight.Point
open Heat Contour Moves

namespace Green
open scoped Real
open Real

structure Matrix2 where
  a : ℝ
  b : ℝ
  d : ℝ
  vertical : 0 < d
  positive : 0 < a*d-b^2

namespace Matrix2

def root (M : Matrix2) := √(M.a * M.d - M.b^2)

def constant (M : Matrix2) : ℝ := (2*π*M.root)⁻¹

def w (M : Matrix2) : ℂ := ⟨-M.b/M.d,M.root/M.d⟩

def dx (M : Matrix2) (p : Lattice) := (1 / coord M.w p).re

def dy (M : Matrix2) (p : Lattice) := (M.w / coord M.w p).re

theorem root_pos (M : Matrix2) : 0 < M.root := sqrt_pos.mpr M.positive

theorem coef_pos (M : Matrix2) : 0 < M.constant :=
  inv_pos.mpr (mul_pos (by positivity) M.root_pos)

theorem root_sq (M : Matrix2) : M.root^2 = M.a*M.d-M.b^2 := sq_sqrt M.positive.le

theorem im_pos (M : Matrix2) : 0 < M.w.im := div_pos M.root_pos M.vertical

theorem real_flux (M : Matrix2) (z : ℂ) :
    M.a*z.re + M.b*(M.w*z).re = M.root*(M.w*z).im ∧
      M.b*z.re + M.d*(M.w*z).re = -M.root*z.im := by
  simp only [Complex.mul_re,Complex.mul_im,w]
  have hd := M.vertical
  constructor
  · field_simp
    linarith only [congrArg (fun x => x*z.re) M.root_sq]
  · field_simp
    ring

theorem flux (M : Matrix2) (p : Lattice) :
    M.a * M.dx p + M.b * M.dy p = M.root*(M.w / coord M.w p).im ∧
    M.b * M.dx p + M.d * M.dy p = -M.root*(1 / coord M.w p).im := by
  simpa only [dx,dy,one_div,div_eq_mul_inv,one_mul] using M.real_flux (1 / coord M.w p)

theorem normalize (M : Matrix2) : M.constant * M.root * (2*π) = 1 := by
  unfold constant
  have := M.root_pos
  field_simp

end Matrix2

open ASM.Paper ASM.Paper.Stationary

def A (z : Plane) := stiffness candidate entropy z

theorem symmetric {z : Plane} (hz : z ∈ liquid) : A z (0,1) (1,0) = A z (1,0) (0,1) := by
  have he : ContDiffAt ℝ 2 entropy (grad candidate z) := by
    simpa [tension] using (Tension.interior_C2 (SmoothGrid.liquid_regular hz).2.2).neg
  simpa only [A,stiffness,neg_apply] using
    congrArg Neg.neg ((he.isSymmSndFDerivAt (by simp)).eq (0,1) (1,0))

theorem vert {z : Plane} (hz : z ∈ liquid) : 0 < A z (0,1) (0,1) := by
  obtain ⟨a,b,ha,_,hab⟩ :=
    Tension.full_bounds (Tension.depth_iff.mpr (SmoothGrid.liquid_regular hz).2.2)
  have h := ((hab _ le_rfl).2.2 (0,1)).1
  have ht : fderiv ℝ tension = -fderiv ℝ entropy := by
    funext q
    simp only [tension, fderiv_neg, Pi.neg_apply]
  rw [ht,fderiv_neg] at h
  exact lt_of_lt_of_le (mul_pos (by positivity)
    (sq_pos_of_pos (norm_pos_iff.mpr (by simp : ((0,1):Plane) ≠ 0)))) h

theorem determinant {z : Plane} (hz : z ∈ liquid) :
    ((activity z)^2 * A z (1,0) (1,0)) * ((activity z)^2 * A z (0,1) (0,1)) -
      ((activity z)^2 * A z (1,0) (0,1))^2 =
        ((activity z)^2)^2 * stiffnessDet candidate entropy z := by
  change _ = ((activity z)^2)^2 *
    (A z (1,0) (1,0) * A z (0,1) (0,1) - A z (1,0) (0,1) * A z (0,1) (1,0))
  rw [symmetric hz]
  ring

def effective {z : Plane} (hz : z ∈ liquid) : Matrix2 where
  a := (activity z)^2 * A z (1,0) (1,0)
  b := (activity z)^2 * A z (1,0) (0,1)
  d := (activity z)^2 * A z (0,1) (0,1)
  vertical := mul_pos (sq_pos_of_pos (activity_pos hz)) (vert hz)
  positive := by
    rw [determinant hz]
    exact mul_pos (sq_pos_of_pos (sq_pos_of_pos (activity_pos hz))) (regular hz).2

theorem effective_constant {z : Plane} (hz : z ∈ liquid) :
    (effective hz).constant = kappa z := by
  simp only [Matrix2.constant,Matrix2.root,effective,determinant hz,
    sqrt_mul (sq_nonneg _),sqrt_sq (sq_nonneg _),kappa,targetVariance,pointVariance]
  simp only [mul_inv,div_eq_mul_inv]
  ring

end Green
end AlternatingHeight.Point
