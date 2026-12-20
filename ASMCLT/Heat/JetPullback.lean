module

public import ASMCLT.Heat.TiltPullChain
public import ASMCLT.Heat.RigidTranslate

@[expose] public section

/-! A weak physical solution pulls back under an isothermal chart
to a weak scalar-conductivity solution. -/

noncomputable section
open Filter Set MeasureTheory Module
open scoped Topology ContDiff

namespace AlternatingHeight.Heat.Radial
open Effective Effective.Rigid

def matrix (B : Plane → Form) : Tensor := fun x i j => B x (axes j) (axes i)
def current (ρ u : Scalar) : Vector := fun x i => ρ x * d axes i u x

local notation "e₁" => ((1,0) : Plane)
local notation "e₂" => ((0,1) : Plane)

variable {Ω : Set Plane} {X Y : Vector} {u v ρ : Scalar} {q : Plane} {Φ : Plane → Plane}
    {f : OpenPartialHomeomorph Plane Plane} {B : Plane → Form}

theorem stiffness_eq (q : Plane) :
    stiffness q = AlternatingHeight.stiffness ASM.Paper.candidate ASM.Paper.Surface.entropy q := by
  have he : fderiv ℝ tension = -fderiv ℝ ASM.Paper.Surface.entropy := by
    funext p
    simp only [tension,fderiv_neg,Pi.neg_apply]
  rw [stiffness,AlternatingHeight.stiffness,he,fderiv_neg]

theorem flux_apply (B : Plane → Form) (u : Scalar) (x : Plane) (i : Fin 2) :
    flux axes (matrix B) u x i = B x (AlternatingHeight.grad u x) (axes i) := by
  have he : AlternatingHeight.grad u x = d axes 0 u x • axes 0 + d axes 1 u x • axes 1 := by
    ext <;> simp [AlternatingHeight.grad,d,Effective.grad,axes]
  rw [he,map_add,map_smul,map_smul,add_apply,smul_apply,smul_apply,smul_eq_mul,smul_eq_mul]
  unfold flux matrix
  ring

theorem pull_flux (h : Isothermal (B (Φ q)) (fderiv ℝ Φ q) (ρ q))
    (hΦ : DifferentiableAt ℝ Φ q) (hu : DifferentiableAt ℝ u (Φ q))
    (he : u ∘ Φ =ᶠ[𝓝 q] v) :
    pull Φ (flux axes (matrix B) u) q = current ρ v q := by
  let T := fderiv ℝ Φ q
  let a := AlternatingHeight.grad u (Φ q)
  have hd (i : Fin 2) : d axes i v q = pair a (T (axes i)) := by
    rw [d,Effective.grad,← he.fderiv_eq,fderiv_comp q hu hΦ,ContinuousLinearMap.comp_apply]
    exact ASM.Paper.Calibration.expand _ _
  have h₁ := h e₁ a
  have h₂ := h e₂ a
  rw [show J e₁ = -e₂ by ext <;> simp [J],map_neg,
    show pair a (-T e₂) = -pair a (T e₂) by simp [pair]; ring] at h₁
  rw [show J e₂ = e₁ by simp [J]] at h₂
  rw [ASM.Paper.Calibration.expand (B (Φ q) a)] at h₁ h₂
  funext i
  fin_cases i <;>
    simp only [Fin.zero_eta,Fin.isValue,Fin.mk_one,pull,Matrix.cons_val_zero,Matrix.cons_val_one,
      current,hd,flux_apply,axes,Basis.finTwoProd_zero,Basis.finTwoProd_one]
  · change (T e₂).2 * B (Φ q) a e₁ - (T e₂).1 * B (Φ q) a e₂ = ρ q * pair a (T e₁)
    change B (Φ q) a e₁ * (T e₂).2 + B (Φ q) a e₂ * -(T e₂).1 = ρ q * pair a (T e₁) at h₂
    linarith only [h₂]
  change (T e₁).1 * B (Φ q) a e₂ - (T e₁).2 * B (Φ q) a e₁ = ρ q * pair a (T e₂)
  change B (Φ q) a e₁ * (T e₁).2 + B (Φ q) a e₂ * -(T e₁).1 = ρ q * -pair a (T e₂) at h₁
  linarith only [h₁]

end AlternatingHeight.Heat.Radial
