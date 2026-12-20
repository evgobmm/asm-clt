module

public import ASMPoint.SubView

/-! Approximate representation of a functional on local tests. The fourth-moment bound suffices because the error is tested in the uniform norm. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ASM.Paper.Surface Finset
open scoped Topology Classical BigOperators
namespace AlternatingHeight.Point.Cell.Sublinear
open Heat Contour Moves Embed SmoothGrid Green

open Real

variable {W : Background}

structure Law (μ : Obs W → ℝ) : Prop where
  mass : 0 ≤ μ 1
  mean : ∀ F, UnitTest F → |μ F| ≤ μ 1
  square : ∀ F, UnitTest F → μ (fun n X => F n X ^ 2) ≤ μ 1
  nonneg : ∀ F, Bdd F → 0 ≤ μ (fun n X => F n X ^ 2)
  expand : ∀ F G, Bdd F → Bdd G → ∀ t : ℝ,
    μ (fun n X => (F n X + t * G n X)^2) =
      μ (fun n X => F n X ^ 2) + 2*t * μ (fun n X => F n X * G n X) +
        t^2 * μ (fun n X => G n X ^ 2)
  average : ∀ T, Local T → Bdd T → ∀ ε > (0:ℝ), ∀ᶠ r in atTop, ∃ c : ℝ,
    ∀ F, UnitTest F →
      |(𝔼 s ∈ Sweep.square 0 r, μ (fun n X => T n X * shift (-s) F n X)) - c * μ F| ≤ ε

structure Paired (μ L : Obs W → ℝ) : Prop where
  linear : ∀ F G, Bdd F → Bdd G → ∀ t : ℝ,
    L (fun n X => F n X + t * G n X) = L F + t * L G
  moment : ∃ C ≥ (0:ℝ), ∀ F A, Bound F A →
    (L F)^2 ≤ C * A * √(μ (fun n X => F n X ^ 2))

variable {μ L : Obs W → ℝ} {ε : ℝ}

theorem Paired.uniform (h : Paired μ L) (hm : Law μ) :
    ∃ C ≥ (0:ℝ), ∀ F, UnitTest F → |L F| ≤ C := by
  obtain ⟨C,hC,hb⟩ := h.moment
  refine ⟨√(C * √(μ 1)),sqrt_nonneg _,fun F hf => ?_⟩
  rw [← Real.sqrt_sq_eq_abs]
  apply sqrt_le_sqrt
  refine (hb F 1 hf.2).trans ?_
  rw [mul_one]
  exact mul_le_mul_of_nonneg_left (sqrt_le_sqrt (hm.square F hf)) hC

theorem penalty {A x m C : ℝ} (hm : 0 ≤ m) (ha : 0 ≤ A) (he : 0 < ε)
    (hx : x^2 ≤ C*A*√m) : 2*x - m - ε*A ≤ (C/ε)^2 := by
  rcases ha.eq_or_lt with ha|ha
  · rw [←ha,mul_zero,zero_mul] at hx
    rw [←ha,mul_zero]
    have h₀ : x = 0 := by nlinarith only [hx]
    rw [h₀]
    linarith only [hm,sq_nonneg (C/ε)]
  have h₁ : 2*x ≤ ε*A + (C/ε)*√m := by
    apply le_of_mul_le_mul_left _ (mul_pos he ha)
    have eq : ε*A * ((C/ε)*√m) = C*A*√m := by field_simp
    rw [mul_add,eq]
    linarith only [hx,sq_nonneg (x-ε*A)]
  linarith only [h₁,sq_nonneg (C/ε - √m),sq_sqrt hm,sq_nonneg (C/ε),hm]

theorem Paired.approx (h : Paired μ L) (hm : Law μ) (he : 0 < ε) :
    ∃ T : Obs W, Local T ∧ Bdd T ∧ ∀ F, UnitTest F →
      |L F - μ (fun n X => T n X * F n X)| ≤ (μ 1 + 2)*ε := by
  let val (T : Obs W) (A : ℝ) := 2*L T - μ (fun n X => T n X ^ 2) - ε*A
  let S := {v | ∃ T A, Local T ∧ Bound T A ∧ v = val T A}
  obtain ⟨C,_,hC⟩ := h.moment
  have hb : BddAbove S := ⟨(C/ε)^2,by
    rintro _ ⟨T,A,_,ha,rfl⟩
    exact penalty (hm.nonneg T ha.bdd) ha.nonneg he (hC T A ha)⟩
  have hs : S.Nonempty := ⟨_,1,1,UnitTest.one.1,UnitTest.one.2,rfl⟩
  obtain ⟨_,⟨T,A,ht,ha,rfl⟩,hmax⟩ := exists_lt_of_lt_csSup hs
    (show sSup S - ε^2 < sSup S from sub_lt_self _ (sq_pos_of_pos he))
  refine ⟨T,ht,ha.bdd,fun F hf => ?_⟩
  have hu (t : ℝ) (e : |t| = ε) :
      2 * t * (L F - μ (fun n X => T n X * F n X)) ≤ (μ 1 + 2)*ε^2 := by
    have H : val (fun n X => T n X + t * F n X) (A+ε) ≤ sSup S := by
      have hh := ha.affine hf.2 t
      rw [e,mul_one] at hh
      exact le_csSup hb ⟨_,_,ht.pair hf.1 (fun a b => a+t*b),hh,rfl⟩
    unfold val at H hmax
    rw [h.linear _ _ ha.bdd hf.2.bdd,hm.expand _ _ ha.bdd hf.2.bdd] at H
    have hv := mul_le_mul_of_nonneg_left (hm.square F hf) (sq_nonneg t)
    have hsq : t^2 = ε^2 := by rw [← e,sq_abs]
    rw [hsq] at hv H
    linarith only [H,hmax,hv]
  have h₁ := hu ε (abs_of_pos he)
  have h₂ := hu (-ε) (by rw [abs_neg,abs_of_pos he])
  rw [abs_le]
  constructor <;> apply le_of_mul_le_mul_left _ he <;>
    linarith only [h₁,h₂,sq_nonneg ε,mul_nonneg hm.mass (sq_nonneg ε)]

end AlternatingHeight.Point.Cell.Sublinear
