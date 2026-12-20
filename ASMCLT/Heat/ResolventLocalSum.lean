module

public import ASMCLT.Heat.EffectiveMatrix

@[expose] public section

/-! Each contribution to a cutoff cost may be charged to either endpoint
of the link. This lets a compact set control an exterior cutoff. -/

noncomputable section
open Finset
open scoped Classical

namespace AlternatingHeight.Heat.Network

variable {E V : Type} [Fintype E]
    {b c N : ℝ} {w : E → E → ℝ} {χ ψ : E → ℝ}

theorem split_linkCost (hs : ∀ e f, w e f = w f e) (hp : ∀ e f, 0 ≤ w e f)
    (g h : E → ℝ) (hc : ∀ e f, 0 < w e f → χ e ≠ χ f → g e ≤ h e + h f) :
    ∑ e, linkCost w χ e * g e ≤ 2 * ∑ e, linkCost w χ e * h e := by
  let u (e f : E) := w e f * (χ e - χ f)^2
  have hu (e f) : u e f = u f e := by unfold u; rw [hs e f,sub_sq_comm]
  have ht (e) : linkCost w χ e = (∑ f, u e f) / 2 := rfl
  simp_rw [ht,div_mul_eq_mul_div,sum_mul]
  rw [← Finset.sum_div,← Finset.sum_div,← mul_div_assoc,two_mul]
  refine div_le_div_of_nonneg_right ?_ (by norm_num)
  have ha : (∑ e, ∑ f, u e f * h e) = ∑ e, ∑ f, u e f * h f := by
    rw [sum_comm]
    exact sum_congr rfl fun f _ => sum_congr rfl fun e _ => by rw [hu e f]
  conv_rhs => rhs; rw [ha]
  rw [← sum_add_distrib]
  refine sum_le_sum fun e _ => ?_
  rw [← sum_add_distrib]
  refine sum_le_sum fun f _ => ?_
  rw [← mul_add]
  rcases (hp e f).eq_or_lt with he|he
  · simp [u,← he]
  by_cases hχ : χ e = χ f
  · simp [u,hχ]
  exact mul_le_mul_of_nonneg_left (hc e f he hχ) (mul_nonneg he.le (sq_nonneg _))

def bill (G : Network V E) (b N : ℝ) (w : E → E → ℝ) (ψ χ : E → ℝ) (e : E) :=
  (b * linkCost w χ e / G.mass e)^3 + N * (1 - ψ e ^ 2)

theorem charge_links (G : Network V E) (hb : 0 < b) (hc : 0 < c)
    (hs : ∀ e f, w e f = w f e) (hp : ∀ e f, 0 ≤ w e f) (h : E → ℝ)
    (hu : ∀ e f, 0 < w e f → χ e ≠ χ f → G.bill b N w ψ χ e ≤ h e + h f) :
    linkMoment (G.markWeight b c) (c • w) χ + N * escape (c • w) ψ χ ≤
      2 * ((c / b) * ∑ e, (b * linkCost w χ e) * h e) := by
  have h₁ : linkMoment (G.markWeight b c) (c • w) χ + N * escape (c • w) ψ χ =
      c * ∑ e, linkCost w χ e * G.bill b N w ψ χ e := by
    rw [linkMoment,escape,mul_sum,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro e _
    simp only [linkCost_scale,markWeight,Pi.smul_apply,smul_eq_mul,bill]
    have hm := G.mass_pos e
    field_simp
  rw [h₁]
  apply (mul_le_mul_of_nonneg_left (split_linkCost hs hp _ _ hu) hc.le).trans_eq
  simp_rw [mul_assoc b,← mul_sum]
  rw [← mul_assoc (c/b),div_mul_cancel₀ _ hb.ne']
  ring

end AlternatingHeight.Heat.Network
