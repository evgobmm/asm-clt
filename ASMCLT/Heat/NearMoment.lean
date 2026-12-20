module

public import ASMCLT.Heat.NearPair

@[expose] public section

/-! Local majorants for the second and fourth moments of a divergence.
The bounds involve only the boundary drift and incidence data up to two
successive near pairs. All sums are unnormalized. -/

noncomputable section
open Finset
open scoped Classical

namespace AlternatingHeight.Heat.Network

variable {V E : Type} [Fintype V] [Fintype E] (G : Network V E)
    (far : E → E → Prop) (b : E → ℝ)

def jumpBound (e : E) :=
  |G.unitJump e * b e| +
    ∑ f, |(G.nearInc far (G.dst e) e f - G.nearInc far (G.src e) e f) * (b f - b e)|

def secondWeight (x : V) :=
  (∑ e, G.touch x e * (|G.unitJump e| * b e ^ 2)) / 2 +
  (∑ e, ∑ f, |G.nearWeight far x e f| * (b e - b f)^2) / 2

def cubeError (e : E) :=
  |b e| * (3 * G.jumpBound far b e + G.jumpBound far b e ^ 2)

def pairWeight (x : V) (e f : E) :=
  |G.nearWeight far x e f| * |b e - b f| *
    (3 * |b e - b f| + G.cubeError far b e + G.cubeError far b f)

def fourthWeight (x : V) :=
  (∑ e, G.touch x e * (2 * |G.unitJump e| * b e ^ 2)) +
  (∑ e, ∑ f, G.pairWeight far b x e f) / 2

variable {G far b}

omit [Fintype V] in
theorem FarCancel.abs_jump (h : G.FarCancel far b) (e : E) :
    |G.jump (G.div b) e| ≤ G.jumpBound far b e := by
  rw [h.jump_div]
  exact (abs_add_le _ _).trans (add_le_add le_rfl (abs_sum_le_sum_abs _ _))

theorem FarCancel.second_le (h : G.FarCancel far b) :
    ∑ x, (G.div b x)^2 ≤ ∑ x, G.secondWeight far b x := by
  rw [h.second_moment,sub_eq_add_neg]
  simp only [secondWeight,sum_add_distrib,← Finset.sum_div]
  apply add_le_add
  · rw [sum_comm,Finset.sum_div]
    apply sum_le_sum
    intro e _
    simp only [← sum_mul,show (∑ x, G.touch x e) = G.mult e * (1+1) by
      simpa using G.sum_touch (fun _ => 1) e]
    have := mul_le_mul_of_nonneg_left (le_abs_self (G.unitJump e)) (G.mult_pos e).le
    linarith only [mul_le_mul_of_nonneg_right this (sq_nonneg (b e))]
  rw [← neg_div]
  simp only [← sum_neg_distrib]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  refine sum_le_sum fun x _ => sum_le_sum fun e _ => sum_le_sum fun f _ => ?_
  rw [← neg_mul]
  exact mul_le_mul_of_nonneg_right (neg_le_abs _) (sq_nonneg _)

private theorem cube_error {a c L : ℝ} (h : |c-a| ≤ L) :
    |c^2 + c*a + a^2 - 3*a^2| ≤ (1+a^2) * (3*L + L^2) := by
  have hl : 0 ≤ L := (abs_nonneg _).trans h
  have ha : |a| ≤ 1+a^2 := abs_le.mpr (by constructor <;> nlinarith [sq_nonneg (a-1),sq_nonneg (a+1)])
  rw [show c^2+c*a+a^2-3*a^2 = (3*a)*(c-a) + (c-a)^2 by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 3),abs_of_nonneg (sq_nonneg (c-a)),mul_add]
  apply add_le_add
  · rw [← mul_assoc,mul_comm _ (3:ℝ)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left ha (by norm_num)) h (abs_nonneg _) (by positivity)
  exact (sq_le_sq.mpr (h.trans (le_abs_self _))).trans
    (le_mul_of_one_le_left (sq_nonneg _) (le_add_of_nonneg_right (sq_nonneg _)))

namespace FarCancel

variable (h : G.FarCancel far b)
include h

omit [Fintype V] in
private theorem cubic_error (x : V) (e : E) (hinc : G.inc x e ≠ 0) :
    |G.cubic b e - b e * (3 * G.div b x ^ 2)| ≤
      (1 + G.div b x ^ 2) * G.cubeError far b e := by
  rw [cubic,← mul_sub,abs_mul,cubeError,mul_left_comm (1+_)]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  have ht := h.abs_jump e
  unfold jump at ht
  unfold cubeFactor
  by_cases he : G.src e = x
  · subst x
    exact cube_error ht
  have hd : G.dst e = x := by
    by_contra hn
    exact hinc (by simp [inc,he,hn])
  subst x
  rw [abs_sub_comm] at ht
  rw [show ∀ a b : ℝ, a^2+a*b+b^2 = b^2+b*a+a^2 by intros; ring]
  exact cube_error ht

omit [Fintype V] in
private theorem cubic_diff (x : V) (e f : E) (he : G.inc x e ≠ 0) (hf : G.inc x f ≠ 0) :
    |G.cubic b e - G.cubic b f| ≤ (1 + G.div b x ^ 2) *
      (3 * |b e - b f| + G.cubeError far b e + G.cubeError far b f) := by
  let A := 3 * G.div b x ^ 2
  rw [show G.cubic b e - G.cubic b f =
      (b e - b f)*A + (G.cubic b e - b e*A) - (G.cubic b f - b f*A) by ring,
    mul_add,mul_add]
  apply (abs_sub _ _).trans
  refine add_le_add ((abs_add_le _ _).trans (add_le_add ?_ (h.cubic_error x e he)))
    (h.cubic_error x f hf)
  have ha : 0 ≤ A := by unfold A; positivity
  rw [abs_mul,abs_of_nonneg ha]
  unfold A
  nlinarith [abs_nonneg (b e - b f)]

omit [Fintype V] in
theorem pair_le (x : V) (e f : E) :
    -(G.nearWeight far x e f * (b e - b f) * (G.cubic b e - G.cubic b f)) ≤
      (1 + G.div b x ^ 2) * G.pairWeight far b x e f := by
  by_cases hw : G.nearWeight far x e f = 0
  · simp [pairWeight,hw]
  have he : G.inc x e ≠ 0 := fun h => hw (by simp [nearWeight,h])
  have hf : G.inc x f ≠ 0 := fun h => hw (by simp [nearWeight,nearInc,h])
  apply (neg_le_abs _).trans
  rw [abs_mul,abs_mul,pairWeight, mul_left_comm (1+_)]
  exact mul_le_mul_of_nonneg_left (h.cubic_diff x e f he hf) (by positivity)

end FarCancel

private theorem boundary_le (G : Network V E) (b : E → ℝ) (e : E) :
    G.mult e * G.unitJump e * b e * G.cubic b e ≤
      ∑ x, (1 + G.div b x ^ 2) * (G.touch x e * (2 * |G.unitJump e| * b e ^ 2)) := by
  have he : |G.cubeFactor (G.div b) e| ≤
      2 * ((1 + G.div b (G.dst e)^2) + (1 + G.div b (G.src e)^2)) := by
    unfold cubeFactor
    apply abs_le.mpr
    constructor <;> nlinarith [sq_nonneg (G.div b (G.dst e) - G.div b (G.src e)),
      sq_nonneg (G.div b (G.dst e) + G.div b (G.src e))]
  apply (le_abs_self _).trans
  rw [cubic,show ∀ m k a c : ℝ, m*k*a*(a*c) = m*k*a^2*c by intros; ring,
    abs_mul,abs_mul,abs_mul,abs_of_pos (G.mult_pos e),abs_of_nonneg (sq_nonneg (b e))]
  have hm := G.mult_pos e
  apply (mul_le_mul_of_nonneg_left he (by positivity)).trans_eq
  simp only [← mul_assoc,← sum_mul]
  rw [show (∑ x, (1+G.div b x^2) * G.touch x e) =
      (∑ x, G.touch x e * (1+G.div b x^2)) from sum_congr rfl fun _ _ => mul_comm _ _,
    G.sum_touch (fun x => 1 + G.div b x ^ 2)]
  ring

theorem FarCancel.fourth_local (h : G.FarCancel far b) :
    ∑ x, G.div b x ^ 4 ≤ ∑ x, (1 + G.div b x ^ 2) * G.fourthWeight far b x := by
  rw [h.fourth_moment,sub_eq_add_neg]
  simp only [fourthWeight,mul_add,sum_add_distrib]
  apply add_le_add
  · apply (sum_le_sum (s := univ) fun e _ => boundary_le G b e).trans_eq
    rw [sum_comm]
    simp only [mul_sum]
  rw [← neg_div]
  simp only [← sum_neg_distrib,← mul_div_assoc,← Finset.sum_div,mul_sum]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact sum_le_sum fun x _ => sum_le_sum fun e _ => sum_le_sum fun f _ => h.pair_le x e f

theorem FarCancel.fourth_le (h : G.FarCancel far b) :
    ∑ x, G.div b x ^ 4 ≤ Fintype.card V + 2 * ∑ x, G.fourthWeight far b x ^ 2 := by
  have hs : (∑ x, (1 + G.div b x ^ 2) * G.fourthWeight far b x) ≤
      ∑ x, (1/2 + G.div b x ^ 4 / 2 + G.fourthWeight far b x ^ 2) := by
    apply sum_le_sum
    intro x _
    nlinarith only [sq_nonneg (1-G.fourthWeight far b x),
      sq_nonneg (G.div b x ^ 2-G.fourthWeight far b x)]
  simp only [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← Finset.sum_div] at hs
  linarith only [h.fourth_local,hs]

end AlternatingHeight.Heat.Network
