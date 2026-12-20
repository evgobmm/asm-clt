module

public import ASMCLT.Heat.Resolvent

/-! A sup norm bound from the killed marked gap. Each level step reduces
the mass of the superlevel set by a factor of four. -/

@[expose] public section
noncomputable section

open Finset
open scoped Classical
namespace AlternatingHeight.Point
open Heat

section
variable {V E I : Type} [Fintype V] [Fintype E] [Fintype I]
  (G : Network V E) (z : I → E → ℝ) (a : I → ℝ)

def clip (t : ℝ) (q : E → ℝ) (e : E) := max (q e - t) 0

private theorem slope_clip (x y t : ℝ) :
    (max (x-t) 0 - max (y-t) 0)^2 ≤ (max (x-t) 0 - max (y-t) 0) * (x-y) := by
  rcases le_total t x with hx | hx <;> rcases le_total t y with hy | hy
  · rw [max_eq_left (sub_nonneg.mpr hx), max_eq_left (sub_nonneg.mpr hy)]
    exact le_of_eq (by ring)
  · rw [max_eq_left (sub_nonneg.mpr hx), max_eq_right (sub_nonpos.mpr hy)]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)]
  · rw [max_eq_right (sub_nonpos.mpr hx), max_eq_left (sub_nonneg.mpr hy)]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)]
  · simp [max_eq_right (sub_nonpos.mpr hx),max_eq_right (sub_nonpos.mpr hy)]

theorem form_clip (hl : ∀ e f, 0 ≤ G.link z a e f) (hk : ∀ e, 0 ≤ G.kappa z a e)
    {t : ℝ} (ht : 0 ≤ t) (q : E → ℝ) :
    G.form z a (clip t q) ≤ G.pairing z a (clip t q) q := by
  rw [G.form_dirichlet,G.pairing_dirichlet]
  apply add_le_add
  · apply div_le_div_of_nonneg_right _ (by norm_num)
    refine sum_le_sum fun e _ => sum_le_sum fun f _ => ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (slope_clip ..) (hl e f)
  · apply sum_le_sum
    intro e _
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (hk e)
    by_cases h : q e ≤ t
    · simp [clip, max_eq_right (sub_nonpos.mpr h)]
    · unfold clip
      rw [max_eq_left (sub_nonneg.mpr (le_of_not_ge h)), sq]
      exact mul_le_mul_of_nonneg_left (sub_le_self _ ht) (sub_nonneg.mpr (le_of_not_ge h))

def tailMass (G : Network V E) (q : E → ℝ) (t : ℝ) :=
  ∑ e, if t < q e then G.mass e else 0

variable {G z a} {C H : ℝ} {q : E → ℝ}

structure Comparison (G : Network V E) (z : I → E → ℝ) (a : I → ℝ) (C : ℝ) : Prop where
  gap : ∀ u, (∑ e, G.mass e * u e ^ 2) ≤ C * G.form z a u
  links : ∀ e f, 0 ≤ G.link z a e f
  killing : ∀ e, 0 ≤ G.kappa z a e
  pos : 0 < C

theorem Comparison.level (h : Comparison G z a C) (hH : 0 < H)
    (hM : ∀ e, G.Mmul z a q e ≤ G.mass e * H)
    {t : ℝ} (ht : 0 ≤ t) :
    4 * tailMass G q (t + 2*C*H) ≤ tailMass G q t := by
  let u := clip t q
  have h₁ : ∑ e, G.mass e * (u e)^2 ≤ C * ∑ e, u e * (G.mass e * H) := by
    apply (h.gap u).trans
    refine mul_le_mul_of_nonneg_left ((form_clip G z a h.links h.killing ht q).trans ?_) h.pos.le
    exact sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (hM e) (le_max_right ..)
  let U := C*H
  have hu : 0 < U := mul_pos h.pos hH
  have h₂ : (∑ e, G.mass e * (u e)^2) ≤ U^2 * tailMass G q t := by
    have hlocal (e : E) :
        2*C*(u e * (G.mass e * H)) ≤ G.mass e * (u e)^2 +
          U^2 * (if t < q e then G.mass e else 0) := by
      split
      · have := mul_nonneg (G.mass_pos e).le (sq_nonneg (u e - C*H))
        unfold U
        linarith only [this]
      · next hn => simp [u,clip,max_eq_right (sub_nonpos.mpr (le_of_not_gt hn))]
    have hh := sum_le_sum (s := univ) (fun e _ => hlocal e)
    rw [← mul_sum,sum_add_distrib,← mul_sum] at hh
    unfold tailMass
    linarith only [h₁,hh]
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hu)
  apply le_trans _ h₂
  rw [tailMass,mul_sum,mul_sum]
  apply sum_le_sum
  intro e _
  split
  · next he =>
    have hh : 2*U ≤ u e := (show 2*U ≤ q e - t by unfold U; linarith only [he]).trans (le_max_left ..)
    exact (show U ^ 2 * (4 * G.mass e) = G.mass e * (2*U)^2 by ring).le.trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hh 2) (G.mass_pos _).le)
  · rw [mul_zero,mul_zero]
    exact mul_nonneg (G.mass_pos _).le (sq_nonneg _)

theorem Comparison.decay (h : Comparison G z a C) (hH : 0 < H)
    (hM : ∀ e, G.Mmul z a q e ≤ G.mass e * H) (k : ℕ) :
    (4:ℝ)^k * tailMass G q (k * (2*C*H)) ≤ ∑ e, G.mass e := by
  induction k with
  | zero =>
    rw [pow_zero,one_mul,tailMass]
    refine sum_le_sum fun e _ => ?_
    split
    · exact le_rfl
    · exact (G.mass_pos e).le
  | succ k ih =>
    rw [pow_succ,Nat.cast_succ,add_mul,one_mul,mul_assoc]
    have hc := h.pos
    exact (mul_le_mul_of_nonneg_left (h.level hH hM (by positivity)) (by positivity)).trans ih

theorem Comparison.sup_bound (h : Comparison G z a C) (hH : 0 < H)
    (hM : ∀ e, G.Mmul z a q e ≤ G.mass e * H) {k : ℕ}
    (hs : (∑ e, G.mass e) < (4:ℝ)^k) (hm : ∀ e, 1 ≤ G.mass e) (e : E) :
    q e ≤ (k:ℝ)*(2*C*H) := by
  by_contra! he
  have hl : 1 ≤ tailMass G q (k*(2*C*H)) := by
    have hz (f : E) (_ : f ∈ univ) :
        0 ≤ if (k:ℝ)*(2*C*H) < q f then G.mass f else 0 := by
      split
      · exact (G.mass_pos f).le
      · exact le_rfl
    have hh := single_le_sum hz (mem_univ e)
    rw [ite_eq_left he] at hh
    exact (hm e).trans hh
  exact hs.not_ge ((le_mul_of_one_le_right (by positivity) hl).trans (h.decay hH hM k))

end
end AlternatingHeight.Point
