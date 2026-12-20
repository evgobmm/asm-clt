module

public import ASMPoint.Path

/-! Logarithmic energy of the dyadic averaging chain in dimension two. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ASM.Paper.Surface Finset
open scoped Topology Classical BigOperators
namespace AlternatingHeight.Point
open Heat Contour Moves

open Real

variable {r d j : ℕ} {v p : Lattice} {S : Finset Lattice}
    {f b : Lattice → ℝ}

theorem row_sum (v : Lattice) (d : ℕ) (b : Lattice → ℝ) :
    (∑ p ∈ Sweep.square v d, ∑ a ∈ axis v.1 d, b (a,p.2)) =
      (2*(d:ℝ)+1) * ∑ p ∈ Sweep.square v d, b p := by
  rw [axes,sum_product,sum_product]
  simp only [sum_const,nsmul_eq_mul,axis_card,Nat.cast_add,Nat.cast_mul,
    Nat.cast_ofNat,Nat.cast_one]
  rw [sum_comm]

theorem column_sum (v : Lattice) (d : ℕ) (b : Lattice → ℝ) :
    (∑ t ∈ Sweep.square v d, ∑ a ∈ axis v.2 d, b (t.1,a)) =
      (2*(d:ℝ)+1) * ∑ p ∈ Sweep.square v d, b p := by
  rw [axes,sum_product,sum_product]
  simp only [sum_const,nsmul_eq_mul,axis_card,Nat.cast_add,Nat.cast_mul,
    Nat.cast_ofNat,Nat.cast_one,← mul_sum]

def boxMean (v : Lattice) (r : ℕ) (f : Lattice → ℝ) :=
  𝔼 p ∈ Sweep.square v r, f p

theorem Controlled.variation (h : Controlled f b (Sweep.square v d)) :
    (∑ p ∈ Sweep.square v d, |f p - boxMean v d f|) ≤
      4 * (2*(d:ℝ)+1) * ∑ p ∈ Sweep.square v d, b p := by
  let H := Sweep.square v d
  let u (p : Lattice) := ∑ a ∈ axis v.1 d, b (a,p.2)
  let w (t : Lattice) := ∑ a ∈ axis v.2 d, b (t.1,a)
  have ha (p) (hp : p ∈ H) : |f p - boxMean v d f| ≤ 2 * u p + 2 * (𝔼 t ∈ H, w t) := by
    have he : (𝔼 t ∈ H, (f p - f t)) = f p - boxMean v d f := by
      rw [expect_sub_distrib,expect_const (square_ne _ _)]; rfl
    rw [← he]
    apply (abs_expect_le ..).trans
    apply (expect_le_expect (f := fun t => |f p - f t|)
      (g := fun t => 2 * u p + 2 * w t) (s := H) (fun t ht => h.path hp ht)).trans
    rw [expect_add_distrib,expect_const (square_ne _ _),← mul_expect]
  have h₁ := (@row_sum v d b)
  have h₂ := (@column_sum v d b)
  change ∑ p ∈ H, u p = _ at h₁
  change ∑ p ∈ H, w p = _ at h₂
  apply (sum_le_sum ha).trans_eq
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,expect_eq_sum_div_card,h₁,h₂]
  have : 0 < (#H:ℝ) := by exact_mod_cast (card_pos.mpr (square_ne _ _))
  field_simp
  ring

theorem Controlled.increment (h : Controlled f b (Sweep.square v (2*r))) (hr : 0 < r) :
    |boxMean v r f - boxMean v (2*r) f| ≤
      20 * (∑ p ∈ Sweep.square v (2*r), b p) / r := by
  let M := boxMean v (2*r) f
  have he : boxMean v r f - M = 𝔼 p ∈ Sweep.square v r, (f p - M) := by
    rw [expect_sub_distrib,expect_const (square_ne ..)]; rfl
  change |boxMean v r f - M| ≤ _
  rw [he]
  apply (abs_expect_le ..).trans
  rw [expect_eq_sum_div_card]
  have hh := (sum_le_sum_of_subset_of_nonneg (square_sub v (by omega : r ≤ 2*r))
    (fun _ _ _ => abs_nonneg _)).trans h.variation
  apply (div_le_div_of_nonneg_right hh (by positivity)).trans
  rw [Triangle.card_square]
  push_cast
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  let a := ∑ p ∈ Sweep.square v (2*r), b p
  have ha : 0 ≤ a := sum_nonneg fun p _ => h.nn p
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hm : 4 * (2 * (2 * (r:ℝ)) + 1) * r ≤ 20 * (2 * (r:ℝ) + 1)^2 := by nlinarith
  linarith only [mul_le_mul_of_nonneg_right hm ha]

def tollWeight (v : Lattice) : ℕ → Lattice → ℝ
  | 0, _ => 0
  | j+1, p => tollWeight v j p + if p ∈ Sweep.square v (2^(j+1)) then (2^j:ℝ)⁻¹ else 0

theorem weight_nn (v : Lattice) (j : ℕ) (p : Lattice) : 0 ≤ tollWeight v j p := by
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    rw [tollWeight]
    apply add_nonneg ih
    split <;> positivity

theorem square_card_bound (v : Lattice) (j : ℕ) :
    (#(Sweep.square v (2^(j+1))) : ℝ) ≤ 25*(2^j:ℝ)^2 := by
  rw [Triangle.card_square]
  push_cast
  rw [pow_succ (2:ℝ) j]
  have : (1:ℝ) ≤ 2^j := one_le_pow₀ (by norm_num)
  nlinarith

theorem weight_sum (v : Lattice) (j : ℕ) (S : Finset Lattice) :
    (∑ p ∈ S, tollWeight v j p) ≤ 25*(2:ℝ)^j := by
  induction j with
  | zero => simp [tollWeight]
  | succ j ih =>
    simp only [tollWeight,sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul]
    have hc := (Nat.cast_le.mpr (card_le_card (show
        (S.filter fun p => p ∈ Sweep.square v (2^(j+1))) ⊆ Sweep.square v (2^(j+1)) from
        fun _ h => (mem_filter.mp h).2))).trans (square_card_bound v j)
    exact (add_le_add ih (mul_le_mul_of_nonneg_right hc (by positivity))).trans_eq
      (by rw [pow_succ]; field_simp; ring)

theorem weight_l2 (v : Lattice) (j : ℕ) (S : Finset Lattice) :
    (∑ p ∈ S, (tollWeight v j p)^2) ≤ 75*j := by
  induction j with
  | zero => simp [tollWeight]
  | succ j ih =>
    let H := Sweep.square v (2^(j+1))
    have he (p : Lattice) : (tollWeight v (j+1) p)^2 ≤
        (tollWeight v j p)^2 + 2*(2^j:ℝ)⁻¹*tollWeight v j p +
        (if p ∈ H then (2^j:ℝ)⁻¹^2 else 0) := by
      rw [tollWeight]
      by_cases h : p ∈ H
      · rw [ite_eq_left h,ite_eq_left h]; exact le_of_eq (by ring)
      rw [ite_eq_right h,ite_eq_right h,add_zero,add_zero]
      exact le_add_of_nonneg_right (mul_nonneg (by positivity) (weight_nn ..))
    apply (sum_le_sum fun p _ => he p).trans
    rw [sum_add_distrib,sum_add_distrib,← mul_sum,← sum_filter,sum_const,nsmul_eq_mul]
    have hc : (#(S.filter fun p => p ∈ H):ℝ) ≤ 25*(2^j:ℝ)^2 :=
      (Nat.cast_le.mpr (card_le_card (show (S.filter fun p => p ∈ H) ⊆ H from
        fun _ h => (mem_filter.mp h).2))).trans (square_card_bound v j)
    apply (add_le_add (add_le_add ih (mul_le_mul_of_nonneg_left
      (weight_sum v j S) (by positivity))) (mul_le_mul_of_nonneg_right hc (by positivity))).trans_eq
    push_cast
    field_simp
    ring

end AlternatingHeight.Point
