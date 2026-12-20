module

public import ASMPoint.SubPrimitive

/-! A sparse selection of reciprocal dyadic scales has its squared sum bounded by four times the sum of the squares. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ASM.Paper.Surface Finset
open scoped Topology Classical BigOperators
namespace AlternatingHeight.Point.Cell.Far
open Heat Contour Moves Green

variable {n k : ℕ} {W : ASM n} {B : Background} {z : Plane} {α : Fin k → Weights}

variable {R J m : ℕ} {x q : ℕ → ℝ}

def frequency (R j : ℕ) := (1:ℝ) / shellScale R j

theorem frequency_pos (R j : ℕ) : 0 < frequency R j :=
  one_div_pos.mpr (Nat.cast_pos.mpr (shellScale_pos R j))

theorem frequency_tail (R : ℕ) (hm : m ≤ J) :
    ∑ j ∈ Ico m J, frequency R j ≤ 2 * frequency R m := by
  let t := fun j => -2 * frequency R j
  have hs (j) (_ : j ∈ Ico m J) : frequency R j = t (j+1) - t j := by
    have he : shellScale R (j+1) = shellScale R j * 2 := by
      rw [shellScale,shellScale,pow_succ,mul_assoc]
    dsimp only [t,frequency]
    rw [he,Nat.cast_mul,Nat.cast_ofNat]
    ring
  rw [sum_congr rfl hs,sum_Ico_sub t hm]
  dsimp only [t]
  linarith only [frequency_pos R J]

theorem frequency_sq {s : Finset ℕ} (R : ℕ) (hs : s ⊆ range J) :
    (∑ j ∈ s, frequency R j)^2 ≤ 4 * ∑ j ∈ s, (frequency R j)^2 := by
  rcases s.eq_empty_or_nonempty with h|h
  · simp [h]
  let m := s.min' h
  have hm : m ∈ s := s.min'_mem h
  have hsub : s ⊆ Ico m J := fun j hj =>
    mem_Ico.mpr ⟨s.min'_le _ hj,mem_range.mp (hs hj)⟩
  have hu := (sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => (frequency_pos R j).le)).trans
    (frequency_tail R (mem_range.mp (hs hm)).le)
  have hl := single_le_sum (f:=fun j => (frequency R j)^2) (fun _ _ => sq_nonneg _) hm
  refine (pow_le_pow_left₀ (sum_nonneg fun j _ => (frequency_pos R j).le) hu 2).trans ?_
  rw [mul_pow,show (2:ℝ)^2 = 4 by norm_num]
  exact mul_le_mul_of_nonneg_left hl (by norm_num)

theorem frequency_average (hJ : 0 < J) (hq : ∀ j, q j = 0 ∨ q j = frequency R j) :
    (J:ℝ) * (𝔼 j ∈ range J, q j)^2 ≤ 4 * (𝔼 j ∈ range J, (q j)^2) := by
  let s := (range J).filter fun j => q j ≠ 0
  have hs : s ⊆ range J := filter_subset _ _
  have hd (j) (hj : j ∈ s) : q j = frequency R j :=
    (hq j).resolve_left (mem_filter.mp hj).2
  have hz (j) (hj : j ∈ range J) (hm : j ∉ s) : q j = 0 := by
    by_contra h
    exact hm (mem_filter.mpr ⟨hj,h⟩)
  rw [expect_eq_sum_div_card,expect_eq_sum_div_card,card_range,
    ← sum_subset hs hz,← sum_subset hs (f:=fun j => (q j)^2)
      (fun j hj hm => by rw [hz j hj hm];norm_num),
    sum_congr rfl hd,sum_congr rfl (fun j hj => congrArg (· ^ 2) (hd j hj))]
  have h : (0:ℝ) < J := by exact_mod_cast hJ
  field_simp
  exact frequency_sq R hs

theorem error_average {K d : ℝ} (hJ : 0 < J) (hK : K^2 ≤ (J:ℝ))
    (hq : ∀ j, q j = 0 ∨ q j = frequency R j)
    (hx : ∀ j ∈ range J, |x j| ≤ 6 * K * d * q j) :
    (𝔼 j ∈ range J, x j)^2 ≤ 144 * d^2 * (𝔼 j ∈ range J, (q j)^2) := by
  have he := (abs_expect_le ..).trans (expect_le_expect hx)
  rw [← mul_expect] at he
  have hu := (mul_le_mul_of_nonneg_right hK (sq_nonneg _)).trans (frequency_average hJ hq)
  refine (sq_le_sq.mpr (he.trans (le_abs_self _))).trans ?_
  calc
    _ = 36 * d^2 * (K^2 * (𝔼 j ∈ range J, q j)^2) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 36 * d^2)).trans_eq (by ring)

end AlternatingHeight.Point.Cell.Far
