module

public import ASMPoint.Dyadic

/-! Evaluation at a point costs at most the square root of the logarithm. The proof uses the accumulated weight of a bond over all dyadic scales. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ASM.Paper.Surface Finset
open scoped Topology Classical BigOperators
namespace AlternatingHeight.Point
open Heat Contour Moves

open Real

variable {r d j A n : ℕ} {v p : Lattice} {S : Finset Lattice}
    {f b : Lattice → ℝ} {X Y : ℝ}

theorem Controlled.chain (h : Controlled f b S) (hs : Sweep.square v (2^j) ⊆ S) :
    |boxMean v 1 f - boxMean v (2^j) f| ≤ 20 * ∑ p ∈ S, tollWeight v j p * b p := by
  induction j with
  | zero => simp [tollWeight]
  | succ j ih =>
    have hi := ih ((square_sub v (pow_le_pow_right₀ (by norm_num) (Nat.le_succ j))).trans hs)
    have ht := h.restrict hs
    rw [pow_succ'] at ht
    have he := ht.increment (by positivity)
    apply (abs_sub_le _ (boxMean v (2^j) f) _).trans
    apply (add_le_add hi (by simpa only [pow_succ' (2:ℕ)] using he :
      |boxMean v (2^j) f - boxMean v (2^(j+1)) f| ≤
      20 * (∑ p ∈ Sweep.square v (2^(j+1)), b p) / ↑(2^j:ℕ))).trans_eq
    simp only [tollWeight,add_mul,ite_mul,zero_mul,sum_add_distrib,← sum_filter]
    have ha : (S.filter fun p => p ∈ Sweep.square v (2^(j+1))) = Sweep.square v (2^(j+1)) := by
      ext p
      exact mem_filter.trans (and_iff_right_of_imp fun hp => hs hp)
    rw [ha,← mul_sum]
    push_cast
    ring

theorem Controlled.log_chain (h : Controlled f b S) (hs : Sweep.square v (2^j) ⊆ S)
    (hx : 0 ≤ X) (hb : (∑ p ∈ S, (b p)^2) ≤ X^2) :
    |f v - boxMean v (2^j) f| ≤ (8 + 20*√(75*j)) * X := by
  have hs' := (square_sub v (one_le_pow₀ (by norm_num : (1:ℕ) ≤ 2) (n:=j))).trans hs
  have h₁ : |f v - boxMean v 1 f| ≤ 8 * X := by
    have hh : (𝔼 p ∈ Sweep.square v 1, (f v - f p)) = f v - boxMean v 1 f := by
      rw [expect_sub_distrib,expect_const (square_ne _ _)]; rfl
    rw [← hh]
    apply (abs_expect_le ..).trans
    apply expect_le (square_ne _ _)
    intro p hp
    apply (h.near hs' (square_center v _) hp).trans
    exact (mul_le_mul (by
      have hp : √(2*↑(1:ℕ)+1) ≤ (2:ℝ) := sqrt_le_iff.mpr (by norm_num)
      linarith) (sqrt_le_iff.mpr ⟨hx,hb⟩) (sqrt_nonneg _) (by norm_num))
  have h₂ : (∑ p ∈ S, tollWeight v j p * b p) ≤ √(75*j)*X := by
    apply le_of_sq_le_sq _ (mul_nonneg (sqrt_nonneg _) hx)
    rw [mul_pow,sq_sqrt (by positivity)]
    exact (sum_mul_sq_le_sq_mul_sq S (tollWeight v j) b).trans
      (mul_le_mul (weight_l2 ..) hb (sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
  exact (abs_sub_le _ (boxMean v 1 f) _).trans
    ((add_le_add h₁ ((h.chain hs).trans (mul_le_mul_of_nonneg_left h₂
      (by norm_num : (0:ℝ) ≤ 20)))).trans_eq (by ring))

theorem dyadic_mean (hs : Sweep.square v (2^j) ⊆ S) (hy : 0 ≤ Y)
    (hf : (∑ p ∈ S, (f p)^2) ≤ (n*Y)^2) (ha : n ≤ (2*2^j+1)*(2*A)) :
    |boxMean v (2^j) f| ≤ 2*A*Y := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,boxMean]
  apply (square_expect (square_ne _ _) _).trans
  rw [expect_eq_sum_div_card,Triangle.card_square]
  push_cast
  rw [div_le_iff₀ (by positivity),← mul_pow]
  apply (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => sq_nonneg _)).trans
  apply hf.trans
  apply pow_le_pow_left₀ (by positivity)
  rw [mul_comm _ (2*(2:ℝ)^j+1),← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast ha) hy

theorem log_index (hd : 0 < d) (h : d ≤ n) :
    √(75 * (Nat.log 2 d:ℝ)) ≤ √(75/log 2) * √(log n) := by
  have hp : 0 < log 2 := log_pos (by norm_num)
  rw [← sqrt_mul (by positivity)]
  apply sqrt_le_sqrt
  have ha : (2:ℝ)^(Nat.log 2 d) ≤ n := by
    exact_mod_cast (Nat.pow_log_le_self 2 hd.ne').trans h
  have he := log_le_log (by positivity) ha
  rw [log_pow] at he
  rw [div_mul_eq_mul_div,le_div_iff₀ hp]
  linarith

def logCost := 8 + 20*√(75/log 2)

theorem Controlled.log_estimate (h : Controlled f b (Sweep.square v d)) (hd : 0 < d)
    (hdn : d ≤ n) (ha : n ≤ d * (2*A)) (hn : 1 ≤ log n)
    (hx : 0 ≤ X) (hy : 0 ≤ Y) (hb : (∑ p ∈ Sweep.square v d, (b p)^2) ≤ X^2)
    (hf : (∑ p ∈ Sweep.square v d, (f p)^2) ≤ (n*Y)^2) :
    |f v| ≤ (logCost*X + 2*A*Y) * √(log n) := by
  let j := Nat.log 2 d
  have hs := square_sub v (Nat.pow_log_le_self 2 hd.ne')
  have h₁ := h.log_chain hs hx hb
  have hh : d ≤ 2 * 2^j + 1 := by
    have he : d < 2^(j+1) := Nat.lt_pow_succ_log_self (by norm_num) _
    rw [pow_succ'] at he
    omega
  have h₂ := dyadic_mean hs hy hf (ha.trans (Nat.mul_le_mul_right _ hh))
  have h₃ := mul_le_mul_of_nonneg_right (log_index hd hdn) hx
  have hr := Real.one_le_sqrt.mpr hn
  have h₄ := mul_le_mul_of_nonneg_left hr (show 0 ≤ 8 * X + 2*A*Y by positivity)
  have h₅ := abs_sub_le (f v) (boxMean v (2^j) f) 0
  rw [sub_zero,sub_zero] at h₅
  unfold logCost
  linarith only [h₁,h₂,h₃,h₄,h₅]

end AlternatingHeight.Point
