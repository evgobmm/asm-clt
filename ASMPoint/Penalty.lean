module

public import ASMPoint.Fourth
public import ASMCLT.Heat.DescendLawBound

/-! A uniform bound on the second moment of the weight in the spatial comparison.
The run estimate is available at every exponential rate. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ASM.Paper.Surface Finset
open scoped Topology Classical BigOperators
namespace AlternatingHeight.Point
open Heat Contour Moves Descend Real

variable {n k d : ℕ} {W : ASM n} {p q : Lattice} {C : ℝ}

def RunControl (W : ASM n) (p : Lattice) (d : ℕ) (C : ℝ) :=
  ∀ k ≤ d, (𝔼 s : States W, if Edge.RawRun s.val p k then (1:ℝ) else 0) ≤
    C * exp (-(49*log 2)*k)

theorem penalty_step (k : ℕ) : 2 * Descend.penalty k ≤ Descend.penalty (k+1) := by
  unfold Descend.penalty
  rw [← pow_succ']
  exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem weight_step (k : ℕ) (M : ASM n) (p : Lattice) :
    weight (k+1) M p = weight k M p +
      if Edge.RawRun M p (k+1) then Descend.penalty (k+1) else 0 := by
  simp only [weight,sum_range_succ,add_assoc]

theorem weight_cap (k : ℕ) (M : ASM n) (p : Lattice) : weight k M p ≤ 2 * Descend.penalty k := by
  induction k with
  | zero => simp [weight,Descend.penalty]
  | succ k ih =>
    rw [weight_step,two_mul]
    apply add_le_add (ih.trans (penalty_step k))
    split
    · exact le_rfl
    · exact (penalty_pos _).le

theorem penalty_balance (k : ℕ) :
    (Descend.penalty k)^2 * exp (-(49*log 2)*k) = (1/2:ℝ)^k := by
  have he : 49 * log 2 * k = ↑(49*k:ℕ) * log 2 := by push_cast; ring
  rw [neg_mul,he,exp_neg,exp_nat_mul,exp_log (by norm_num),Descend.penalty,one_div,inv_pow,
    ← div_eq_mul_inv,div_eq_iff (by positivity),inv_mul_eq_div,eq_div_iff (by positivity),
    ← pow_mul,← pow_add]
  congr 1
  omega

theorem RunControl.weight_second (h : RunControl W p d C) (hC : 0 ≤ C) :
    (𝔼 s : States W, (weight d s.val p)^2) ≤ 1 + 3*C := by
  have hu (k : ℕ) (hk : k ≤ d) :
      (𝔼 s : States W, (weight k s.val p)^2) ≤ 1 + 3*C * (1-(1/2:ℝ)^k) := by
    induction k with
    | zero => simp [weight]
    | succ k ih =>
      have hi := ih (by omega)
      have ht := mul_le_mul_of_nonneg_left (h (k+1) hk) (sq_nonneg (Descend.penalty (k+1)))
      rw [mul_left_comm,penalty_balance,mul_expect] at ht
      have h₁ (s : States W) : (weight (k+1) s.val p)^2 ≤ (weight k s.val p)^2 +
          3 * ((Descend.penalty (k+1))^2 * (if Edge.RawRun s.val p (k+1) then (1:ℝ) else 0)) := by
        rw [weight_step]
        split
        · have ha := (weight_cap k s.val p).trans (penalty_step k)
          linarith only [mul_le_mul_of_nonneg_right ha (penalty_pos (k+1)).le]
        · simp
      apply (expect_le_expect (fun s _ => h₁ s)).trans
      rw [expect_add_distrib,← mul_expect]
      apply (add_le_add hi (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 3))).trans_eq
      rw [pow_succ]
      ring
  exact (hu d le_rfl).trans (add_le_add_right (mul_le_of_le_one_right (by positivity)
    (sub_le_self _ (by positivity))) _)

theorem cost_second (hp : RunControl W p d C) (hq : RunControl W q d C) (hC : 0 ≤ C) :
    (𝔼 s : States W, (costWeight d s.val p q)^2) ≤ 4*(1+3*C) := by
  have he (s : States W) : (costWeight d s.val p q)^2 ≤
      2 * ((weight d s.val p)^2 + (weight d s.val q)^2) := by
    unfold costWeight
    linarith only [sq_nonneg (weight d s.val p - weight d s.val q)]
  apply (expect_le_expect (fun s _ => he s)).trans
  rw [← mul_expect,expect_add_distrib]
  linarith only [hp.weight_second hC,hq.weight_second hC]

theorem weighted_schwarz {ι : Type} [Fintype ι] {H : ℝ}
    {w : ι → ℝ} (hw : ∀ s, 0 < w s) (hm : (𝔼 s, (w s)^2) ≤ H)
    (f T : ι → ℝ) :
    (𝔼 s, T s * f s)^2 ≤ (𝔼 s, (f s)^2 / w s) * √((𝔼 s, (T s)^4) * H) := by
  have he : (𝔼 s, (T s)^2 * w s) ≤ √((𝔼 s, (T s)^4) * H) := by
    apply le_sqrt_of_sq_le
    apply (schwarz _ (fun s => (T s)^4) (fun s => (w s)^2)
      (fun s => by positivity) (fun s => sq_nonneg _)
      (fun s => by exact le_of_eq (by ring))).trans
    exact mul_le_mul_of_nonneg_left hm (expect_nonneg fun _ _ => by positivity)
  have ha (s : ι) := div_nonneg (sq_nonneg (f s)) (hw s).le
  apply (schwarz _ _ _ ha (fun s => mul_nonneg (sq_nonneg (T s)) (hw s).le) ?_).trans
  · exact mul_le_mul_of_nonneg_left he (expect_nonneg fun _ _ => ha _)
  intro s
  have := hw s
  exact le_of_eq (by field_simp)

end AlternatingHeight.Point
