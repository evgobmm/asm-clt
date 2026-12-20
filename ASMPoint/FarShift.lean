module

public import ASMPoint.FluxCharges

/-! Translating the sampling density in sums over marked rises. The rootwise first moments only need a bound near the support of the two densities. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ASM.Paper.Surface Finset
open scoped Topology Classical BigOperators
namespace AlternatingHeight.Point.Cell.Charges
open Heat Contour Moves Green

variable {n k : ℕ} {W : ASM n} {B : Background} {z : Plane} {α : Fin k → Weights}

theorem sigma_shift (ha : ∀ i, Medium.Weight z (α i)) (t : Lattice) :
    Tendsto (fun n => ∑ p ∈ sites n, |sigma α n p - sigma α n (p+t)|) atTop (𝓝 0) := by
  have hi (i : Fin k) : Tendsto (fun n => ∑ p ∈ sites n,
      |α i n (p+t) - α i n p| * |α i n (p+t) + α i n p|) atTop (𝓝 0) := by
    obtain ⟨C,hC,h⟩ := (ha i).stable
    have hd : Tiny (fun n p => |α i n (p+t) - α i n p|) :=
      ((ha i).slow t).of_le (Eventually.of_forall fun _ _ => (abs_abs _).le)
    apply hd.vanish (B:=2*(C+C)) (by positivity)
    filter_upwards [h] with n hn
    simp only [sq_abs]
    exact ((hn.translate t).add hn) _
  have h := tendsto_finsetSum univ fun i _ => hi i
  rw [sum_const_zero] at h
  refine squeeze_zero (fun n => sum_nonneg fun _ _ => abs_nonneg _) (fun n => ?_) h
  conv_rhs => rw [sum_comm]
  refine sum_le_sum fun p _ => ?_
  rw [sigma,sigma,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun i _ => ?_)
  rw [← abs_mul,mul_comm,← sq_sub_sq,abs_sub_comm]

def shiftedMean (α : Fin k → Weights) (t : Lattice) (F : Labels W) :=
  (∑ e, sigma α n (root e+t) * F e) / (Fintype.card (States W) : ℝ)

theorem shiftedMean_root (α : Fin k → Weights) (t : Lattice) (F : Labels W) :
    shiftedMean α t F = ∑ p ∈ sites n, sigma α n (p+t) *
      (𝔼 x : States W, ∑ e ∈ atRoot x p, F e) := by
  rw [shiftedMean,Taylor.roots_sum,sum_div]
  refine sum_congr rfl fun p _ => ?_
  rw [Fintype.expect_eq_sum_div_card,← mul_div_assoc]
  simp only [mul_sum]
  exact congrArg (· / _) (sum_congr rfl fun x _ =>
    sum_congr rfl fun e he => by rw [(mem_atRoot.mp he).2])

theorem shift_limit (ha : ∀ i, Medium.Weight z (α i)) (t : Lattice) (F : Field B)
    {M : ℝ} (_hM : 0 ≤ M)
    (hf : ∀ᶠ n in atTop, ∀ p ∈ sites n, sigma α n p ≠ 0 ∨ sigma α n (p+t) ≠ 0 →
      |𝔼 x : States (B n), ∑ e ∈ atRoot x p, F n e| ≤ M) :
    Tendsto (fun n => mean α (F n) - shiftedMean α t (F n)) atTop (𝓝 0) := by
  have h := (sigma_shift ha t).mul_const M
  rw [zero_mul] at h
  apply squeeze_zero_norm' _ h
  filter_upwards [hf] with n hn
  rw [Real.norm_eq_abs,mean_root,shiftedMean_root,← sum_sub_distrib,sum_mul]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun p hp => ?_)
  rw [← sub_mul,abs_mul]
  by_cases hs : sigma α n p ≠ 0 ∨ sigma α n (p+t) ≠ 0
  · exact mul_le_mul_of_nonneg_left (hn p hp hs) (abs_nonneg _)
  push Not at hs
  simp only [hs.1,hs.2,sub_self,_root_.abs_zero,zero_mul,le_refl]

end AlternatingHeight.Point.Cell.Charges
