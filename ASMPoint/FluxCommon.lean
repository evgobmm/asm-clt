module

public import ASMPoint.FluxTranslation

/-! Alignment of the signed marked data for a finite link observable. -/

@[expose] public section
noncomputable section

open Filter ASM.Paper.Surface Finset
open scoped Topology Classical BigOperators
namespace AlternatingHeight.Point.Cell
open Heat Contour Moves Green

namespace Centering
open Sublinear

variable {n k r R L D : ℕ} {V : ASM n} {W : Background} {ω : Ultrafilter ℕ}
  {z : Plane} {α : Fin k → Weights} {Q : Fin k → Field W} {P : Plan} {κ : ℝ}
  {h t : Lattice} {b : Field W} {A : Ensemble V} {e f : Rises V}

theorem sigma_joint (α : Fin k → Weights) (Q : Fin k → Field W) (n : ℕ)
    (X : Frame (W n)) (e f : Rises (W n)) :
    sigma α n X.1 * (joint α Q n X e - joint α Q n X f) =
      ∑ i, α i n X.1 * (Q i n e - Q i n f) := by
  by_cases h : sigma α n X.1 = 0
  · simp only [h,sigma_zero.mp h,zero_mul,sum_const_zero]
  simp only [joint,← sub_div,mul_div_cancel₀ _ h,mul_sub,sum_sub_distrib]

theorem diff_signed (L : ℕ) (α : Fin k → Weights) (Q : Fin k → Field W)
    (h : Lattice) (b : Field W) (t : Lattice) (n : ℕ) :
    Centering.shifted L α h (b n) (joint α Q n) t - pairingAt L α Q h b n =
      ∑ i, signed L (fun p => α i n (p+t)-α i n p) h (b n) (Q i n) := by
  rw [shifted,pairingAt,← sub_div]
  simp only [signed,← sum_div]
  refine congrArg (· / _) ?_
  conv_rhs => rw [sum_comm]
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun e _ => ?_
  conv_rhs => rw [sum_comm]
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun f _ => ?_
  have hx := sigma_joint α Q n (root e+t,e.lo) e f
  dsimp only at hx
  rw [hx,← sub_mul,← sum_sub_distrib]
  simp only [sub_mul,sum_sub_distrib,sum_mul]

theorem expectation_limit {ι : Type} (S : Finset ι) {g : ℕ → ι → ℝ}
    (h : ∀ i ∈ S, Tendsto (fun n => g n i) (ω : Filter ℕ) (𝓝 0)) :
    Tendsto (fun n => 𝔼 i ∈ S, g n i) (ω : Filter ℕ) (𝓝 0) := by
  simpa only [sum_const_zero,zero_div,expect_eq_sum_div_card] using
    (tendsto_finsetSum S h).div_const (#S:ℝ)

end Centering
open Centering

theorem center_pairing {k : ℕ} {W : Background} {ω : Ultrafilter ℕ} {z : Plane}
    {α : Fin k → Weights} {Q : Fin k → Field W}
    (hω : (ω : Filter ℕ) ≤ atTop) (hp : Cluster ω z α Q) (L : ℕ) (h : Lattice)
    {b : Field W} (hb : Local b) (R D : ℕ) (hR : L ≤ R) :
    Tendsto (fun n => centerPair L R h (b n) (mixture W α D n) (joint α Q n) -
      pairingAt L α Q h b n) (ω : Filter ℕ) (𝓝 0) := by
  have ht (t : Lattice) :
      Tendsto (fun n => Centering.shifted L α h (b n) (joint α Q n) t - pairingAt L α Q h b n)
        (ω : Filter ℕ) (𝓝 0) := by
    simp only [diff_signed]
    simpa only [sum_const_zero] using tendsto_finsetSum univ (fun i _ =>
      signed_limit hω (hp i).modest L h hb ((hp i).weight.slow t))
  apply (expectation_limit (Sweep.square 0 R) (g:=fun n t =>
    Centering.shifted L α h (b n) (joint α Q n) t - pairingAt L α Q h b n) (fun t _ => ht t)).congr'
  filter_upwards [(mixture_full (fun i => (hp i).weight) W D).filter_mono hω] with n hn
  rw [expand hn hR,expect_sub_distrib,expect_const (square_ne ..)]

end AlternatingHeight.Point.Cell
