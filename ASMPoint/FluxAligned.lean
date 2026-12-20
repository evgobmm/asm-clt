module

public import ASMPoint.FluxTotals
public import ASMPoint.FarShift

/-! Changing the center weight for a bounded internal link observable. -/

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

def alignedRow (L : ℕ) (h : Lattice) (b : Labels V) (H : Data V) (t : Lattice)
    (e : Rises V) :=
  ∑ f, (H (root e+t,e.lo) e - H (root e+t,e.lo) f) * finiteLink L h b e f

theorem aligned_shifted (α : Fin k → Weights) (L : ℕ) (h : Lattice) (b : Labels V)
    (H : Data V) (t : Lattice) :
    Charges.shiftedMean α t (alignedRow L h b H t) = shifted L α h b H t := by
  simp only [Charges.shiftedMean,alignedRow,shifted,mul_sum,mul_assoc]

variable {C K : ℝ} {H : Data V}

theorem vanishes_long {b : Labels V} (he : L < #e.support) (f : Rises V) :
    finiteLink L h b e f = 0 :=
  not_ne_iff.mp fun hk => he.not_ge (pair_of_link hk).1

theorem aligned_bound {b : Labels V} (hk : 0 ≤ K) (hH : ∀ X e, |H X e| ≤ K)
    (hc : ∀ e, (∑ f, |finiteLink L h b e f|) ≤ C)
    (t : Lattice) (e : Rises V) :
    |alignedRow L h b H t e| ≤ (2*K)*C := by
  apply (abs_sum_le_sum_abs ..).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (hc e) (by positivity : 0 ≤ 2*K))
  rw [mul_sum]
  refine sum_le_sum fun f _ => ?_
  rw [abs_mul,two_mul]
  exact mul_le_mul_of_nonneg_right
    ((abs_sub ..).trans (add_le_add (hH _ _) (hH _ _))) (abs_nonneg _)

theorem aligned_limit (ha : ∀ i, Medium.Weight z (α i)) (L : ℕ) (h : Lattice)
    (hb : Cell.Local b) {H : ∀ n, Data (W n)} (hk : 0 ≤ K) (hH : ∀ n X e, |H n X e| ≤ K)
    (t : Lattice) :
    Tendsto (fun n => Charges.mean α (alignedRow L h (b n) (H n) t) -
      shifted L α h (b n) (H n) t) atTop (𝓝 0) := by
  obtain ⟨C,hC,hc⟩ := link_row L h hb
  simp only [← aligned_shifted]
  refine Charges.shift_limit ha t (fun n => alignedRow L h (b n) (H n) t)
    (roomBound_nn L (by positivity : 0 ≤ (2*K)*C)) (Eventually.of_forall ?_)
  intro n p _ _
  apply mean_at (by positivity) _ (aligned_bound hk (hH n) (hc n) t)
  intro e he
  simp only [alignedRow,vanishes_long he,mul_zero,sum_const_zero]

def aligned (L R : ℕ) (α : Fin k → Weights) (h : Lattice) (b : Labels V) (H : Data V) :=
  𝔼 t ∈ Sweep.square 0 R, Charges.mean α (alignedRow L h b H t)

theorem center_limit (ha : ∀ i, Medium.Weight z (α i)) (hR : L ≤ R) (h : Lattice)
    (hb : Cell.Local b) {H : ∀ n, Data (W n)} (hk : 0 ≤ K) (hH : ∀ n X e, |H n X e| ≤ K)
    (D : ℕ) :
    Tendsto (fun n => aligned L R α h (b n) (H n) -
      centerPair L R h (b n) (mixture W α D n) (H n)) atTop (𝓝 0) := by
  have he := tendsto_finsetSum (Sweep.square 0 R)
    (fun t _ => aligned_limit ha L h hb hk hH t)
  rw [sum_const_zero] at he
  have ht := he.div_const (#(Sweep.square 0 R):ℝ)
  rw [zero_div] at ht
  apply ht.congr'
  filter_upwards [mixture_full ha W D] with n hn
  rw [aligned,expand hn hR,← expect_sub_distrib,expect_eq_sum_div_card]

end Centering
end AlternatingHeight.Point.Cell
