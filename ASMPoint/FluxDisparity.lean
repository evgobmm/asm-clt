module

public import ASMPoint.FluxAligned
public import ASMPoint.Shift

/-! Averaging the primitive for both ends of a link at a common center
incurs only the translation error at the boundary of a square. -/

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
variable {C : ℝ}

def centerValue (R : ℕ) (H : Data V) (e f : Rises V) :=
  𝔼 t ∈ Sweep.square 0 R, H (root e+t,e.lo) f

theorem aligned_eq (L R : ℕ) (α : Fin k → Weights) (h : Lattice) (b : Labels V)
    (H : Data V) :
    aligned L R α h b H = Charges.mean α (fun e => ∑ f,
      (centerValue R H e e - centerValue R H e f) * finiteLink L h b e f) := by
  simp only [aligned,Charges.mean,alignedRow,div_eq_mul_inv,← expect_mul,← mul_expect,
    expect_sum_comm,expect_sub_distrib,centerValue]

theorem own_value (he : #e.support ≤ P.R) (A : Ensemble V) (r : ℕ) (H : Data V) :
    dbox P A r H e = centerValue P.R (centerData P A r H) e e := by
  simp only [dbox,dterm,ite_eq_left he,centerValue,centerData]

theorem pair_shift (hf : FitsPair L e f) (hR : L ≤ P.R)
    (A : Ensemble V) (r : ℕ) (H : Data V) :
    |centerValue P.R (centerData P A r H) e f -
      centerValue P.R (centerData P A r H) f f| ≤ boundaryCost P.R L P.K := by
  let g := fun t => primitive P A r H (root e+t,f.lo) f
  have hg (y) : |g y| ≤ P.K := label_le ..
  have hs : root f-root e ∈ Sweep.square 0 L := by simpa [radius] using hf.root_mem
  have he (t : Lattice) : g (t + (root f-root e)) =
      primitive P A r H (root f+t,f.lo) f := by
    unfold g
    rw [show root e+(t+(root f-root e)) = root f+t by abel]
  have hx := shift_average 0 hR hs hg
  rw [abs_sub_comm]
  simp only [he] at hx
  exact hx

theorem boundary_cost (hk : Tuned P κ) (L : ℕ) :
    boundaryCost P.R L P.K ≤ 32*(L:ℝ)*κ^2 := by
  rw [boundaryCost,hk.clip,div_le_iff₀ (by positivity)]
  exact le_trans (le_of_eq (by ring :
      32 * (L:ℝ) * (κ^2 * P.R) = 32 * L * κ^2 * P.R))
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (by positivity))

def disparity (P : Plan) (A : Ensemble V) (r : ℕ) (H : Data V) (e f : Rises V) :=
  dbox P A r H e - dbox P A r H f - (centerValue P.R (centerData P A r H) e e -
    centerValue P.R (centerData P A r H) e f)

theorem disparity_le (hk : Tuned P κ) (hc : L ≤ P.R) (hr : (2*L+1)^2 ≤ P.R)
    (hf : FitsPair L e f) (A : Ensemble V) (r : ℕ) (H : Data V) :
    |disparity P A r H e f| ≤ 32*(L:ℝ)*κ^2 := by
  rw [disparity,own_value (hf.1.trans hc),own_value (hf.limit.trans hr),
    sub_sub_sub_cancel_left]
  exact (pair_shift hf hc A r H).trans (boundary_cost hk L)

theorem disparity_row {b : Labels V} (hk : Tuned P κ) (hc : L ≤ P.R) (hr : (2*L+1)^2 ≤ P.R)
    (hb : ∀ e, ∑ f, |finiteLink L h b e f| ≤ C) (A : Ensemble V) (r : ℕ)
    (H : Data V) (e : Rises V) :
    |∑ f, disparity P A r H e f * finiteLink L h b e f| ≤ 32*(L:ℝ)*κ^2*C := by
  apply (abs_sum_le_sum_abs ..).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (hb e) (by positivity : 0 ≤ 32*(L:ℝ)*κ^2))
  rw [mul_sum]
  refine sum_le_sum fun f _ => ?_
  rw [abs_mul]
  by_cases hf : finiteLink L h b e f = 0
  · rw [hf,_root_.abs_zero,mul_zero,mul_zero]
  exact mul_le_mul_of_nonneg_right (disparity_le hk hc hr (pair_of_link hf) A r H)
    (abs_nonneg _)

def fixedCross (L : ℕ) (α : Fin k → Weights) (h : Lattice) (b d : Labels V) :=
  Charges.mean α (fun e => ∑ f, (d e-d f) * finiteLink L h b e f)

theorem fixedCross_eq (L : ℕ) (α : Fin k → Weights) (h : Lattice)
    (b d : Field W) (n : ℕ) :
    crossAt L α h b d n = fixedCross L α h (b n) (d n) := by
  simp only [fixedCross,crossAt,Charges.mean,mul_sum,mul_assoc]

theorem disparity_total (α : Fin k → Weights) {b : Labels V} (hC : 0 ≤ C)
    (hk : Tuned P κ) (hc : L ≤ P.R) (hr : (2*L+1)^2 ≤ P.R)
    (hb : ∀ e, ∑ f, |finiteLink L h b e f| ≤ C)
    (A : Ensemble V) (r : ℕ) (H : Data V) :
    |fixedCross L α h b (dbox P A r H) -
      aligned L P.R α h b (centerData P A r H)| ≤
      roomBound L (32*(L:ℝ)*κ^2*C) * ∑ p ∈ sites n, sigma α n p := by
  let F : Labels V := fun e => ∑ f, disparity P A r H e f * finiteLink L h b e f
  have he : fixedCross L α h b (dbox P A r H) -
      aligned L P.R α h b (centerData P A r H) = Charges.mean α F := by
    simp only [fixedCross,aligned_eq,Charges.mean,F,disparity,sub_mul,sum_sub_distrib,
      mul_sub,sub_div]
  rw [he,Charges.mean,abs_div,Nat.abs_cast]
  have hlong (e : Rises V) (he : L < #e.support) : |F e| = 0 := by
    simp only [F,vanishes_long he,mul_zero,sum_const_zero,_root_.abs_zero]
  refine le_trans ?_ (total (F:=fun e => |F e|) (sigma α n) (sigma_nn α n)
    (by positivity) hlong (disparity_row hk hc hr hb A r H))
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  simpa only [abs_mul,abs_of_nonneg (sigma_nn ..)] using
    abs_sum_le_sum_abs (fun e => sigma α n (root e) * F e) univ

end Centering
end AlternatingHeight.Point.Cell
