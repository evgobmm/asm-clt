module

public import ASMPoint.FarRemainder

/-! The total contact cost at each scale has bounded mean because the reciprocal area offsets the expected number of rises in the square. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ASM.Paper.Surface Finset
open scoped Topology Classical BigOperators
namespace AlternatingHeight.Point.Cell.Far
open Heat Contour Moves Green

variable {n k : ℕ} {W : ASM n} {B : Background} {z : Plane} {α : Fin k → Weights}

open Charges

variable {e f : Rises W} {R j r : ℕ}

def contact (R j : ℕ) (e f : Rises W) :=
  bond e f * (#(carrier e f).support:ℝ)^2 * (hit R e f j)^2

def cutCost (R j : ℕ) (e : Rises W) :=
  ∑ f ∈ successors e, contact R j e f

theorem cutCost_bound (R j : ℕ) (e : Rises W) :
    cutCost R j e ≤ 4 * (frequency R j)^2 * charge (3*shellScale R j) 2 e := by
  refine successor_weight e 2 (by positivity) (fun f hf hd => ?_)
  have hc : carries (carrier e f) e f := Or.inl (transported hf)
  have ht : touches (root e) (3*shellScale R j) (carrier e f) := by
    by_contra h
    exact hd (by simp only [contact,hit,ite_eq_right h,zero_pow (by decide : 2 ≠ 0),mul_zero])
  refine ⟨ht,?_⟩
  rw [contact,hit,ite_eq_left ht]
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hc.bound (sq_nonneg _)) (sq_nonneg _)).trans_eq ?_
  ring

theorem area_bound (R j : ℕ) :
    4 * (frequency R j)^2 * area (3 * shellScale R j) ≤ 196 := by
  have hL : (1:ℝ) ≤ shellScale R j := by
    exact_mod_cast (show 1 ≤ shellScale R j from shellScale_pos R j)
  have hu : area (3 * shellScale R j) ≤ (7 * (shellScale R j:ℝ))^2 := by
    rw [area,Nat.cast_mul,Nat.cast_ofNat]
    exact pow_le_pow_left₀ (by positivity) (by linarith only [hL]) 2
  refine (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 4 * (frequency R j)^2)).trans_eq ?_
  unfold frequency
  have h : (0:ℝ) < shellScale R j := zero_lt_one.trans_le hL
  field_simp
  norm_num

theorem cutCost_limit (T : Control B α) (R j : ℕ) :
    ∀ᶠ n in atTop, mean α (cutCost (W:=B n) R j) ≤ 196 * T.chargeCost 2 := by
  filter_upwards [T.charges (3*shellScale R j) 2] with n hn
  apply (mean_mono (α:=α) (F:=cutCost (W:=B n) R j) (fun e _ => cutCost_bound R j e)).trans
  rw [mean_scale]
  refine (mul_le_mul_of_nonneg_left hn (by positivity :
    0 ≤ 4 * (frequency R j)^2)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (area_bound ..) (T.charge_nn 2)

def inset (P : Plan) (A : Ensemble W) (L : ℕ) (H : Data W) (e f : Rises W) :=
  𝔼 r ∈ spanRadii L, 𝔼 t ∈ Sweep.square 0 P.R, (piece P A r H t e f)^2

def coreCost (P : Plan) (A : Ensemble W) (L : ℕ) (H : Data W) (e : Rises W) :=
  𝔼 r ∈ spanRadii L, 𝔼 t ∈ Sweep.square 0 P.R, fixedCost P A r H t e

theorem shellPiece_sq {L : ℕ} (hL : 0 < L)
    (P : Plan) (A : Ensemble W) (H : Data W) (e f : Rises W) :
    (shellPiece P A L H e f)^2 ≤ inset P A L H e f := by
  unfold shellPiece inset
  refine (square_expect (spanRadii_ne hL) _).trans (expect_le_expect fun r _ => ?_)
  exact square_expect (square_ne ..) _

theorem coreCost_eq (P : Plan) (A : Ensemble W) (L : ℕ) (H : Data W)
    (e : Rises W) :
    ∑ f ∈ successors e, bond e f * inset P A L H e f = coreCost P A L H e := by
  simp only [inset,coreCost,fixedCost_eq,mul_expect,expect_sum_comm]

end AlternatingHeight.Point.Cell.Far
