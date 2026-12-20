module

public import ASMPoint.Primitive
public import ASMPoint.Mixture
public import ASMPoint.SiteLoad

/-! A bounded local primitive averaged over centers and then over dyadic intervals of conditioning radii. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ASM.Paper.Surface Finset
open scoped Topology Classical BigOperators
namespace AlternatingHeight.Point.Cell
open Heat Contour Moves Embed SmoothGrid Green

variable {n k R r D J L : ℕ} {V : ASM n} {W : Background}
  {P : Plan} {κ : ℝ} {α : Fin k → Weights} {Q : Fin k → Field W}

def Tuned (P : Plan) (κ : ℝ) :=
  0 < κ ∧ κ ≤ 1 ∧ P.m = κ * area P.R ∧ P.K = κ^2 * P.R

theorem Tuned.pos (h : Tuned P κ) : 0 < κ := h.1
theorem Tuned.small (h : Tuned P κ) : κ ≤ 1 := h.2.1
theorem Tuned.floor (h : Tuned P κ) : P.m = κ * area P.R := h.2.2.1
theorem Tuned.clip (h : Tuned P κ) : P.K = κ^2 * P.R := h.2.2.2

theorem exists_tuned (hκ : 0 < κ) (hk : κ ≤ 1) (R : ℕ) :
    ∃ P : Plan, P.R = R ∧ Tuned P κ :=
  ⟨⟨R,κ^2*R,κ*area R,by positivity,mul_pos hκ (area_pos R)⟩,rfl,hκ,hk,rfl,rfl⟩

def shellScale (R j : ℕ) := (4*R+1)*2^j

def spanRadii (L : ℕ) := Ico L (2*L)

theorem shellScale_ge (R j : ℕ) : 4*R+1 ≤ shellScale R j :=
  Nat.le_mul_of_pos_right _ (by positivity)

theorem shellScale_pos (R j : ℕ) : 0 < shellScale R j := by unfold shellScale; positivity

@[simp] theorem spanRadii_card (L : ℕ) : #(spanRadii L) = L := by
  rw [spanRadii,Nat.card_Ico]; omega

theorem spanRadii_ne (hL : 0 < L) : (spanRadii L).Nonempty := card_pos.mp (by simpa using hL)

def dterm (P : Plan) (A : Ensemble V) (r : ℕ) (H : Data V) (e : Rises V)
    (t : Lattice) :=
  if #e.support ≤ P.R then primitive P A r H (root e+t,e.lo) e else 0

def dbox (P : Plan) (A : Ensemble V) (r : ℕ) (H : Data V) (e : Rises V) :=
  𝔼 t ∈ Sweep.square 0 P.R, dterm P A r H e t

def dshell (P : Plan) (A : Ensemble V) (L : ℕ) (H : Data V) (e : Rises V) :=
  𝔼 r ∈ spanRadii L, dbox P A r H e

def dtest (α : Fin k → Weights) (Q : Fin k → Field W) (P : Plan) (J : ℕ) : Field W :=
  fun n e => 𝔼 j ∈ range J, dshell P (mixture W α (2*shellScale P.R j) n)
    (shellScale P.R j) (joint α Q n) e

theorem dterm_bound (P : Plan) (A : Ensemble V) (r : ℕ) (H : Data V) (e : Rises V)
    (t : Lattice) : |dterm P A r H e t| ≤ P.K := by
  unfold dterm
  split
  · exact label_le ..
  · rw [_root_.abs_zero]
    exact P.nonneg

theorem dbox_bound (P : Plan) (A : Ensemble V) (r : ℕ) (H : Data V) (e : Rises V) :
    |dbox P A r H e| ≤ P.K :=
  (abs_expect_le ..).trans (expect_le (square_ne ..) fun _ _ => dterm_bound ..)

theorem dshell_bound (P : Plan) (A : Ensemble V) (L : ℕ) (H : Data V) (e : Rises V) :
    |dshell P A L H e| ≤ P.K := by
  rcases eq_or_ne L 0 with rfl|hL
  · simpa [dshell,spanRadii] using P.nonneg
  exact (abs_expect_le ..).trans (expect_le (spanRadii_ne (Nat.pos_of_ne_zero hL))
    fun _ _ => dbox_bound ..)

theorem dtest_bound (α : Fin k → Weights) (Q : Fin k → Field W) (P : Plan)
    (J n : ℕ) (e : Rises (W n)) : |dtest α Q P J n e| ≤ P.K := by
  rcases eq_or_ne J 0 with rfl|hJ
  · simpa [dtest] using P.nonneg
  exact (abs_expect_le ..).trans (expect_le (show (range J).Nonempty from
    ⟨0,mem_range.mpr (Nat.pos_of_ne_zero hJ)⟩)
    fun _ _ => dshell_bound ..)

end AlternatingHeight.Point.Cell
