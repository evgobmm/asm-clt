module

public import ASMPoint.FarShell
public import ASMPoint.FarInner
public import ASMPoint.FarDyadic

/-! Only cut moves can contribute to the difference after subtracting internal transports. Averaging gives a reciprocal scale for each contact. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ASM.Paper.Surface Finset
open scoped Topology Classical BigOperators
namespace AlternatingHeight.Point.Cell.Far
open Heat Contour Moves Green

variable {n k : ℕ} {W : ASM n} {B : Background} {z : Plane} {α : Fin k → Weights}

open Charges

variable {L r : ℕ} {P : Plan} {t : Lattice} {e f : Rises W}

def residue (P : Plan) (A : Ensemble W) (r : ℕ) (H : Data W) (t : Lattice)
    (e f : Rises W) :=
  dterm P A r H e t - dterm P A r H f t - piece P A r H t e f

theorem piece_bound (hR : 2*P.R ≤ r) (hf : f ∈ successors e)
    (hw : Wide (root e+t,e.lo) r) (A : Ensemble W) (H : Data W) :
    |residue P A r H t e f| ≤
      if cuts (root e+t) (carrier e f) r then 2*P.K else 0 := by
  have hc : carries (carrier e f) e f := Or.inl (transported hf)
  unfold residue piece
  by_cases hs : withinAt (root e+t) r e f
  · rw [ite_eq_left hs,sub_self,_root_.abs_zero]
    exact ite_nonneg (mul_nonneg (by norm_num) P.nonneg) le_rfl
  rw [ite_eq_right hs,sub_zero]
  by_cases ht : touches (root e+t) (r+1) (carrier e f)
  · rw [ite_eq_left (show cuts (root e+t) (carrier e f) r from ⟨ht,hs⟩),two_mul]
    exact (abs_sub ..).trans (add_le_add (dterm_bound ..) (dterm_bound ..))
  have hm := hc.match_env hw (fun y hy h => ht ⟨y,hy,h⟩)
  have he := primitive_eq hm hR (same_twin hc.remote.support (root e+t)) A H
  simp only [dterm,← hc.remote.root,← hc.remote.support,he,sub_self,_root_.abs_zero]
  exact ite_nonneg (mul_nonneg (by norm_num) P.nonneg) le_rfl

def hit (R : ℕ) (e f : Rises W) (j : ℕ) :=
  if touches (root e) (3*shellScale R j) (carrier e f)
  then frequency R j else 0

theorem hit_value (R : ℕ) (e f : Rises W) (j : ℕ) :
    hit R e f j = 0 ∨ hit R e f j = frequency R j := by
  unfold hit
  split <;> simp

def shellPiece (P : Plan) (A : Ensemble W) (L : ℕ) (H : Data W) (e f : Rises W) :=
  𝔼 r ∈ spanRadii L, 𝔼 t ∈ Sweep.square 0 P.R, piece P A r H t e f

theorem shell_error (hf : f ∈ successors e) (j : ℕ)
    (hw : Sweep.square (root e) (3*shellScale P.R j+1) ⊆ Moves.box n)
    (A : Ensemble W) (H : Data W) :
    let L := shellScale P.R j
    |dshell P A L H e - dshell P A L H f - shellPiece P A L H e f| ≤
      6 * P.K * #(carrier e f).support * hit P.R e f j := by
  let L := shellScale P.R j
  have hL : 4*P.R+1 ≤ L := shellScale_ge P.R j
  have hR : P.R ≤ L := by omega
  have he : dshell P A L H e - dshell P A L H f - shellPiece P A L H e f =
      𝔼 t ∈ Sweep.square 0 P.R, 𝔼 r ∈ spanRadii L, residue P A r H t e f := by
    conv_rhs => rw [expect_comm]
    simp only [dshell,dbox,shellPiece,residue,expect_sub_distrib]
  dsimp only
  rw [he]
  refine (abs_expect_le ..).trans (expect_le (square_ne ..) fun t ht => ?_)
  have hb (r) (hr : r ∈ spanRadii L) : |residue P A r H t e f| ≤
      if cuts (root e+t) (carrier e f) r then 2*P.K else 0 := by
    have hu := (mem_Ico.mp hr).1
    exact piece_bound (by omega) hf (shell_wide ht hR hr e.lo hw) A H
  by_cases hm : touches (root e) (3*L) (carrier e f)
  · rw [hit,ite_eq_left hm,frequency,mul_one_div]
    exact cut_average P.nonneg hb
  rw [hit,ite_eq_right hm,mul_zero]
  refine (abs_expect_le ..).trans (expect_le (spanRadii_ne (shellScale_pos ..)) fun r hr => ?_)
  refine (hb r hr).trans_eq (ite_eq_right ?_)
  exact fun hc => hm (large_touch ht hR hr hc)

end AlternatingHeight.Point.Cell.Far
