module

public import ASMPoint.NearSquare
public import ASMPoint.FarCenter
public import ASMPoint.FluxTotals

/-! Changing the root in the sum of the short-range costs. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ASM.Paper.Surface Finset
open scoped Topology Classical BigOperators
namespace AlternatingHeight.Point
open Heat Contour Moves Embed SmoothGrid

namespace Cell

variable {n m l r k : ℕ} {W : ASM n} {V : ASM m} {U : ASM l}
  {X : Frame W} {Y : Frame V} {Z : Frame U}
  {a b c d : States W} {a' b' c' d' : States V} {p q : Lattice}
variable {e f : Rises W} {e' f' : Rises V}
variable {R : ℕ} {u : Rises W} {P : Plan} {A : Ensemble W} {H : Data W}
variable {ω : Ultrafilter ℕ} {B : Background} {z : Plane} {D : ℕ}
  {α : Fin k → Green.Weights} {Q : Fin k → Field B}
variable {L j : ℕ} {κ Λ : ℝ}
open Green
namespace Near
open Charges Sublinear
variable {d₀ a₀ : ℕ}

def localRow (a₀ d₀ : ℕ) (P : Plan) (A : Ensemble W) (r : ℕ) (H : Data W)
    (t : Lattice) (e : Rises W) :=
  if #e.support ≤ P.R then row a₀ d₀ P A r H (root e+t) e else 0

theorem local_shift (ha : 0 < a₀) (hω : (ω : Filter ℕ) ≤ atTop) (hp : Cluster ω z α Q)
    (d₀ : ℕ) (P : Plan) (D r : ℕ) :
    ∀ᶠ n in (ω : Filter ℕ),
      let A := mixture B α D n
      let H := joint α Q n
      (𝔼 t ∈ Sweep.square 0 P.R, mean α (localRow a₀ d₀ P A r H t)) ≤
        1 + A.law (fun X => ∑ e ∈ active X P.R, row a₀ d₀ P A r H X.1 e) / area P.R := by
  let F (t : Lattice) : Field B := fun n =>
    localRow a₀ d₀ P (mixture B α D n) r (joint α Q n) t
  have hc := mul_nonneg (ceiling_nn d₀) (sq_nonneg (2*P.K))
  have ht (t : Lattice) :
      Tendsto (fun n => mean α (F t n) - shiftedMean α t (F t n)) atTop (𝓝 0) := by
    apply shift_limit (fun i => (hp i).weight) t (F t) (Centering.roomBound_nn P.R hc)
    refine Eventually.of_forall fun n p _ _ => Centering.mean_at hc ?_ ?_ p
    · intro e he
      exact ite_eq_right (not_le.mpr he)
    intro e
    unfold F localRow
    split
    · exact row_bound ha ..
    simpa only [_root_.abs_zero] using hc
  have hh := (Sweep.square 0 P.R).eventually_all.mpr fun t _ =>
    (ht t).eventually_le_const (show (0:ℝ) < 1 by norm_num)
  filter_upwards [hh.filter_mono hω,
    (mixture_full (fun i => (hp i).weight) B D).filter_mono hω] with n hn hm
  have h := shiftedMean_law hm P.R (row a₀ d₀ P (mixture B α D n) r (joint α Q n))
  change (𝔼 t ∈ Sweep.square 0 P.R, mean α (F t n)) ≤ 1 + _
  rw [← h,← sub_le_iff_le_add]
  exact (show (𝔼 t ∈ Sweep.square 0 P.R, mean α (F t n)) -
    (𝔼 t ∈ Sweep.square 0 P.R, shiftedMean α t (F t n)) ≤ 1 by
    rw [← expect_sub_distrib]
    exact expect_le (square_ne ..) hn)

end Near

end Cell
end AlternatingHeight.Point
