module

public import ASMPoint.NearLaw

/-! On a fixed finite window the cost of transporting the conditional mean tends to zero. -/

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

open Green Near

theorem near_vertical (hω : (ω : Filter ℕ) ≤ atTop) (hp : Cluster ω z α Q)
    (L : ℕ) {ε : ℝ} (he : 0<ε) {κ : ℝ} (hκ : 0<κ) :
    ∀ᶠ R : ℕ in atTop, ∀ P : Plan, Tuned P κ → P.R=R → ∀ D r, 4*R+1 ≤ r → r ≤ D →
    ∀ᶠ n in (ω : Filter ℕ),
      let A := mixture B α D n
      A.law (fun X => ∑ e ∈ active X R, ∑ f, Sublinear.capacity L e f *
        (centerData P A r (joint α Q n) X f - primitive P A r (joint α Q n) X f)^2) ≤
      area R * ε := by
  obtain ⟨C,hC,hc⟩ := law_projectedMovement hω hp
  let c := fee L (Sublinear.rowSize L)
  have hn : 0 ≤ c := fee_nn _ (Sublinear.rowSize_pos _).le
  filter_upwards [eventually_ge_atTop L,tuned_fee (C:=c*C) hκ he]
    with R hR h P ht hP D r hr hD
  subst R
  have ha : 2*P.R ≤ r := by omega
  have hb : P.R+L ≤ r := by omega
  filter_upwards [hc P κ D r ht ha hD] with n hh
  exact (mismatch_law (A:=mixture B α D n) ha hb hD (joint_by_site α Q n)
    (capacity_bounded L) (Sublinear.rowSize_pos L).le).trans
    ((mul_le_mul_of_nonneg_left hh (div_nonneg hn P.pos.le)).trans
      ((show c / P.m * (area P.R * C) = area P.R * (c*C / P.m) by ring).trans_le
        (mul_le_mul_of_nonneg_left (h P ht rfl) (area_pos _).le)))

end Cell
end AlternatingHeight.Point
