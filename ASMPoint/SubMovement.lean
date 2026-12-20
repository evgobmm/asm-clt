module

public import ASMPoint.SubDebris

/-! The energy spent moving the average of anchors stays bounded after division by the area, uniformly in the clipping parameter. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ASM.Paper.Surface Finset
open scoped Topology Classical BigOperators
namespace AlternatingHeight.Point.Cell
open Heat Contour Moves Embed SmoothGrid Green

variable {n k R D r : ℕ} {V : ASM n} {W : Background} {ω : Ultrafilter ℕ}
  {z : Plane} {α : Fin k → Weights} {Q : Fin k → Field W} {P : Plan} {κ : ℝ}

theorem Tuned.height (h : Tuned P κ) : 8 * P.K ^ 2 / P.m ≤ 8 := by
  rw [div_le_iff₀ P.pos,h.clip,h.floor,mul_pow,← pow_mul]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply mul_le_mul (pow_le_of_le_one h.pos.le h.small (by decide : 2*2 ≠ 0)) _
    (sq_nonneg _) h.pos.le
  unfold area
  exact pow_le_pow_left₀ (Nat.cast_nonneg _)
    (by linarith only [Nat.cast_nonneg (α:=ℝ) P.R]) 2

theorem law_projectedMovement (hω : (ω : Filter ℕ) ≤ atTop) (hp : Cluster ω z α Q) :
    ∃ C > (0:ℝ), ∀ (P : Plan) (κ : ℝ) (D r : ℕ), Tuned P κ → 2*P.R ≤ r → r ≤ D →
    ∀ᶠ n in (ω : Filter ℕ),
      let A := mixture W α D n
      A.law (fun X => movement P X r (A.project r (joint α Q n) X)) ≤ area P.R * C := by
  obtain ⟨B,hB,hb⟩ := law_projectedCost hω hp
  obtain ⟨M,hM,hm⟩ := law_debris hp
  refine ⟨2*B + 8*M,by positivity,fun P κ D r h hR hr => ?_⟩
  filter_upwards [hb _ _ _ hR hr,(hm P.R).filter_mono hω] with n hn hu
  let A := mixture W α D n
  let H := A.project r (joint α Q n)
  apply (Ensemble.law_le (A:=A) fun X _ => movement_bound hR X (H X)).trans
  rw [Ensemble.law_add,Ensemble.law_mul,Ensemble.law_mul]
  have ht := mul_le_mul h.height (hu D r)
    (show 0 ≤ A.law (fun X => debris X P.R r) from sum_nonneg fun X hx =>
      mul_nonneg (Ensemble.weight_pos hx).le (sum_nonneg fun _ _ => sq_nonneg _))
    (by norm_num)
  exact (add_le_add (mul_le_mul_of_nonneg_left hn (by norm_num : (0:ℝ) ≤ 2)) ht).trans_eq
    (by ring)

end AlternatingHeight.Point.Cell
