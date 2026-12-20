module

public import ASMPoint.FarPrice

/-! Split the square of the test difference into the interior average and the summed cost of cut moves. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ASM.Paper.Surface Finset
open scoped Topology Classical BigOperators
namespace AlternatingHeight.Point.Cell.Far
open Heat Contour Moves Green

variable {n k : ℕ} {W : ASM n} {B : Background} {z : Plane} {α : Fin k → Weights}

variable {J : ℕ} {P : Plan} {e f : Rises W}

def blend (P : Plan) (J : ℕ) (A : ℕ → Ensemble W) (H : Data W) (e : Rises W) :=
  𝔼 j ∈ range J, dshell P (A j) (shellScale P.R j) H e

def safe (P : Plan) (J : ℕ) (e : Rises W) :=
  ∀ j ∈ range J, Sweep.square (root e) (3*shellScale P.R j+1) ⊆ Moves.box n

theorem price_of_link (hJ : 0 < J) (hK : P.K^2 ≤ (J:ℝ))
    (A : ℕ → Ensemble W) (H : Data W) (hw : safe P J e) (hf : f ∈ successors e) :
    bond e f * (blend P J A H e - blend P J A H f)^2 ≤
      2 * (𝔼 j ∈ range J, bond e f * inset P (A j) (shellScale P.R j) H e f) +
      288 * (𝔼 j ∈ range J, contact P.R j e f) := by
  let m := 𝔼 j ∈ range J, shellPiece P (A j) (shellScale P.R j) H e f
  let d := blend P J A H e - blend P J A H f
  have hi : m^2 ≤ 𝔼 j ∈ range J, inset P (A j) (shellScale P.R j) H e f := by
    have hn : (range J).Nonempty := ⟨0,mem_range.mpr hJ⟩
    exact (square_expect hn _).trans (expect_le_expect fun j _ =>
      shellPiece_sq (shellScale_pos ..) P (A j) H e f)
  have he : (d - m)^2 ≤ 144 * (#(carrier e f).support:ℝ)^2 *
      (𝔼 j ∈ range J, (hit P.R e f j)^2) := by
    unfold d blend m
    rw [← expect_sub_distrib,← expect_sub_distrib]
    exact error_average hJ hK (hit_value P.R e f) (fun j hj =>
      shell_error hf j (hw j hj) (A j) H)

  have hd : d^2 ≤ 2 * (𝔼 j ∈ range J, inset P (A j) (shellScale P.R j) H e f) +
      288 * ((#(carrier e f).support:ℝ)^2 * 𝔼 j ∈ range J, (hit P.R e f j)^2) := by
    linarith only [hi,he,sq_nonneg (d-2*m)]
  refine (mul_le_mul_of_nonneg_left hd (bond_nn e f)).trans_eq ?_
  simp only [contact,← mul_expect]
  ring

theorem price_of_row (hJ : 0 < J) (hK : P.K^2 ≤ (J:ℝ))
    (A : ℕ → Ensemble W) (H : Data W) (hw : safe P J e) :
    ∑ f ∈ successors e, bond e f * (blend P J A H e - blend P J A H f)^2 ≤
      2 * (𝔼 j ∈ range J, coreCost P (A j) (shellScale P.R j) H e) +
      288 * (𝔼 j ∈ range J, cutCost P.R j e) := by
  refine (sum_le_sum (fun _ hf => price_of_link hJ hK A H hw hf)).trans_eq ?_
  simp only [sum_add_distrib,← mul_sum,← expect_sum_comm,coreCost_eq,cutCost]

end AlternatingHeight.Point.Cell.Far
