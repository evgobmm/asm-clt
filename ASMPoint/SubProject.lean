module

public import ASMPoint.SubTax

/-! Conditional averaging contracts the sum of mass-weighted absolute errors. Matching carries both the anchor and its displacement from the root. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ASM.Paper.Surface Finset
open scoped Topology Classical BigOperators
namespace AlternatingHeight.Point.Cell.Sublinear
open Heat Contour Moves Embed SmoothGrid Green

open Ensemble

variable {n R r : ℕ} {V : ASM n} {X : Frame V} {A : Ensemble V}

theorem law_exchange {ι : Type} (A : Ensemble V) (I : Finset ι) (f : ι → Frame V → ℝ) :
    A.law (fun X => ∑ i ∈ I, f i X) = ∑ i ∈ I, A.law (f i) := by
  simp only [Ensemble.law,mul_sum]
  rw [sum_comm]

theorem conditional_abs (hx : X ∈ A.space) (r) (F : Frame V → ℝ) :
    |A.conditional r X F| ≤ A.conditional r X (fun Y => |F Y|) := by
  rw [conditional,conditional,abs_div,abs_of_pos (total_pos hx r)]
  apply div_le_div_of_nonneg_right _ (total_pos hx r).le
  refine (abs_sum_le_sum_abs ..).trans_eq ?_
  exact sum_congr rfl fun _ hy => by rw [abs_mul,abs_of_pos (weight_pos (mem.mp hy).1)]

def mismatch (R : ℕ) (G : Lattice → ℝ) (H : Labels V) (X : Frame V) :=
  ∑ e ∈ active X R, (net V).mass e * |H e - G (root e - X.1)|

theorem mismatch_project (hx : X ∈ A.space) (hr : r ≤ A.D) (hR : 2*R ≤ r)
    (H : Data V) (G : Lattice → Frame V → ℝ) :
    mismatch R (fun t => A.conditional r X (G t)) (A.project r H X) X ≤
      A.conditional r X (fun Y => mismatch R (fun t => G t Y) (H Y) Y) := by
  let J (Y : Frame V) := fun e => seen X e H Y
  have he (Y : Frame V) (hy : Y ∈ A.group r X) :
      mismatch R (fun t => G t Y) (J Y) X =
      mismatch R (fun t => G t Y) (H Y) Y := by
    apply (matching hr hx hy).active_sum hR
    intro e _ g hg
    unfold J
    rw [hg.mass,hg.offset,seen_eq hg]
  refine le_trans (b:=A.conditional r X (fun Y =>
    mismatch R (fun t => G t Y) (J Y) X)) ?_ (conditional_congr he).le
  simp only [mismatch,conditional_sum,conditional_mul]
  apply sum_le_sum
  intro e _
  apply mul_le_mul_of_nonneg_left _ (mass_nn _)
  have h := conditional_abs hx r (fun Y => J Y e - G (root e - X.1) Y)
  rw [conditional_sub] at h
  exact h

variable {W : Background} {k D : ℕ} {α : Fin k → Weights} {Q : Fin k → Field W}

def projectedError (α : Fin k → Weights) (Q : Fin k → Field W) (D r R : ℕ) : Obs W :=
  fun n X => mismatch R
    (fun t => (mixture W α D n).conditional r X (moved α Q t n))
    ((mixture W α D n).project r (joint α Q n) X) X

theorem projected_law (hr : r ≤ D) (hR : 2*R ≤ r) (n : ℕ) :
    (mixture W α D n).law (projectedError α Q D r R n) ≤
      ∑ t ∈ Sweep.square 0 R, (mixture W α D n).law (rawMismatch α Q t n) := by
  let A := mixture W α D n
  let H := joint α Q n
  let G := fun t => moved α Q t n
  have h₁ : A.law (projectedError α Q D r R n) ≤
      A.law (fun X => mismatch R (fun t => G t X) (H X) X) :=
    (law_le fun _ hx => mismatch_project hx (r:=r) hr hR H G).trans_eq (A.fold r _)
  apply h₁.trans
  rw [← law_exchange _ _ (fun t => rawMismatch α Q t n)]
  apply law_le
  intro X _
  exact cover_active X R (fun t e => (net (W n)).mass e * |H X e - G t X|)
    (fun _ e => mul_nonneg (mass_nn e) (abs_nonneg _))

end AlternatingHeight.Point.Cell.Sublinear
