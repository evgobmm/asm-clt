module

public import ASMPoint.Constitutive
public import ASMPoint.ProjectedEnergy

/-! Sampling density and signed data for a finite sum of marked responses. -/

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
variable {ω : Ultrafilter ℕ} {B : Background} {z : Plane} {D : ℕ}
  {α : Fin k → Green.Weights} {Q : Fin k → Field B}

def sigma (α : Fin k → Green.Weights) (n : ℕ) (p : Lattice) : ℝ := ∑ i, (α i n p)^2

def mixture (B : Background) (α : Fin k → Green.Weights) (D n : ℕ) : Ensemble (B n) where
  sites := (sites n).filter fun p => 0 < sigma α n p ∧ Sweep.square p (D+1) ⊆ Moves.box n
  w p := sigma α n p / Fintype.card (States (B n))
  pos _ hp := div_pos (mem_filter.mp hp).2.1 (by positivity)
  D := D
  wide _ hp := (mem_filter.mp hp).2.2

def joint (α : Fin k → Green.Weights) (Q : Fin k → Field B) (n : ℕ) :
    Data (B n) := fun X e => (∑ i, α i n X.1 * Q i n e) / sigma α n X.1

def datum (α : Fin k → Green.Weights) (Q : Fin k → Field B) (n : ℕ)
    (X : Frame (B n)) :=
  (∑ i, α i n X.1 * Descend.label (Q i n) X.2 X.1) / sigma α n X.1

theorem joint_by_site (α : Fin k → Green.Weights) (Q : Fin k → Field B) (n) :
    Ensemble.BySite (joint α Q n) := fun _ _ => rfl

theorem sigma_nn (α : Fin k → Green.Weights) (n : ℕ) (p : Lattice) :
    0 ≤ sigma α n p := sum_nonneg fun _ _ => sq_nonneg _

theorem sigma_zero : sigma α n p = 0 ↔ ∀ i, α i n p = 0 := by
  rw [sigma,sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)]
  simp

theorem mem_mixture : p ∈ (mixture B α D n).sites ↔
    p ∈ sites n ∧ 0 < sigma α n p ∧ Sweep.square p (D+1) ⊆ Moves.box n := mem_filter

theorem mixture_full (h : ∀ i, Medium.Weight z (α i)) (B : Background) (D : ℕ) :
    ∀ᶠ n in atTop, ∀ p, 0 < sigma α n p → p ∈ (mixture B α D n).sites := by
  filter_upwards [eventually_all.mpr fun i => (h i).neighborhood (D+1)] with n hn p hp
  have hh := mt sigma_zero.mpr hp.ne'
  push Not at hh
  obtain ⟨i,hi⟩ := hh
  have ht := hn i p hi
  exact mem_mixture.mpr ⟨ht (square_center ..),hp,fun _ hy => Moves.subset (ht hy)⟩

abbrev Cluster (ω : Ultrafilter ℕ) (z : Plane) (α : Fin k → Green.Weights)
    (Q : Fin k → Field B) := ∀ i, Probe ω z (α i) (Q i)

def Balanced (ω : Ultrafilter ℕ) (α : Fin k → Green.Weights) (Q : Fin k → Field B) :=
  ∀ t, t = ex ∨ t = ey → Tendsto (fun n => ∑ i, slope (α i) (Q i) t n)
    (ω : Filter ℕ) (𝓝 0)

end Cell
end AlternatingHeight.Point
