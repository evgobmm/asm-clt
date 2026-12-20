module

public import ASMPoint.SourcePair
public import ASMPoint.Metric

/-! The angular field evaluates a finite-energy function at the observation point on the logarithmic scale. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ASM.Paper.Surface Finset
open scoped Topology Classical BigOperators
namespace AlternatingHeight.Point
open Heat Contour Moves Real

namespace Green
open scoped Real

def box (n : ℕ) (v : Lattice) := Sweep.square v (2 * outer n)

def band (n : ℕ) (v p : Lattice) := disc v (outer n) p - disc v (width n) p

theorem band_small (n : ℕ) (v p : Lattice) : |band n v p| ≤ 1 := by
  apply abs_sub_le_iff.mpr
  unfold disc
  exact ⟨(sub_le_self _ (cone_nonneg ..)).trans (cone_le ..),
    (sub_le_self _ (cone_nonneg ..)).trans (cone_le ..)⟩

theorem band_active {n : ℕ} {v p : Lattice} (h : band n v p ≠ 0) :
    width n < rad (p-v) ∧ rad (p-v) < 2*outer n := by
  constructor
  · by_contra! he
    exact h (sub_eq_zero.mpr ((cone_one (outer_pos n) (he.trans (width_outer _))).trans
      (cone_one (width_pos n) he).symm))
  by_contra! he
  exact h (sub_eq_zero.mpr ((cone_zero he).trans
    (cone_zero ((Nat.mul_le_mul_left 2 (width_outer n)).trans he)).symm))

def turn (w : ℂ) (n : ℕ) (v : Lattice) (f : Lattice → ℝ) :=
  ∑ p ∈ box n v, band n v p * field w v f p

theorem disc_total (w : ℂ) (n : ℕ) (v : Lattice) (f : Lattice → ℝ)
    {r : ℕ} (hr : 0 < r) (ho : r ≤ outer n) :
    (∑ p ∈ box n v, disc v r p * field w v f p) =
    shellValue w v r f - 2*π*f v := by
  have hh : CompactAt (fun p => disc v r p * field w v f p) v (2*r) :=
    fun p hp => by simp only [disc_compact v r p hp,zero_mul]
  rw [box,sum_inside hh (square_sub v (Nat.mul_le_mul_left 2 ho)),
    ← sum_inside hh (square_sub v (Nat.le_succ _)),disc_identity w v hr le_rfl,
    source_sum w v hr (Nat.le_succ _)]
  rfl

theorem turn_eq (w : ℂ) (n : ℕ) (v : Lattice) (f : Lattice → ℝ) :
    turn w n v f + 2*π*f v = shellValue w v (outer n) f -
      (shellValue w v (width n) f - 2*π*f v) := by
  simp only [turn,band,sub_mul,sum_sub_distrib,disc_total w n v f (outer_pos n) le_rfl,
    disc_total w n v f (width_pos n) (width_outer n)]
  ring

theorem large_width (a : ℝ) : ∀ᶠ n in atTop, a ≤ (width n:ℝ) :=
  ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp width_top).eventually (eventually_ge_atTop a)

theorem angular {w : ℂ} (hw : 0 < w.im)
    {v : Centers} {f : ℕ → Lattice → ℝ} {X : ℝ}
    (h : ∀ᶠ n in atTop, LocalEnergy n (v n) (f n) X) :
    Tendsto (fun n => scale n * (turn w n (v n) (f n) + 2*π * f n (v n)))
      atTop (𝓝 0) := by
  obtain ⟨L,hL⟩ := geometry hw
  have he := (outer_scaled.mul_const (20*L^2*X)).add (sqrtwidth_zero.mul_const (800*L^2*X))
  simp only [zero_mul,zero_add] at he
  apply AlternatingHeight.Point.abs_zero he
  filter_upwards [h,large_width (2*L^2),scale_positive] with n hn hw hs
  have hr : 2*L^2 ≤ outer n := hw.trans (by exact_mod_cast width_outer n)
  rw [turn_eq,abs_mul,abs_of_pos hs]
  exact (mul_le_mul_of_nonneg_left ((abs_sub ..).trans (add_le_add
    (hL.boundary hr hn) (hL.central hw hn))) hs.le).trans_eq (by ring)

end Green
end AlternatingHeight.Point
