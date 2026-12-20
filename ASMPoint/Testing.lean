module

public import ASMPoint.Taylor
public import ASMPoint.Scale

/-! The two increment tests in (13.12). Only the mean absolute deviation of the
local intensity enters on the source side of the equation. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ASM.Paper.Surface Finset
open scoped Topology Classical BigOperators
namespace AlternatingHeight.Point
open Heat Contour Moves

abbrev Background := ∀ n : ℕ, ASM n
abbrev Field (W : Background) := ∀ n, Rises (W n) → ℝ
abbrev Centers := ℕ → Lattice
abbrev Law (W : Background) := ∀ n, States (W n) → ℝ

def averaged (W : Background) (v : Centers) : Law W :=
  fun n => sample (W n) (v n) (width n) (scale n)

def forcing {W : Background} (v : Centers) (P : ℝ → ℝ) : Law W :=
  fun n => centeredProbe P (averaged W v n)

def current (W : Background) (v : Centers) (P : ℝ → ℝ) : Field W := fun n =>
  (respond (probe_zero (averaged W v n) P)).choose

def meanSlope (W : Background) (v : Centers) (D : ℝ → ℝ) (n : ℕ) :=
  𝔼 s, D (averaged W v n s)

def meanForce (W : Background) (v : Centers) (P : ℝ → ℝ) (n : ℕ) :=
  𝔼 s, averaged W v n s * P (averaged W v n s)

def Inside (v : Centers) : Prop :=
  ∀ᶠ n in atTop, Sweep.square (v n) (width n) ⊆ Moves.box n

def LocalMass (W : Background) (v : Centers) (m : ℝ) : Prop :=
  Tendsto (fun n => meanError (W n) (v n) (width n) m) atTop (𝓝 0)

def FlatAt {W : Background} (v : Centers) (κ : ℝ) (b : Field W) : Prop :=
  Tendsto (fun n => defect (v n) (width n) (scale n) κ (b n)) atTop (𝓝 0)

variable {W : Background} {v : Centers} {m κ : ℝ} {b : Field W} {P D : ℝ → ℝ} {K : ℝ}

theorem current_response (W : Background) (v : Centers) (P : ℝ → ℝ) (n : ℕ) :
    Response (W n) (forcing v P n) (current W v P n) :=
  (respond (probe_zero (averaged W v n) P)).choose_spec

theorem abs_zero {u f : ℕ → ℝ} (hf : Tendsto f atTop (𝓝 0))
    (hu : ∀ᶠ n in atTop, |u n| ≤ f n) : Tendsto u atTop (𝓝 0) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall (fun _ => dist_nonneg)) _ hf
  simpa only [Real.dist_eq, sub_zero] using hu

theorem LocalMass.mean (h : LocalMass W v m) :
    Tendsto (fun n => rising (W := W n) (crop (v n) (width n))) atTop (𝓝 m) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero (fun _ => dist_nonneg) _ h
  intro n
  rw [Real.dist_eq,rising_expect]
  have he : (𝔼 s : States (W n), (intensity (v n) (width n) s - m)) =
      (𝔼 s : States (W n), intensity (v n) (width n) s) - m := by
    rw [expect_sub_distrib,Fintype.expect_const]
  change |(𝔼 s : States (W n), intensity (v n) (width n) s) - m| ≤ _
  rw [← he]
  exact abs_expect_le ..

theorem FlatAt.test (hf : FlatAt v κ b) (hi : Inside v) (hm : LocalMass W v m)
    (hp : SmoothProbe P D K) :
    Tendsto (fun n => interaction (current W v P n) (b n) -
      κ * m * meanSlope W v D n) atTop (𝓝 0) := by
  unfold FlatAt at hf
  have h₁ := hf.const_mul K
  have h₂ := ((scale_zero.const_mul (K * |κ|)).mul hm.mean)
  unfold LocalMass at hm
  have h₃ := hm.const_mul K
  have h := (h₁.add h₂).add (h₃.const_mul |κ|)
  simp only [mul_zero,zero_mul,add_zero] at h
  apply abs_zero h
  filter_upwards [hi,scale_positive] with n hn ht
  exact (current_response W v P n).increments hp hn ht (b n) κ m

theorem FlatAt.corrector (hf : FlatAt v 0 b) (hi : Inside v) (hm : LocalMass W v m)
    (hp : SmoothProbe P D K) :
    Tendsto (fun n => interaction (current W v P n) (b n)) atTop (𝓝 0) := by
  simpa only [zero_mul,sub_zero] using hf.test hi hm hp

theorem sample_mean (W : Background) (x : ℕ → Plane) (n : ℕ) (f : ℝ → ℝ) :
    (∫ M, f (average x width n M) ∂uniform n) =
      𝔼 s, f (averaged W (location x) n s) := by
  rw [board_integral (W n)]
  simp only [average,averaged,sample,location,div_eq_inv_mul,scale]

theorem current_covariance (W : Background) (v : Centers) (P : ℝ → ℝ) (hi : Inside v) :
    ∀ᶠ n in atTop, meanForce W v P n =
      scale n * rising (fun e => crop (v n) (width n) e * current W v P n e) := by
  filter_upwards [hi] with n hn
  exact probe_covariance hn _ (current_response W v P n)

end AlternatingHeight.Point
