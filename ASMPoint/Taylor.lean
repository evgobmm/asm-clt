module

public import ASMPoint.Incidence

/-! Testing the equation on rises with a scalar field. The same estimate gives
both identities in (13.12), by taking the constant to be zero in the second test. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ASM.Paper.Surface Finset
open scoped Topology Classical BigOperators
namespace AlternatingHeight.Point
open Heat Contour Moves

variable {n r : ℕ} {W : ASM n} {p : Lattice} {t : ℝ}

def defect (p : Lattice) (r : ℕ) (t κ : ℝ) (b : Rises W → ℝ) :=
  rising (fun e => |t * b e - κ| * crop p r e)

def meanError (W : ASM n) (p : Lattice) (r : ℕ) (m : ℝ) :=
  𝔼 s : States W, |intensity p r s - m|

theorem rising_add (X Y : Rises W → ℝ) :
    rising (fun e => X e + Y e) = rising X + rising Y := by
  simp only [rising,mul_add,sum_add_distrib,add_div]

theorem intensity_expect (p : Lattice) (r : ℕ) (W : ASM n) :
    (𝔼 s : States W, intensity p r s) = rising (W := W) (crop p r) :=
  (rising_expect _).symm

theorem intensity_test {K : ℝ} {f : States W → ℝ} (hf : ∀ s, |f s| ≤ K)
    (p : Lattice) (r : ℕ) (m : ℝ) :
    |rising (fun e : Rises W => crop p r e * f e.lo) - m * 𝔼 s, f s| ≤
      K * meanError W p r m := by
  rw [rising_mul (crop p r) f,mul_expect,← expect_sub_distrib,meanError,mul_expect]
  refine (abs_expect_le ..).trans (expect_le_expect fun s _ => ?_)
  rw [← sub_mul,abs_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right (hf s) (abs_nonneg _)

variable {P D : ℝ → ℝ} {K : ℝ}

theorem scaled_taylor (hP : SmoothProbe P D K) {x y w : ℝ} (hw : w ∈ Set.Icc (0:ℝ) 1)
    (ht : 0 < t) (he : y - x = t * w) (b κ : ℝ) :
    |b * (P y - P x) - κ * (w * D x)| ≤
      K * (|t * b - κ| * w) + (K * |κ| * t) * w := by
  have hl : 0 ≤ w := hw.1
  have hk := hP.nonneg
  have h₁ : |P y - P x| ≤ K * (t * w) :=
    (hP.lip x y).trans_eq (by rw [he,abs_of_nonneg (by positivity : 0 ≤ t * w)])
  have h₂ : |P y - P x - t * w * D x| ≤ K * (t * w) ^ 2 := by
    simpa only [he] using hP.taylor x y
  apply le_of_mul_le_mul_left _ ht
  rw [← abs_of_pos ht, ← abs_mul, abs_of_pos ht]
  rw [show t * (b * (P y - P x) - κ * (w * D x)) =
    (t*b-κ) * (P y - P x) + κ * (P y - P x - t * w * D x) by ring,
    mul_add]
  refine (abs_add_le ..).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left h₁ (abs_nonneg _)).trans_eq (by ring)
  rw [abs_mul]
  have hx := mul_le_of_le_one_right hl hw.2
  have hm := mul_le_mul_of_nonneg_left hx (show 0 ≤ K * |κ| * t^2 by positivity)
  apply (mul_le_mul_of_nonneg_left h₂ (abs_nonneg _)).trans
  linarith only [hm]

theorem Response.increments
    (hP : SmoothProbe P D K) (hs : Sweep.square p r ⊆ Moves.box n)
    (ht : 0 < t) {q : Rises W → ℝ} (h : Response W (centeredProbe P (sample W p r t)) q)
    (b : Rises W → ℝ) (κ m : ℝ) :
    |interaction q b - κ * m * (𝔼 s, D (sample W p r t s))| ≤
      K * defect p r t κ b +
        (K * |κ| * t) * rising (W := W) (crop p r) + |κ| * (K * meanError W p r m) := by
  let X := sample W p r t
  let g (e : Rises W) := crop p r e * D (X e.lo)
  apply (abs_sub_le _ (κ * rising g) _).trans
  refine add_le_add ?_ ?_
  · rw [h.test,← rising_scale,← rising_sub,defect,← rising_scale,← rising_scale,← rising_add]
    refine (rising_abs _).trans (rising_mono fun e => ?_)
    simp only [centeredProbe,sub_sub_sub_cancel_right]
    exact scaled_taylor hP (crop_mem _ _ e) ht (sample_jump hs t e) (b e) κ
  rw [mul_assoc,← mul_sub,abs_mul]
  exact mul_le_mul_of_nonneg_left (intensity_test (f := fun s => D (X s))
    (fun s => hP.bound _) p r m) (abs_nonneg _)

end AlternatingHeight.Point
