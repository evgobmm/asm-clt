module

public import ASMPoint.WindowLaw

/-! Diffuse weights supported over a shrinking physical neighborhood. Their signed values are unrestricted. The squares define the positive weights for sampling tiles. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ASM.Paper.Surface Finset
open scoped Topology Classical BigOperators
namespace AlternatingHeight.Point
open Heat Contour Moves SmoothGrid

namespace Medium
open Green

variable {z : Plane} {a : Weights} {t : Lattice} {k : ℕ} {B : ℝ}

def Focus (z : Plane) (a : Weights) :=
  ∀ V ∈ 𝓝 z, ∀ᶠ n : ℕ in atTop, ∀ p, a n p ≠ 0 → meshPoint n p ∈ V

structure Weight (z : Plane) (a : Weights) : Prop where
  wet : z ∈ liquid
  focus : Focus z a
  stable : Green.Stable a
  slow : Slow a

theorem Weight.neighborhood (h : Weight z a) (k : ℕ) :
    ∀ᶠ n in atTop, ∀ p, a n p ≠ 0 → Sweep.square p k ⊆ sites n := by
  obtain ⟨V,hV,ht⟩ := neighborhood_sites h.wet k
  exact ((h.focus V hV).and ht).mono fun _ hn _ hp => hn.2 _ (hn.1 _ hp)

theorem Weight.inside (h : Weight z a) :
    ∀ᶠ n in atTop, ∀ p, a n p ≠ 0 → p ∈ sites n :=
  (h.neighborhood 0).mono fun _ hn p hp => hn p hp (square_center p _)

theorem Weight.plus (h : Weight z a) (s : Lattice) :
    ∀ᶠ n in atTop, ∀ p, a n p ≠ 0 → p+s ∈ sites n :=
  (h.neighborhood (rad s)).mono fun _ hn p hp => hn p hp
    (by rw [radius,add_sub_cancel_left])

theorem log_weight {x : ℕ → Plane} (hz : z ∈ liquid) (hx : Tendsto x atTop (𝓝 z))
    (M : Matrix2) (ht : UnitDir t) :
    Weight z (fun n => M.beta n (location x n) t) := by
  refine ⟨hz,?_,M.beta_stable _ ht,M.slow _ ht⟩
  intro V hV
  have he : Tendsto (fun n => (↑(2*Green.outer n):ℝ)/n) atTop (𝓝 0) := by
    simpa only [Nat.cast_mul,Nat.cast_ofNat,mul_zero,mul_div_assoc] using
      outer_sublinear.const_mul 2
  filter_upwards [block_in hV hx he] with n hn p hp
  exact hn p (radius.mpr (le_of_not_gt fun hh => hp (M.beta_support n (location x n) t p hh)))

theorem reindex {n : ℕ} {f : Lattice → ℝ} (s : Lattice)
    (h₁ : ∀ p, f p ≠ 0 → p ∈ sites n) (h₂ : ∀ p, f p ≠ 0 → p+s ∈ sites n) :
    ∑ p ∈ sites n, f p = ∑ p ∈ sites n, f (p-s) := by
  let S := (sites n).image (· + s)
  have he : ∑ p ∈ S, f (p-s) = ∑ p ∈ sites n, f p := by
    unfold S
    rw [sum_image
      (by exact fun _ _ _ _ h => add_right_cancel h)]
    simp only [add_sub_cancel_right]
  rw [← he]
  apply sum_congr_of_eq_on_inter
  · intro p _ hp; exact not_ne_iff.mp (fun hh => hp (by simpa using h₂ _ hh))
  · intro p _ hp; exact not_ne_iff.mp (fun hh =>
      hp (mem_image.mpr ⟨p-s,h₁ _ hh,sub_add_cancel ..⟩))
  intro p _ _
  rfl

theorem Weight.change (h : Weight z a) (s : Lattice) (g : Weights)
    (hB : 0 < B) (hg : ∀ᶠ n in atTop, ∀ p, |g n p| ≤ B) :
    Tendsto (fun n => (∑ p ∈ sites n, a n p^2 * g n (p+s)) -
      ∑ p ∈ sites n, a n p^2 * g n p) atTop (𝓝 0) := by
  have ha := h.slow (-s)
  obtain ⟨C,hC,hc⟩ := h.stable
  let v := fun n p => (a n (p-s)+a n p)*g n p
  have hv : ∀ᶠ n in atTop, (∑ p ∈ sites n, (v n p)^2) ≤ B^2*(2*(C+C)) := by
    filter_upwards [hg,hc] with n hn hh
    have hk := ((hh.translate (-s)).add hh).scale B
    exact (hk.le (g:=v n) (by
      intro p
      unfold v
      rw [abs_mul,abs_mul,
        abs_of_pos hB,sub_eq_add_neg,mul_comm]
      exact mul_le_mul_of_nonneg_right (hn p) (abs_nonneg _))) _
  apply (ha.vanish (by positivity) hv).congr'
  filter_upwards [h.inside,h.plus s] with n hn hs
  let f := fun p => a n p^2 * g n (p+s)
  have hf (p : Lattice) (hh : f p ≠ 0) : a n p ≠ 0 := fun hu => hh (by simp [f,hu])
  have he := reindex (n:=n) (f:=f) s (fun _ h => hn _ (hf _ h)) (fun _ h => hs _ (hf _ h))
  rw [he,← sum_sub_distrib]
  apply sum_congr rfl
  intro p _
  simp only [f,v,sub_add_cancel]
  simp only [sub_eq_add_neg]
  ring

end Medium
end AlternatingHeight.Point
