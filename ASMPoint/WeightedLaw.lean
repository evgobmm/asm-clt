module

public import ASMPoint.Sampling

/-! The local equilibrium statement (8.17) in the case of a point mass. Neither the observation point nor the tile pattern has to avoid a symmetry axis. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ASM.Paper.Surface Finset
open scoped Topology Classical BigOperators
namespace AlternatingHeight.Point
open Heat Contour Moves Embed SmoothGrid

namespace Medium
open Green

variable {z : Plane} {a : Weights} {k : ℕ} {B m : ℝ}

def tileValue {n : ℕ} (F : Tile (2*k) → ℝ) (p : Lattice) (M : ASM n) :=
  F (Embed.restrict (2*k) (lowerCorner p k) M)

def squareRead (a g : Weights) (n : ℕ) := ∑ p ∈ sites n, a n p ^ 2 * g n p

theorem shifted_window (F : Tile (2*k) → ℝ) {n : ℕ} (p : Lattice) (M : ASM n) (r : ℕ) :
    (𝔼 t ∈ Sweep.square 0 r, tileValue F (p+t) M) = window F p r M := by
  have he : (Sweep.square 0 r).image (fun t => p+t) = Sweep.square p r := by
    ext y
    rw [mem_image,radius]
    constructor
    · rintro ⟨t,ht,rfl⟩
      rw [add_sub_cancel_left]
      simpa only [radius,sub_zero] using ht
    intro hy
    refine ⟨y-p,by simpa only [radius,sub_zero] using hy,by abel⟩
  rw [window,← he,expect_eq_sum_div_card,expect_eq_sum_div_card,
    card_image_of_injective _ (add_right_injective p),
    sum_image (add_right_injective p).injOn]
  rfl

theorem Weight.shift_average (h : Weight z a) (g : Weights)
    (hB : 0 < B) (hg : ∀ n p, |g n p| ≤ B) (r : ℕ) :
    Tendsto (fun n => squareRead a (fun n p => 𝔼 s ∈ Sweep.square 0 r, g n (p+s)) n -
      squareRead a g n) atTop (𝓝 0) := by
  have h₀ := tendsto_finsetSum (Sweep.square 0 r) (fun s _ =>
    h.change s g hB (Eventually.of_forall hg))
  rw [sum_const_zero] at h₀
  have hh := h₀.div_const (#(Sweep.square 0 r):ℝ)
  rw [zero_div] at hh
  refine hh.congr' (Eventually.of_forall fun n => ?_)
  simp only [squareRead,mul_expect,← expect_sum_comm]
  conv_rhs => rw [← expect_const (square_ne 0 r) (∑ p ∈ sites n, a n p^2 * g n p),
    ← expect_sub_distrib,expect_eq_sum_div_card]

theorem Weight.local_bound {g : Weights} {V : Set Plane} {ε : ℝ}
    (h : Weight z a) (ha : ∀ᶠ n in atTop, Cap (a n) B)
    (hV : V ∈ 𝓝 z) (he : 0 ≤ ε)
    (hg : ∀ᶠ n in atTop, ∀ p, meshPoint n p ∈ V → |g n p| ≤ ε) :
    ∀ᶠ n in atTop, |squareRead a g n| ≤ B*ε := by
  filter_upwards [ha,h.focus V hV,hg] with n hn hf hh
  apply (abs_sum_le_sum_abs ..).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (hn (sites n)) he)
  rw [sum_mul]
  apply sum_le_sum
  intro p _
  by_cases hp : a n p = 0
  · simp [hp]
  rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
  exact mul_le_mul_of_nonneg_left (hh _ (hf _ hp)) (sq_nonneg _)

theorem Weight.tile (h : Weight z a) (F : Tile (2*k) → ℝ) :
    Tendsto (fun n => squareRead a (fun n p =>
      (𝔼 M : ASM n, tileValue F p M) - spatialLimit F z) n) atTop (𝓝 0) := by
  let g := fun n p => (𝔼 M : ASM n, tileValue F p M) - spatialLimit F z
  obtain ⟨B,hB,hb⟩ := tile_bounded F
  obtain ⟨C,hC,hc⟩ := h.stable
  have hg (n p) : |g n p| ≤ B + |spatialLimit F z| :=
    (abs_sub ..).trans (add_le_add ((abs_expect_le ..).trans
      (expect_le_expect (fun _ _ => hb _) |>.trans_eq (Fintype.expect_const B))) le_rfl)
  apply Metric.tendsto_nhds.mpr
  intro ε he
  let δ := ε/(2*C)
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨r,V,hV,hr⟩ := (local_window F h.wet hδ).exists
  let G := fun n p => 𝔼 s ∈ Sweep.square 0 r, g n (p+s)
  have h₁ : ∀ᶠ n in atTop, |squareRead a G n| ≤ C*δ := by
    apply h.local_bound hc hV hδ.le
    filter_upwards [hr] with n hn p hp
    simp only [G,g,expect_sub_distrib,expect_const (square_ne 0 r)]
    rw [expect_comm]
    simp only [shifted_window]
    rw [← Fintype.expect_const (ι:=ASM n) (spatialLimit F z),← expect_sub_distrib]
    exact (abs_expect_le ..).trans (hn _ hp)
  have h₂ := h.shift_average g (by positivity) hg r
  filter_upwards [h₁,(tendsto_iff_dist_tendsto_zero.mp h₂).eventually_lt_const (half_pos he)]
    with n hn hd
  change dist (squareRead a G n - squareRead a g n) 0 < ε/2 at hd
  change dist (squareRead a g n) 0 < ε
  rw [Real.dist_eq,sub_zero,abs_sub_comm] at hd
  rw [Real.dist_eq,sub_zero]
  have h₃ : C*δ = ε/2 := by unfold δ; field_simp
  have h₄ := abs_sub_le (squareRead a g n) (squareRead a G n) 0
  rw [sub_zero,sub_zero] at h₄
  exact h₄.trans_lt (by linarith only [hd,hn,h₃])

end Medium
end AlternatingHeight.Point
