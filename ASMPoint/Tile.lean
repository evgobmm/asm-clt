module

public import ASMPoint.Shift
public import ASMPoint.Lengths

/-! A local block can be resampled with its boundary fixed. We test the resulting
conditional expectation against a slowly changing statistic of the whole board. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ASM.Paper.Surface Finset
open scoped Topology Classical BigOperators
namespace AlternatingHeight.Point
open Heat Contour Moves Embed SmoothGrid

variable {q n l k r : ℕ} {p a : Lattice} {B A D : ℝ} {z : Plane} {x : ℕ → Plane}

theorem fits_block {y : Lattice} (hy : Sweep.square y r ⊆ Moves.box n) :
    Fits n (2*r) (lowerCorner y r) :=
  fun _ ht => hy (corner_box.mpr (box_iff.mp ht))

theorem fits_moving (hz : z ∈ liquid) (hx : Tendsto x atTop (𝓝 z)) (r : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ y ∈ Sweep.square (location x n) (width n),
      Fits n (2*r) (lowerCorner y r) := by
  have hs : Tendsto (fun n : ℕ => ((↑(width n + r):ℝ)/n)) atTop (𝓝 0) := by
    simpa only [Nat.cast_add,add_div,add_zero] using
      width_sublinear.add (tendsto_const_div_atTop_nhds_zero_nat (r:ℝ))
  filter_upwards [block_in (open_liquid.mem_nhds hz) hx hs,
    eventually_gt_atTop 0] with n h hn
  intro y hy
  apply fits_block
  intro w hw
  apply mesh_box hn
  exact (h w (by simp only [Sweep.mem_square,abs_le] at hy hw ⊢; omega)).1

theorem local_conditional {F : Tile q → ℝ} (hz : z ∈ liquid) (hx : Tendsto x atTop (𝓝 z))
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ l : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
      ∀ y ∈ Sweep.square (location x n) (width n),
      (𝔼 M : ASM n, |localMean F (Embed.restrict (2*l) (lowerCorner y l) M) -
        spatialLimit F z|) ≤ ε := by
  have hz' := liquid_regular hz
  obtain ⟨σ,hσ,ha,hb⟩ := interior_margin hz'.2.2.1 hz'.2.2.2
  obtain ⟨B,hB,hF⟩ := tile_bounded F
  obtain ⟨τ,hτ,hs⟩ := localMean_limit F hσ (half_pos he)
  obtain ⟨ρ,hρ,hm⟩ := hz'.bad_trace hτ
  have hL : Tendsto (fun j : ℕ => 2*j) atTop atTop :=
    tendsto_atTop_mono (fun j => show j ≤ 2*j by omega) tendsto_id
  filter_upwards [hL.eventually hs,hm (ε/(4*B)) (by positivity)] with l hl hv
  filter_upwards [hv,block_in (Metric.ball_mem_nhds z hρ) hx width_sublinear] with n hn ht
  intro y hy
  let pred (M : ASM n) := NearTrace (plane (AlternatingHeight.grad ASM.Paper.candidate z).1
    (AlternatingHeight.grad ASM.Paper.candidate z).2)
    (Embed.restrict (2*l) (lowerCorner y l) M) (τ * (2*l:ℕ))
  have hm' : (𝔼 M : ASM n, if pred M then (0:ℝ) else 1) ≤ ε / (4*B) := by
    rw [← mean_uniform,board_integral (Classical.arbitrary _)]
    exact hn _ y (ht y hy)
  have hloc (M : ASM n) :
      |localMean F (Embed.restrict (2*l) (lowerCorner y l) M) - spatialLimit F z| ≤
      ε/2 + 2*B * (if pred M then 0 else 1) := by
    split
    · next hgood =>
      rw [mul_zero,add_zero]
      exact hl ha hb hgood le_rfl
    · have hb₁ := localMean_bound F hF (Embed.restrict (2*l) (lowerCorner y l) M)
      have hb₂ : |spatialLimit F z| ≤ B := localLimit_bound F hF hz'.2.2.1 hz'.2.2.2
      exact (abs_sub ..).trans (by linarith only [he,hb₁,hb₂])
  refine (expect_le_expect (fun M _ => hloc M)).trans ?_
  rw [expect_add_distrib,Fintype.expect_const,← mul_expect]
  apply (add_le_add_right (mul_le_mul_of_nonneg_left hm' (by positivity : 0 ≤ 2*B)) _).trans
  exact le_of_eq (by field_simp;ring)

theorem resampled {F : Tile q → ℝ} {H : ASM n → ℝ} (hF : ∀ t, |F t| ≤ B)
    (hd : 0 ≤ D) (hH : ∀ M, |H M| ≤ A) (hD : ∀ M, ∀ s : Board (region l p) M, |H s.val - H M| ≤ D)
    (hf : Fits n l p) (hl : q ≤ l/3) (m : ℝ) (hm : |m| ≤ B) :
    |𝔼 M, H M * (blockMean F l p M - m)| ≤
      D * (B+B) + A * 𝔼 M : ASM n, |localMean F (Embed.restrict l p M) - m| := by
  rw [← board_uniform (region l p),mul_expect,← Fintype.expect_const
    (ι := ASM n) (D * (B+B)), ← expect_add_distrib]
  apply (abs_expect_le ..).trans
  apply expect_le_expect
  intro M _
  let g (s : Board (region l p) M) := blockMean F l p s.val - m
  have hg : (𝔼 s, g s) = localMean F (Embed.restrict l p M) - m := by
    simp only [g,expect_sub_distrib,Fintype.expect_const,hf.block_mean F hl M]
  have e (s : Board (region l p) M) : H s.val * (blockMean F l p s.val - m) =
      (H s.val - H M) * g s + H M * g s := by unfold g; ring
  simp_rw [e,expect_add_distrib,← mul_expect,hg]
  apply (abs_add_le ..).trans
  refine add_le_add ((abs_expect_le ..).trans (expect_le univ_nonempty fun s _ => ?_)) ?_
  · rw [abs_mul]
    exact mul_le_mul (hD M s) ((abs_sub ..).trans
      (add_le_add (blockMean_bound F hF _ _ _) hm)) (abs_nonneg _) hd
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (hH M) (abs_nonneg _)

end AlternatingHeight.Point
