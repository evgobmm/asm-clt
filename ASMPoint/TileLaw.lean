module

public import ASMPoint.TileRead

/-! An arbitrary fixed tile statistic obeys a law of large numbers in the
moving window. First keep the resampling radius fixed while the window grows. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ASM.Paper.Surface Finset
open scoped Topology Classical BigOperators
namespace AlternatingHeight.Point
open Heat Contour Moves Embed SmoothGrid

variable {n r k d : ℕ} {B δ m : ℝ} {F : Tile (2*k) → ℝ} {p : Lattice}

theorem window_second (hB : 0 < B) (hF : ∀ T, |F T| ≤ B) (hm : |m| ≤ B)
    (hk : 2*k ≤ 2*d/3) (hd : 2*d ≤ r)
    (hfit : ∀ y ∈ Sweep.square p r, Fits n (2*k) (lowerCorner y k))
    (hbig : ∀ y ∈ Sweep.square p r, Fits n (2*d) (lowerCorner y d))
    (hlocal : ∀ y ∈ Sweep.square p r, (𝔼 M : ASM n,
      |localMean F (Embed.restrict (2*d) (lowerCorner y d) M) - m|) ≤ δ) :
    (𝔼 M : ASM n, (window F p r M - m)^2) ≤
      (B+B) * (boundaryCost r (2*d) B + resamplingCost r k d B + δ) := by
  let H (M : ASM n) := window F p r M - m
  let G (y : Lattice) (M : ASM n) := blockMean F (2*d) (lowerCorner y d) M - m
  let L (M : ASM n) := 𝔼 y ∈ Sweep.square p r, G y M
  have hu (M : ASM n) : |H M| ≤ B+B :=
    (abs_sub ..).trans (add_le_add (window_bound hF ..) hm)
  have hclose (M : ASM n) : |H M - L M| ≤ boundaryCost r (2*d) B := by
    simp only [H,L,G,expect_sub_distrib,expect_const (square_ne _ _),sub_sub_sub_cancel_right]
    rw [abs_sub_comm]
    exact window_shift hF (by omega) hd p M
  have h₁ (M : ASM n) : (H M)^2 ≤ H M * L M + (B+B) * boundaryCost r (2*d) B := by
    have hh := (le_abs_self (H M * (H M - L M))).trans
      (by rw [abs_mul]; exact mul_le_mul (hu M) (hclose M) (abs_nonneg _) (by positivity) :
      |H M * (H M - L M)| ≤ (B+B) * boundaryCost r (2*d) B)
    linarith only [hh]
  have h₂ (y : Lattice) (hy : y ∈ Sweep.square p r) :
      (𝔼 M, H M * G y M) ≤
        resamplingCost r k d B * (B+B) + (B+B)*δ := by
    have hr : 0 ≤ resamplingCost r k d B := by unfold resamplingCost; positivity
    refine (le_abs_self _).trans ((resampled hF hr hu ?_ (hbig y hy) hk m hm).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hlocal _ hy) (by positivity))))
    intro M s
    rw [show H s.val - H M = window F p r s.val - window F p r M from sub_sub_sub_cancel_right ..]
    exact window_change hB.le hF hfit s
  apply (expect_le_expect (fun M _ => h₁ M)).trans
  rw [expect_add_distrib,Fintype.expect_const]
  simp only [L,mul_expect]
  rw [expect_comm]
  exact (add_le_add_left (expect_le (square_ne _ _) h₂) _).trans_eq (by ring)

theorem window_limit {z : Plane} {x : ℕ → Plane} (hz : z ∈ liquid)
    (hx : Tendsto x atTop (𝓝 z)) (F : Tile (2*k) → ℝ) :
    Tendsto (fun n => 𝔼 M : ASM n,
      |window F (location x n) (width n) M - spatialLimit F z|) atTop (𝓝 0) := by
  obtain ⟨B,hB,hF⟩ := tile_bounded F
  have h := liquid_regular hz
  have hm : |spatialLimit F z| ≤ B := localLimit_bound F hF h.2.2.1 h.2.2.2
  apply Metric.tendsto_nhds.mpr
  intro ε he
  let δ := ε^2 / (8 * B)
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨d,hd,hlocal⟩ := ((eventually_ge_atTop (3*k)).and
    (local_conditional (F := F) hz hx hδ)).exists
  filter_upwards [hlocal, fits_moving hz hx k, fits_moving hz hx d,
    width_top.eventually (eventually_ge_atTop (2*d)),
    (boundary_small (2*d) B).eventually_lt_const hδ,
    (cost_small k d B).eventually_lt_const hδ] with n hu h₁ h₂ hw hb hc
  let g (M : ASM n) := |window F (location x n) (width n) M - spatialLimit F z|
  have hn : 0 ≤ 𝔼 M, g M := expect_nonneg (fun _ _ => abs_nonneg _)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg hn]
  have hs := square_expect univ_nonempty g
  simp only [g,sq_abs] at hs
  have hu' := window_second hB hF hm (by omega) hw h₁ h₂ hu
  have hh := hs.trans hu'
  have hD : B * δ = ε^2/8 := by unfold δ; field_simp
  have hl := mul_lt_mul_of_pos_left (add_lt_add hb hc) hB
  nlinarith only [he,hh,hD,hl]

end AlternatingHeight.Point
