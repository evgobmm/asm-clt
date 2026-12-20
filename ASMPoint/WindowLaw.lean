module

public import ASMPoint.Slow

/-! Concentration of arbitrary tile observations near a liquid point. The window radius can be taken large after the board size tends to infinity. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ASM.Paper.Surface Finset
open scoped Topology Classical BigOperators
namespace AlternatingHeight.Point
open Heat Contour Moves Embed SmoothGrid

namespace Medium
open Green

variable {n k : ℕ} {z : Plane} {ε : ℝ}

theorem neighborhood_add {U : Set Plane} (hu : U ∈ 𝓝 z) (r : ℕ) :
    ∃ V ∈ 𝓝 z, ∀ᶠ n : ℕ in atTop, ∀ p, meshPoint n p ∈ V →
      ∀ t ∈ Sweep.square p r, meshPoint n t ∈ U := by
  obtain ⟨d,hd,h⟩ := Metric.mem_nhds_iff.mp hu
  refine ⟨Metric.ball z (d/2),Metric.ball_mem_nhds _ (half_pos hd),?_⟩
  filter_upwards [eventually_gt_atTop 0,
    (tendsto_const_div_atTop_nhds_zero_nat (r:ℝ)).eventually_lt_const (half_pos hd)]
    with n hn hδ p hp t ht
  apply h
  rw [Metric.mem_ball] at hp ⊢
  apply (dist_triangle _ _ _).trans_lt
  exact (add_lt_add ((mesh_close hn ht).trans_lt hδ) hp).trans_eq (add_halves _)

theorem neighborhood_sites (hz : z ∈ liquid) (r : ℕ) :
    ∃ V ∈ 𝓝 z, ∀ᶠ n : ℕ in atTop, ∀ p, meshPoint n p ∈ V →
      Sweep.square p r ⊆ sites n := by
  obtain ⟨V,hV,h⟩ := neighborhood_add (open_liquid.mem_nhds hz) r
  refine ⟨V,hV,?_⟩
  filter_upwards [eventually_gt_atTop 0,h] with n hn hh p hp t ht
  exact mesh_open_site hn (hh p hp t ht).1

theorem conditional {q : ℕ} (F : Tile q → ℝ) (hz : z ∈ liquid) (he : 0 < ε) :
    ∃ V ∈ 𝓝 z, ∀ᶠ l : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
      ∀ y, meshPoint n y ∈ V →
      (𝔼 M : ASM n, |localMean F (Embed.restrict (2*l) (lowerCorner y l) M) -
        spatialLimit F z|) ≤ ε := by
  have hz' := liquid_regular hz
  obtain ⟨σ,hσ,ha,hb⟩ := interior_margin hz'.2.2.1 hz'.2.2.2
  obtain ⟨B,hB,hF⟩ := tile_bounded F
  obtain ⟨τ,hτ,hs⟩ := localMean_limit F hσ (half_pos he)
  obtain ⟨ρ,hρ,hm⟩ := hz'.bad_trace hτ
  refine ⟨Metric.ball z ρ,Metric.ball_mem_nhds _ hρ,?_⟩
  have hL : Tendsto (fun j : ℕ => 2*j) atTop atTop :=
    tendsto_atTop_mono (fun j => show j ≤ 2*j by omega) tendsto_id
  filter_upwards [hL.eventually hs,hm (ε/(4*B)) (by positivity)] with l hl hv
  filter_upwards [hv] with n hn y hy
  let pred (M : ASM n) := NearTrace (plane (AlternatingHeight.grad ASM.Paper.candidate z).1
    (AlternatingHeight.grad ASM.Paper.candidate z).2)
    (Embed.restrict (2*l) (lowerCorner y l) M) (τ * (2*l:ℕ))
  have hm' : (𝔼 M : ASM n, if pred M then (0:ℝ) else 1) ≤ ε / (4*B) := by
    rw [← mean_uniform,board_integral (Classical.arbitrary _)]
    exact hn _ y hy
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
  apply (expect_le_expect fun M _ => hloc M).trans
  rw [expect_add_distrib,Fintype.expect_const,← mul_expect]
  apply (add_le_add le_rfl (mul_le_mul_of_nonneg_left hm' (by positivity : 0 ≤ 2*B))).trans_eq
  field_simp
  ring

theorem local_window (F : Tile (2*k) → ℝ) (hz : z ∈ liquid) (he : 0 < ε) :
    ∀ᶠ r in atTop, ∃ V ∈ 𝓝 z, ∀ᶠ n : ℕ in atTop, ∀ p, meshPoint n p ∈ V →
      (𝔼 M : ASM n, |window F p r M - spatialLimit F z|) ≤ ε := by
  obtain ⟨B,hB,hF⟩ := tile_bounded F
  have h := liquid_regular hz
  have hm : |spatialLimit F z| ≤ B := localLimit_bound F hF h.2.2.1 h.2.2.2
  let δ := ε^2 / (8 * B)
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨V,hV,hc⟩ := conditional F hz hδ
  obtain ⟨d,hd,hl⟩ := ((eventually_ge_atTop (3*k)).and hc).exists
  have hb : Tendsto (fun r => boundaryCost r (2*d) B) atTop (𝓝 0) := by
    unfold boundaryCost
    exact tendsto_const_nhds.div_atTop (tendsto_atTop_mono
      (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop)
  have hr : Tendsto (fun r => resamplingCost r k d B) atTop (𝓝 0) := by
    unfold resamplingCost
    have hx : Tendsto (fun r : ℕ => 2*(r:ℝ)+1) atTop atTop :=
      tendsto_atTop_mono (fun r => by linarith [Nat.cast_nonneg (α:=ℝ) r])
        tendsto_natCast_atTop_atTop
    exact tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp hx)
  filter_upwards [hb.eventually_lt_const hδ,hr.eventually_lt_const hδ,
    eventually_ge_atTop (2*d)] with r hb hr hr'
  obtain ⟨U,hU,hu⟩ := neighborhood_add hV r
  obtain ⟨D,hD,hs⟩ := neighborhood_sites hz (r+d)
  refine ⟨U ∩ D,inter_mem hU hD,?_⟩
  filter_upwards [hu,hl,hs] with n hu hl hs p hp
  have hfit (j) (hj : j ≤ d) (y) (hy : y ∈ Sweep.square p r) :
      Fits n (2*j) (lowerCorner y j) := by
    apply fits_block
    intro t ht
    apply Moves.subset
    apply hs p hp.2
    simp only [Sweep.mem_square,abs_le] at ht hy ⊢
    omega
  have h₁ := window_second hB hF hm (d:=d) (by omega) hr'
    (hfit k (by omega)) (hfit d le_rfl) (fun y hy => hl _ (hu p hp.1 y hy))
  have h₂ := square_expect univ_nonempty (fun M : ASM n => |window F p r M - spatialLimit F z|)
  simp only [sq_abs] at h₂
  have hD : B * δ = ε^2/8 := by unfold δ; field_simp
  have h₃ := mul_lt_mul_of_pos_left (add_lt_add hb hr) hB
  exact le_of_sq_le_sq (by nlinarith only [h₁,h₂,hD,h₃]) he.le

end Medium
end AlternatingHeight.Point
