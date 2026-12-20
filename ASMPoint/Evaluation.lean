module

public import ASMPoint.Tight

/-! The evaluation identity (13.7), for all the sources needed in the one-point Stein argument. No assumption on the variance of the point observable is made. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ASM.Paper.Surface Finset
open scoped Topology Classical BigOperators
namespace AlternatingHeight.Point
open Heat Contour Moves Descend Real

variable {n : ℕ} {z : Plane} {x : ℕ → Plane} {P D : ℝ → ℝ} {K : ℝ}

theorem centered_square {W : ASM n} (g : States W → ℝ) (P : ℝ → ℝ) :
    (𝔼 s, (centeredProbe P g s)^2) ≤ 𝔼 s, (P (g s) - P 0)^2 := by
  let m := 𝔼 s, P (g s)
  have iden (a : ℝ) : (𝔼 s, (P (g s)-a)^2) =
      (𝔼 s, (P (g s))^2) - 2*m*a + a^2 := by
    simp only [m,sub_sq,expect_add_distrib,expect_sub_distrib,
      ← expect_mul,← mul_expect,Fintype.expect_const]
  unfold centeredProbe
  rw [iden,iden]
  change (𝔼 s, (P (g s))^2) - 2*m*m + m^2 ≤ _
  linarith only [sq_nonneg (m-P 0)]

theorem bounded_source (hz : z ∈ liquid) (hx : Tendsto x atTop (𝓝 z)) (W : Background)
    (hp : SmoothProbe P D K) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ n in atTop, sd (forcing (W:=W) (location x) P n) ≤ M := by
  obtain ⟨B,hB,h⟩ := block_tight hz hx W
  refine ⟨√(1+K^2*B),by positivity,?_⟩
  filter_upwards [h] with n hn
  apply sqrt_le_sqrt
  apply add_le_add le_rfl
  apply (centered_square _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left hn (sq_nonneg K))
  rw [mul_expect]
  apply expect_le_expect
  intro s _
  have ht := pow_le_pow_left₀ (abs_nonneg _) (hp.lip 0 (averaged W (location x) n s)) 2
  simpa only [sq_abs,sub_zero,mul_pow] using ht

theorem evaluation (hz : z ∈ liquid) (hx : Tendsto x atTop (𝓝 z)) (W : Background)
    (hp : SmoothProbe P D K) :
    Tendsto (fun n => meanForce W (location x) P n - activity z *
      scaledMean W (location x) P n) atTop (𝓝 0) := by
  obtain ⟨δ,hδ,hd⟩ := relative_evaluation hz hx W hp
  obtain ⟨M,_,h⟩ := bounded_source hz hx W hp
  have hh := hδ.abs.mul_const M
  rw [_root_.abs_zero,zero_mul] at hh
  apply AlternatingHeight.Point.abs_zero hh
  filter_upwards [hd,h] with n hn hm
  exact hn.trans (mul_le_mul (le_abs_self _) hm (sd_pos _).le (abs_nonneg _))

abbrev targetVariance (z : Plane) := pointVariance ASM.Paper.candidate entropy z

def kappa (z : Plane) := targetVariance z / (activity z)^2

theorem kappa_mul {z : Plane} (hz : z ∈ liquid) :
    activity z * (kappa z * activity z) = targetVariance z := by
  have hm := activity_pos hz
  unfold kappa
  field_simp

def FundamentalTest (W : Background) (v : Centers) (z : Plane) :=
  ∃ b : Field W, FlatAt v (kappa z) b ∧ ∀ P D K, SmoothProbe P D K →
    Tendsto (fun n => interaction (current W v P n) (b n) - scaledMean W v P n)
      atTop (𝓝 0)

theorem FundamentalTest.stein {W : Background} (h : FundamentalTest W (location x) z)
    (hz : z ∈ liquid) (hx : Tendsto x atTop (𝓝 z)) :
    Stein (average x width) (targetVariance z) := by
  intro P D K hp
  obtain ⟨b,hb,hw⟩ := h
  have h₁ := hb.test (block_inside hz hx) (local_activity hz hx W) hp
  have h₂ := hw P D K hp
  have hh := (evaluation hz hx W hp).add ((h₁.sub h₂).const_mul (activity z))
  simp only [sub_zero,mul_zero,zero_add] at hh
  apply hh.congr'
  refine Eventually.of_forall fun n => ?_
  rw [residual,sample_mean W x n (fun a => a * P a),sample_mean W x n D]
  change _ = meanForce W (location x) P n - targetVariance z * meanSlope W (location x) D n
  rw [← kappa_mul hz]
  ring

theorem of_fundamental (W : Background)
    (h : ∀ z ∈ liquid, ∀ x : ℕ → Plane, Tendsto x atTop (𝓝 z) →
      FundamentalTest W (location x) z) : OnePointFluctuations :=
  of_block_stein (fun z hz x _ hx => (h z hz x hx).stein hz hx)

end AlternatingHeight.Point
