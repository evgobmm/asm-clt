module

public import ASMPoint.SubWindow
public import ASMPoint.SubDual

/-! The spatial ergodic estimate holds uniformly over all local signs. The averaging radius is chosen after the first test, independently of the radius of the sign. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ASM.Paper.Surface Finset
open scoped Topology Classical BigOperators
namespace AlternatingHeight.Point.Cell.Sublinear
open Heat Contour Moves Embed SmoothGrid Green

open Medium

variable {W : Background} {ω : Ultrafilter ℕ} {z : Plane} {k n r : ℕ}
  {α : Fin k → Weights} {F T : Obs W} {ε B c : ℝ}

theorem sample_block (α : Fin k → Weights) (T F : Obs W) (n r : ℕ) :
    (𝔼 s ∈ Sweep.square 0 r, sampled α (fun n X => shift s T n X * F n X) n) =
      sampled α (fun n X => block r T n X * F n X) n := by
  simp only [sampled,expect_sum_comm]
  apply sum_congr rfl
  intro p _
  rw [← mul_expect,expect_comm]
  simp only [block,expect_mul]

theorem sample_block_bound (hε : 0 ≤ ε) (hf : Bound F 1)
    (hB : ∑ p ∈ sites n, sigma α n p ≤ B)
    (h : ∀ p, sigma α n p ≠ 0 → (𝔼 x, |block r T n (p,x) - c|) ≤ ε) :
    |sampled α (fun n X => block r T n X * F n X) n - c * sampled α F n| ≤ B*ε := by
  rw [sampled,sampled,mul_sum,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right hB hε)
  rw [sum_mul]
  apply sum_le_sum
  intro p _
  by_cases hp : sigma α n p = 0
  · simp [hp]
  rw [mul_left_comm c,← mul_sub,abs_mul,abs_of_nonneg (sigma_nn ..)]
  apply mul_le_mul_of_nonneg_left _ (sigma_nn ..)
  rw [mul_expect,← expect_sub_distrib]
  refine (abs_expect_le ..).trans ((expect_le_expect fun x _ => ?_).trans (h p hp))
  rw [← sub_mul,abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hf n _)

theorem move_product (hω : (ω : Filter ℕ) ≤ atTop)
    (ha : ∀ i, Weight z (α i)) (ht : Bdd T) (hf : Bdd F) (s : Lattice) :
    equilibrium ω α (fun n X => T n X * shift (-s) F n X) =
      equilibrium ω α (fun n X => shift s T n X * F n X) := by
  obtain ⟨A,hA⟩ := ht
  obtain ⟨D,hD⟩ := hf
  rw [← equilibrium_shift hω ha (hA.product (hD.translate (-s))).bdd s]
  apply congrArg (equilibrium (W:=W) ω α)
  funext n X
  simp only [shift,focus,add_neg_cancel_right,Prod.mk.eta]

theorem spatial_average (hω : (ω : Filter ℕ) ≤ atTop) (hz : z ∈ liquid)
    (ha : ∀ i, Weight z (α i)) (ht : Local T) (hb : Bdd T) (he : 0 < ε) :
    ∀ᶠ r in atTop, ∃ c : ℝ, ∀ F, UnitTest F →
      |(𝔼 s ∈ Sweep.square 0 r, equilibrium ω α (fun n X => T n X * shift (-s) F n X)) -
        c * equilibrium ω α F| ≤ ε := by
  obtain ⟨B,hB,hu⟩ := active_bound ha
  have hδ : 0 < ε/B := by positivity
  filter_upwards [moving_window hω hz ht hb hδ] with r hr
  obtain ⟨c,V,hV,hc⟩ := hr
  refine ⟨c,fun F hf => ?_⟩
  simp_rw [move_product hω ha hb hf.2.bdd]
  obtain ⟨A,hA⟩ := hb
  have hv (s : Lattice) := sampled_limit hω ha ((hA.translate s).product hf.2).bdd
  have hw := (tendsto_finsetSum (Sweep.square 0 r) (fun s _ => hv s)
    ).div_const (#(Sweep.square 0 r):ℝ)
  rw [← expect_eq_sum_div_card] at hw
  apply le_of_tendsto (hw.sub ((sampled_limit hω ha hf.2.bdd).const_mul c)).abs
  filter_upwards [hu.filter_mono hω,(focus_sigma ha hV).filter_mono hω,hc]
    with n hn hs hh
  rw [← expect_eq_sum_div_card,sample_block]
  exact (sample_block_bound hδ.le hf.2 hn
    (fun p hp => hh p (hs p hp))).trans_eq (mul_div_cancel₀ _ hB.ne')

end AlternatingHeight.Point.Cell.Sublinear
