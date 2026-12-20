module

public import ASMPoint.FarEnergy
public import ASMPoint.FluxJoint

/-! Jensen's inequality on the dyadic average and the average of radii preserves a uniform bound on the energy of nearby links. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ASM.Paper.Surface Finset
open scoped Topology Classical BigOperators
namespace AlternatingHeight.Point.Cell
open Heat Contour Moves Embed SmoothGrid Green

theorem near_of_box {ω : Ultrafilter ℕ} {k : ℕ} {B : Background} {α : Fin k → Weights}
    {Q : Fin k → Field B}
    (hb : ∃ C > (0:ℝ), ∀ᶠ κ : ℝ in 𝓝[>] 0, ∀ᶠ R : ℕ in atTop, ∀ P : Plan,
      Tuned P κ → P.R=R → ∀ D r : ℕ, 2*P.R ≤ r → r ≤ D → ∀ᶠ n in (ω : Filter ℕ),
      let d := dbox P (mixture B α D n) r (joint α Q n)
      Charges.mean α (fun e => ∑ f, Charges.nearby e f * (d e - d f)^2) ≤ C) :
    NearBound ω α Q := by
  obtain ⟨C,hC,hb⟩ := hb
  have jensen {n : ℕ} {s : Finset ℕ} (hs : s.Nonempty) (d : ℕ → Labels (B n))
      (hd : ∀ i ∈ s, Charges.mean α (fun e => ∑ f, Charges.nearby e f *
        (d i e - d i f)^2) ≤ C) :
      Charges.mean α (fun e => ∑ f, Charges.nearby e f *
        ((𝔼 i ∈ s, d i e) - (𝔼 i ∈ s, d i f))^2) ≤ C := by
    refine le_trans ?_ (expect_le hs hd)
    rw [← Far.mean_expect α s (fun i e => ∑ f, Charges.nearby e f * (d i e - d i f)^2)]
    apply Charges.mean_mono
    intro e _
    rw [expect_sum_comm]
    apply sum_le_sum
    intro f _
    rw [← expect_sub_distrib,← mul_expect]
    exact mul_le_mul_of_nonneg_left (square_expect hs _) (Charges.nearby_nn ..)
  refine ⟨C,hC,?_⟩
  filter_upwards [hb] with κ hk
  filter_upwards [hk] with R hR P ht he J hJ _
  have bounds (j : ℕ) (r : ℕ) (hr : r ∈ spanRadii (shellScale P.R j)) :
      2*P.R ≤ r ∧ r ≤ 2*shellScale P.R j := by
    obtain ⟨h₁,h₂⟩ := mem_Ico.mp hr
    have hh := shellScale_ge P.R j
    exact ⟨by omega,h₂.le⟩
  filter_upwards [(range J).eventually_all.mpr fun j _ =>
    (spanRadii (shellScale P.R j)).eventually_all.mpr fun r hr =>
      hR P ht he (2*shellScale P.R j) r (bounds j r hr).1 (bounds j r hr).2] with n hn
  refine jensen (n:=n) (s:=range J) ⟨0,mem_range.mpr hJ⟩
    (fun j => dshell P (mixture B α (2*shellScale P.R j) n)
      (shellScale P.R j) (joint α Q n)) ?_
  intro j hj
  exact jensen (spanRadii_ne (shellScale_pos P.R j))
    (fun r => dbox P (mixture B α (2*shellScale P.R j) n) r (joint α Q n)) (hn j hj)

end AlternatingHeight.Point.Cell
