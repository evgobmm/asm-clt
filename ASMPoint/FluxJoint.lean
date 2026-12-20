module

public import ASMPoint.FluxVariational
public import ASMPoint.FluxIdentification
public import ASMPoint.Calibrated

/-! Combining the two energy estimates and passing from a local
approximation to the one-point fluctuation theorem. -/

@[expose] public section
noncomputable section

open Filter ASM.Paper.Surface Finset
open scoped Topology Classical BigOperators
namespace AlternatingHeight.Point.Cell
open Heat Contour Moves Green

variable {k : ℕ} {B : Background} {ω : Ultrafilter ℕ} {z : Plane}
    {α : Fin k → Weights} {Q : Fin k → Field B}

def NearBound (ω : Ultrafilter ℕ) (α : Fin k → Weights) (Q : Fin k → Field B) :=
  ∃ C > (0:ℝ), ∀ᶠ κ : ℝ in 𝓝[>] 0, ∀ᶠ R : ℕ in atTop,
    ∀ P : Plan, Tuned P κ → P.R=R → ∀ J : ℕ, 0<J → P.K^2 ≤ (J:ℝ) →
      ∀ᶠ n in (ω : Filter ℕ), Charges.mean α (fun e => ∑ f, Charges.nearby e f *
        (dtest α Q P J n e - dtest α Q P J n f)^2) ≤ C

def RemoteBound (ω : Ultrafilter ℕ) (α : Fin k → Weights) (Q : Fin k → Field B) :=
  ∃ C > (0:ℝ), ∀ᶠ κ : ℝ in 𝓝[>] 0, ∀ᶠ R : ℕ in atTop,
    ∀ P : Plan, Tuned P κ → P.R=R → ∀ J : ℕ, 0<J → P.K^2 ≤ (J:ℝ) →
      ∀ᶠ n in (ω : Filter ℕ), Charges.mean α (fun e => ∑ f, if Remote e f then bond e f *
        (dtest α Q P J n e - dtest α Q P J n f)^2 else 0) ≤ C

theorem expense_split {n : ℕ} {V : ASM n} (d : Labels V) (e : Rises V) :
    expense d e = (∑ f, Charges.nearby e f * (d e-d f)^2) +
      (∑ f, if Remote e f then bond e f * (d e-d f)^2 else 0) := by
  rw [expense,← sum_add_distrib]
  apply sum_congr rfl
  intro f _
  by_cases he : e = f
  · simp [he]
  by_cases hr : Remote e f <;> simp [Charges.nearby,LocalBond.atHome,he,hr]

theorem joint_energy (hn : NearBound ω α Q) (hr : RemoteBound ω α Q) :
    BoundedTrials ω α Q := by
  obtain ⟨C,hC,hc⟩ := hn
  obtain ⟨D,hD,hd⟩ := hr
  refine ⟨C+D,add_pos hC hD,?_⟩
  filter_upwards [hc,hd] with κ hk hu
  filter_upwards [hk,hu] with R h₁ h₂ P hp hR J hJ hj
  filter_upwards [h₁ P hp hR J hJ hj,h₂ P hp hR J hJ hj] with n hx hy
  rw [Charges.testEnergy_mean]
  simp only [funext (expense_split (dtest α Q P J n)),Charges.mean_add]
  exact add_le_add hx hy

theorem universal_of_trials (hz : z ∈ liquid) (hω : (ω : Filter ℕ) ≤ atTop)
    (h : ∀ (k : ℕ) (α : Fin k → Weights) (Q : Fin k → Field B),
      Cluster ω z α Q → Balanced ω α Q → NearBound ω α Q ∧ RemoteBound ω α Q ∧
        WeakTrials ω α Q) : Universal ω B z := by
  intro k α Q hp hb
  obtain ⟨hn,hr,hw⟩ := h k α Q hp hb
  exact flux_balanced hz hω hp (joint_energy hn hr) hw

theorem point_of_trials (B : Background) (h : ∀ z, z ∈ liquid → ∀ ω : Ultrafilter ℕ,
    (ω : Filter ℕ) ≤ atTop → ∀ (k : ℕ) (α : Fin k → Weights) (Q : Fin k → Field B),
      Cluster ω z α Q → Balanced ω α Q → NearBound ω α Q ∧ RemoteBound ω α Q ∧
        WeakTrials ω α Q) : OnePointFluctuations :=
  point_of_calibrated B fun z hz ω hω =>
    ⟨universal_of_trials hz hω (h z hz ω hω), calibrated hω B hz⟩

end AlternatingHeight.Point.Cell
