module

public import ASMPoint.SubPairBound
public import ASMPoint.SubClipping
public import ASMPoint.NearVertical

/-! Approximation after conditioning and clipping, with a common center on both endpoints of a link. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ASM.Paper.Surface Finset
open scoped Topology Classical BigOperators
namespace AlternatingHeight.Point.Cell.Sublinear
open Heat Contour Moves Embed SmoothGrid Green

variable {k : ℕ} {W : Background} {ω : Ultrafilter ℕ} {z : Plane}
  {α : Fin k → Weights} {Q : Fin k → Field W} {b : Field W} {ε η κ : ℝ}

theorem small_tuning (hη : 0 < η) : ∀ᶠ κ : ℝ in 𝓝[>] 0, 0 < κ ∧ κ ≤ η^2 := by
  have hh : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  filter_upwards [self_mem_nhdsWithin,hh.eventually_le_const (pow_pos hη 2)] with κ hκ hh
  exact ⟨hκ,hh⟩

theorem large_radius (hη : 0 < η) (hκ : 0 < κ) :
    ∀ᶠ R : ℕ in atTop, 0 < κ^2 * R ∧ (κ^2 * R)⁻¹ ≤ η := by
  have hh := tendsto_const_div_atTop_nhds_zero_nat (1/κ^2)
  filter_upwards [eventually_gt_atTop 0,hh.eventually_le_const hη] with R hR hr
  exact ⟨by positivity,(show (κ^2 * R)⁻¹ = 1/κ^2/R by field_simp).le.trans hr⟩

theorem center_approximation (hω : (ω : Filter ℕ) ≤ atTop) (hp : Cluster ω z α Q)
    (hm : Balanced ω α Q) (L : ℕ) (h : Lattice) (hb : Cell.Local b) (he : 0 < ε) :
    ∀ᶠ κ : ℝ in 𝓝[>] 0, ∀ᶠ R : ℕ in atTop, ∀ P : Plan, Tuned P κ → P.R = R →
      ∀ D r : ℕ, 4*R+1 ≤ r → r ≤ D → ∀ᶠ n in (ω : Filter ℕ),
      let A := mixture W α D n
      |centerPair L R h (b n) A (centerData P A r (joint α Q n)) -
        centerPair L R h (b n) A (joint α Q n)| ≤ ε := by
  obtain ⟨d,hd⟩ := pair_projection L h hb
  obtain ⟨C,hC,hc⟩ := coefficient L h hb
  obtain ⟨E,hE,hu⟩ := local_bound hω hp
  obtain ⟨M,hM,hv⟩ := anchor_bound hω hp
  obtain ⟨S,hS,hs⟩ := sampling_bound hω hp
  have hB := pairBudget_pos L hC hE hM hS
  let η := ε / pairBudget L C E M S
  have hη : 0 < η := div_pos he hB
  filter_upwards [small_tuning hη] with κ hκ
  have hclip := clipping hω hp hm (pow_pos hκ.1 2) (pow_pos hη 2)
  have hmove := near_vertical hω hp L (pow_pos hη 2) hκ.1
  filter_upwards [eventually_ge_atTop (L+d),large_radius hη hκ.1,hclip,hmove]
    with R hR hk ha ht P hP eq D r hr hD
  subst R
  have h₁ : 2*P.R ≤ r := by omega
  have h₂ : P.R+L+d ≤ r := by omega
  have h₃ : P.m ≤ η^2 * area P.R := by
    rw [hP.floor]
    exact mul_le_mul_of_nonneg_right hκ.2 (area_pos _).le
  rw [← hP.clip] at hk
  filter_upwards [hu L P.R D r h₁ (by omega) hD,hv D P.R,hs D,ha D r hD h₁,
    ht P hP rfl D r hr hD] with n hn hn' hsn han htn
  rw [← hP.clip] at han
  let A := mixture W α D n
  dsimp only
  rw [← hd n P.R r h₁ h₂ A hD (joint α Q n)]
  exact (center_small (A:=A) (r:=r) (H:=joint α Q n) hC hE hS hη hk.1 hk.2 h₃
    (hc n) (fun X => A.conditional r X (datum α Q n)) hn hsn han hn' htn).trans_eq
      (div_mul_cancel₀ _ hB.ne')

end AlternatingHeight.Point.Cell.Sublinear
