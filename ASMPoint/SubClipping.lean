module

public import ASMPoint.SubLoss
public import ASMPoint.SubPrimitive

/-! The area-normalized clipping deficit vanishes for a fixed positive multiple of the radius. The radius of the conditioning tile is arbitrary once it contains the active anchors. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ASM.Paper.Surface Finset
open scoped Topology Classical BigOperators
namespace AlternatingHeight.Point.Cell.Sublinear
open Heat Contour Moves Embed SmoothGrid Green

variable {W : Background} {ω : Ultrafilter ℕ} {z : Plane} {k : ℕ}
  {α : Fin k → Weights} {Q : Fin k → Field W} {η ε τ : ℝ}

theorem shortfall_estimate (hω : (ω : Filter ℕ) ≤ atTop) (hc : Cluster ω z α Q)
    (hm : Balanced ω α Q) {H B : ℝ}
    (hh : ∀ D r R : ℕ, r ≤ D → 2*R ≤ r → ∀ᶠ n in (ω : Filter ℕ),
      (mixture W α D n).law (projectedError α Q D r R n) ≤ area R * H)
    (hb : ∀ t : Lattice, ∀ D : ℕ, ∀ᶠ n in atTop,
      (mixture W α D n).law (fun X => pile X t 0 ^ 2) ≤ B)
    (hη : 0 < η) (he : 0 < ε) :
    ∃ C > (0:ℝ), ∀ D r R : ℕ, r ≤ D → 2*R ≤ r → ∀ K > (0:ℝ),
    ∀ᶠ n in (ω : Filter ℕ),
      (mixture W α D n).law (shortfall α Q D r R K n) ≤
        area R * (K⁻¹ * H + (η * B + η⁻¹*K⁻¹ * (ε * R + C))) := by
  obtain ⟨C,hC,ht⟩ := travel hω hc hm he
  refine ⟨C,hC,fun D r R hr hR K hK => ?_⟩
  have hs := (Sweep.square 0 R).eventually_all.mpr fun t _ => ht t D r
  have hu := (Sweep.square 0 R).eventually_all.mpr fun t _ => (hb t D).filter_mono hω
  filter_upwards [hh D r R hr hR,hs,hu] with n hn h₁ h₂
  apply (shortfall_bound hK hη α Q D r R n).trans
  rw [mul_add (area R),mul_left_comm (area R) K⁻¹]
  refine add_le_add (mul_le_mul_of_nonneg_left hn (by positivity)) ?_
  rw [← area_eq 0 R,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro t ht
  refine add_le_add (mul_le_mul_of_nonneg_left (h₂ t ht) hη.le)
    (mul_le_mul_of_nonneg_left ((h₁ t ht).trans ?_) (by positivity))
  simp only [radius,sub_zero] at ht
  exact add_le_add (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ht) he.le) le_rfl

theorem clipping (hω : (ω : Filter ℕ) ≤ atTop) (hc : Cluster ω z α Q)
    (hm : Balanced ω α Q) (ht : 0 < τ) (he : 0 < ε) :
    ∀ᶠ R : ℕ in atTop, ∀ D r : ℕ, r ≤ D → 2*R ≤ r →
      ∀ᶠ n in (ω : Filter ℕ),
      (mixture W α D n).law (shortfall α Q D r R (τ*R) n) ≤ area R * ε := by
  obtain ⟨H,_,hh⟩ := projected_bound hω hc
  obtain ⟨B,hB,hb⟩ := cluster_pile hc 0 2
  let a := ε/(3*B)
  let b := ε*a*τ/3
  have ha : 0 < a := by unfold a; positivity
  have hε : 0 < b := by unfold b; positivity
  obtain ⟨C,_,hC⟩ := shortfall_estimate hω hc hm hh hb ha hε
  have hv := tendsto_const_div_atTop_nhds_zero_nat ((H+a⁻¹*C)/τ)
  filter_upwards [eventually_gt_atTop 0,hv.eventually_le_const (by positivity : 0 < ε/3)]
    with R hR hv D r hr hR'
  have hK : 0 < τ * R := by positivity
  filter_upwards [hC D r R hr hR' _ hK] with n hn
  apply hn.trans
  apply mul_le_mul_of_nonneg_left _ (area_pos _).le
  have eq : (τ*R)⁻¹ * H + (a * B + a⁻¹*(τ*R)⁻¹ * (b * R + C)) =
      ((H+a⁻¹*C)/τ)/R + a*B + a⁻¹ * b/τ := by field_simp; ring
  rw [eq,show a*B = ε/3 by unfold a; field_simp,
    show a⁻¹ * b/τ = ε/3 by unfold b; field_simp]
  linarith only [hv]

end AlternatingHeight.Point.Cell.Sublinear
