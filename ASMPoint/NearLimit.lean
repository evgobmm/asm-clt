module

public import ASMPoint.NearSample
public import ASMPoint.NearProjected
public import ASMPoint.FarEnergy
public import ASMPoint.SubMovement

/-! Uniform mean bound for the short-range contribution of a single box average, using the local projection and a moment of the root budget. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ASM.Paper.Surface Finset
open scoped Topology Classical BigOperators
namespace AlternatingHeight.Point.Cell.Near
open Heat Contour Moves Green

variable {n k : ℕ} {W : ASM n} {B : Background} {z : Plane} {α : Fin k → Weights}

open Charges

variable {ω : Ultrafilter ℕ} {Q : Fin k → Field B}

theorem box_limit (hω : (ω : Filter ℕ) ≤ atTop) (hz : z ∈ liquid)
    (hp : Cluster ω z α Q)
    (h : ∀ {n : ℕ} {V : ASM n} {d₀ a₀ : ℕ} {P : Plan} {κ : ℝ},
      0 < a₀ → Cut d₀ P.R → Tuned P κ →
      ∀ (A : Ensemble V) (r : ℕ) (H : Data V) (e : Rises V),
        (∑ f, nearby e f * (dbox P A r H e - dbox P A r H f)^2) ≤
          2 * (𝔼 t ∈ Sweep.square 0 P.R, localRow a₀ d₀ P A r H t e) +
          1048576 * Charges.budget a₀ e ^ 196) :
    ∃ C > (0:ℝ), ∀ᶠ κ : ℝ in 𝓝[>] 0, ∀ᶠ R : ℕ in atTop, ∀ P : Plan,
      Tuned P κ → P.R = R → ∀ D r : ℕ, 2*P.R ≤ r → r ≤ D →
      ∀ᶠ n in (ω : Filter ℕ),
        let d := dbox P (mixture B α D n) r (joint α Q n)
        mean α (fun e => ∑ f, nearby e f * (d e - d f)^2) ≤ C := by
  obtain ⟨T⟩ := control hz (fun i => (hp i).weight) B
  obtain ⟨C,hC,hc⟩ := law_projectedCost hω hp
  obtain ⟨M,hM,hm⟩ := law_projectedMovement hω hp
  have hB := T.power_nn 196
  refine ⟨2*(1+(2*C+2*M))+1048576*T.powerCost 196,by positivity,?_⟩
  have hg : ∀ᶠ κ : ℝ in 𝓝[>] 0, 0 < κ := self_mem_nhdsWithin
  filter_upwards [hg] with κ hκ
  filter_upwards [threshold hκ,choose_cut] with R hv hcut P ht he D r hR hr
  obtain ⟨d₀,hd⟩ := hcut
  have hs := hv P ht he
  rw [← he] at hd hs

  filter_upwards [local_shift T.Apos hω hp d₀ P D r,hc P.R D r hR hr,
    hm P κ D r ht hR hr,(T.powers 196).filter_mono hω] with n hl hu hw hb
  let A := mixture B α D n
  let H := joint α Q n
  have hi : A.law (fun X => ∑ e ∈ active X P.R, row T.A d₀ P A r H X.1 e) /
      area P.R ≤ 2*C + 2*M := by
    rw [div_le_iff₀ (area_pos _)]
    have hr' : r ≤ A.D := hr
    refine (row_law T.Apos hd hs hR hr' (joint_by_site α Q n)).trans ?_
    exact (add_le_add (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 2))
      (mul_le_mul_of_nonneg_left hw (by norm_num : (0:ℝ) ≤ 2))).trans_eq (by ring)
  refine (mean_mono (α:=α) (fun e _ => h T.Apos hd ht A r H e)).trans ?_
  rw [mean_add,mean_scale,mean_scale,
    Far.mean_expect α _ (localRow T.A d₀ P A r H)]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (hl.trans (add_le_add le_rfl hi)) (by norm_num))
    (mul_le_mul_of_nonneg_left hb (by norm_num))

end AlternatingHeight.Point.Cell.Near
