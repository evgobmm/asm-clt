module

public import ASMPoint.FarLocal
public import ASMPoint.FarLink

/-! Uniform remote energy of the dyadic test. Each internal projection is sampled once via the change of center. Contacts crossing the boundary are controlled after dyadic averaging. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ASM.Paper.Surface Finset
open scoped Topology Classical BigOperators
namespace AlternatingHeight.Point.Cell.Far
open Heat Contour Moves Green

variable {n k : ℕ} {W : ASM n} {B : Background} {z : Plane} {α : Fin k → Weights}

open Charges

variable {ω : Ultrafilter ℕ} {Q : Fin k → Field B} {P : Plan} {J : ℕ}

theorem mean_expect {ι : Type} (α : Fin k → Weights) (s : Finset ι)
    (g : ι → Labels W) :
    mean α (fun e => 𝔼 i ∈ s, g i e) = 𝔼 i ∈ s, mean α (g i) := by
  simp only [mean,div_eq_mul_inv,mul_expect,← expect_mul,expect_sum_comm]

theorem price_of_mean {C M : ℝ} (hJ : 0 < J) (hK : P.K^2 ≤ (J:ℝ))
    (A : ℕ → Ensemble W) (H : Data W)
    (hw : ∀ e : Rises W, sigma α n (root e) ≠ 0 → safe P J e)
    (hc : ∀ j ∈ range J, mean α (coreCost P (A j) (shellScale P.R j) H) ≤ C)
    (hm : ∀ j ∈ range J, mean α (cutCost (W:=W) P.R j) ≤ M) :
    mean α (fun e => ∑ f ∈ univ.filter (Remote e),
      bond e f * (blend P J A H e - blend P J A H f)^2) ≤ 2*(2*C + 288*M) := by
  refine (remote_twice α _).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  refine (mean_mono (fun e he => price_of_row hJ hK A H (hw e he))).trans ?_
  rw [mean_add,mean_scale,mean_scale,
    mean_expect α _ (fun j => coreCost P (A j) (shellScale P.R j) H),
    mean_expect α _ (fun j => cutCost (W:=W) P.R j)]
  have hn : (range J).Nonempty := ⟨0,mem_range.mpr hJ⟩
  exact add_le_add (mul_le_mul_of_nonneg_left (expect_le hn hc) (by norm_num))
    (mul_le_mul_of_nonneg_left (expect_le hn hm) (by norm_num))

theorem core_limit (hω : (ω : Filter ℕ) ≤ atTop) (hp : Cluster ω z α Q) :
    ∃ C > (0:ℝ), ∀ (κ : ℝ) (P : Plan), Tuned P κ → ∀ j : ℕ, ∀ᶠ n in (ω : Filter ℕ),
      let L := shellScale P.R j
      mean α (coreCost P (mixture B α (2*L) n) L (joint α Q n)) ≤ C := by
  obtain ⟨C,hC,hc⟩ := inner_limit hω hp
  refine ⟨C,hC,fun κ P ht j => ?_⟩
  let L := shellScale P.R j
  have hL : 4*P.R+1 ≤ L := shellScale_ge P.R j
  have hlo (r : ↥(spanRadii L)) : 2*P.R ≤ (r:ℕ) :=
    (show 2*P.R ≤ L by omega).trans (mem_Ico.mp r.property).1
  have hhi (r : ↥(spanRadii L)) : (r:ℕ) ≤ 2*L := (mem_Ico.mp r.property).2.le
  filter_upwards [eventually_all.mpr (fun r : ↥(spanRadii L) =>
    hc P κ (2*L) r ht (hlo r) (hhi r))] with n hn
  let A := mixture B α (2*L) n
  let H := joint α Q n
  change mean α (fun e => 𝔼 r ∈ spanRadii L,
    𝔼 t ∈ Sweep.square 0 P.R, fixedCost P A r H t e) ≤ C
  rw [mean_expect α _ (fun r e => 𝔼 t ∈ Sweep.square 0 P.R, fixedCost P A r H t e)]
  apply expect_le (spanRadii_ne (shellScale_pos ..))
  intro r hr
  rw [mean_expect α _ (fixedCost P A r H)]
  exact hn ⟨r,hr⟩

theorem uniform (hω : (ω : Filter ℕ) ≤ atTop) (hz : z ∈ liquid)
    (hp : Cluster ω z α Q) :
    ∃ C > (0:ℝ), ∀ (κ : ℝ) (P : Plan), Tuned P κ →
      ∀ J : ℕ, 0 < J → P.K^2 ≤ (J:ℝ) → ∀ᶠ n in (ω : Filter ℕ),
        mean α (fun e : Rises (B n) => ∑ f ∈ univ.filter (Remote e),
          bond e f * (dtest α Q P J n e - dtest α Q P J n f)^2) ≤ C := by
  obtain ⟨T⟩ := control hz (fun i => (hp i).weight) B
  obtain ⟨C,hC,hc⟩ := core_limit hω hp
  have hM := T.charge_nn 2
  refine ⟨2*(2*C + 288*(196*T.chargeCost 2)),by positivity,fun κ P h J hJ hK => ?_⟩
  filter_upwards [eventually_all.mpr (fun j : ↥(range J) => hc κ P h j),
    (eventually_all.mpr (fun j : ↥(range J) => cutCost_limit T P.R j)).filter_mono hω,
    (eventually_all.mpr (fun j : ↥(range J) =>
      T.interior (3*shellScale P.R j))).filter_mono hω] with n hi hm hw
  let A := fun j => mixture B α (2*shellScale P.R j) n
  exact price_of_mean (α:=α) hJ hK A (joint α Q n)
    (fun e he j hj => hw ⟨j,hj⟩ (root e) he)
    (fun j hj => hi ⟨j,hj⟩) (fun j hj => hm ⟨j,hj⟩)

end AlternatingHeight.Point.Cell.Far

namespace AlternatingHeight.Point.Cell
open Heat Contour Moves Green

theorem remote_energy {ω : Ultrafilter ℕ} {B : Background} {z : Plane} {k : ℕ}
    {α : Fin k → Weights} {Q : Fin k → Field B}
    (hω : (ω : Filter ℕ) ≤ atTop) (hz : z ∈ liquid) (hp : Cluster ω z α Q) :
    ∃ C > (0:ℝ), ∀ᶠ κ : ℝ in 𝓝[>] 0, ∀ᶠ R : ℕ in atTop, ∀ P : Plan,
      Tuned P κ → P.R = R → ∀ J : ℕ, 0 < J → P.K^2 ≤ (J:ℝ) →
      ∀ᶠ n in (ω : Filter ℕ), Charges.mean α (fun e : Rises (B n) =>
        ∑ f, if Remote e f then
          bond e f * (dtest α Q P J n e - dtest α Q P J n f)^2 else 0) ≤ C := by
  obtain ⟨C,hC,h⟩ := Far.uniform hω hz hp
  refine ⟨C,hC,Eventually.of_forall fun κ => Eventually.of_forall fun _ P ht _ J hJ hK => ?_⟩
  simpa only [sum_filter] using h κ P ht J hJ hK

end AlternatingHeight.Point.Cell
