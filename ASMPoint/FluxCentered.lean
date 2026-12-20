module

public import ASMPoint.FluxCommon
public import ASMPoint.FluxDisparity

/-! The common center gives the same cross term up to an error tending to
zero with the clipping ratio. -/

@[expose] public section
noncomputable section

open Filter ASM.Paper.Surface Finset
open scoped Topology Classical BigOperators
namespace AlternatingHeight.Point.Cell
open Heat Contour Moves Green

open Centering

theorem center_cross {k : ℕ} {W : Background} {ω : Ultrafilter ℕ} {z : Plane}
    {α : Fin k → Weights} {Q : Fin k → Field W}
    (hω : (ω : Filter ℕ) ≤ atTop) (hp : Cluster ω z α Q) (L : ℕ) (h : Lattice)
    {b : Field W} (hb : Local b) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ κ : ℝ in 𝓝[>] 0, ∀ᶠ R : ℕ in atTop, ∀ P : Plan, Tuned P κ → P.R = R →
    ∀ D r : ℕ, ∀ᶠ n in (ω : Filter ℕ),
      let A := mixture W α D n
      |crossAt L α h b (fun n => dbox P (mixture W α D n) r (joint α Q n)) n -
        centerPair L R h (b n) A (centerData P A r (joint α Q n))| ≤ ε := by
  obtain ⟨C,hC,hc⟩ := Sublinear.link_row L h hb
  obtain ⟨M,_,hm⟩ := Sublinear.active_bound (fun i => (hp i).weight)
  have ht : Tendsto (fun κ : ℝ => roomBound L (32*(L:ℝ)*κ^2*C) * M)
      (𝓝[>] 0) (𝓝 0) := by
    unfold roomBound
    have hk : Tendsto (fun κ : ℝ => κ) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds
      tendsto_id
    simpa only [zero_pow (by decide : 2 ≠ 0),mul_zero,zero_mul] using
      ((((hk.pow 2).const_mul (32*(L:ℝ))).mul_const C).const_mul (Sublinear.roomSize L : ℝ)).mul_const M
  filter_upwards [ht.eventually_le_const (half_pos he)] with κ hκ
  filter_upwards [eventually_ge_atTop L,eventually_ge_atTop ((2*L+1)^2)] with R hl hr P hk hR D r
  subst R
  let A n := mixture W α D n
  let H n := centerData P (A n) r (joint α Q n)
  have hg : ∀ n X e, |H n X e| ≤ P.K := fun _ _ _ => label_le ..
  have hu := center_limit (fun i => (hp i).weight) hl h hb P.nonneg hg D
  filter_upwards [hm.filter_mono hω,
    ((hu.mono_left hω).eventually (Metric.ball_mem_nhds _ (half_pos he)))] with n hn hf
  rw [Real.dist_eq,sub_zero] at hf
  dsimp only
  rw [fixedCross_eq]
  have hv := (disparity_total α hC.le hk hl hr (hc n) (A n) r (joint α Q n)).trans
    ((mul_le_mul_of_nonneg_left hn (roomBound_nn L (by positivity))).trans hκ)
  exact (abs_sub_le _ _ _).trans ((add_le_add hv hf.le).trans_eq (add_halves _))

end AlternatingHeight.Point.Cell
