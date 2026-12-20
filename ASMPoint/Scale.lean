module

public import ASMPoint.Radius

/-! The moving block is eventually contained in any prescribed neighborhood
of the liquid point, with all its nodes in the physical square. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ASM.Paper.Surface Finset
open scoped Topology Classical BigOperators
namespace AlternatingHeight.Point
open Heat Contour Moves

def scale (n : ℕ) : ℝ := (Real.sqrt (Real.log n))⁻¹

theorem scale_zero : Tendsto scale atTop (𝓝 0) :=
  (Real.tendsto_sqrt_atTop.comp log_atTop).inv_tendsto_atTop

theorem scale_positive : ∀ᶠ n in atTop, 0 < scale n := by
  filter_upwards [log_atTop.eventually (eventually_gt_atTop 0)] with n hn
  exact inv_pos.mpr (Real.sqrt_pos_of_pos hn)

theorem scale_small : ∀ᶠ n in atTop, scale n ∈ Set.Ioc (0:ℝ) 1 :=
  scale_positive.and (scale_zero.eventually_le_const (by norm_num))

theorem width_sublinear : Tendsto (fun n : ℕ => (width n:ℝ)/n) atTop (𝓝 0) := by
  apply squeeze_zero' (Eventually.of_forall fun n => by positivity) _ width_small
  filter_upwards [log_atTop.eventually (eventually_gt_atTop 0)] with n hn
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hn (Real.log_le_self (Nat.cast_nonneg _))

variable {n r : ℕ} {z : Plane} {x : ℕ → Plane} {p q : Lattice}

abbrev location (x : ℕ → Plane) (n : ℕ) := base n (x n)

theorem mesh_close (hn : 0 < n) (hp : p ∈ Sweep.square q r) :
    dist (meshPoint n p) (meshPoint n q) ≤ (r:ℝ) / n := by
  simp only [meshPoint, Prod.dist_eq, Real.dist_eq, ← sub_div, abs_div, Nat.abs_cast,
    max_le_iff,div_le_div_iff_of_pos_right (by positivity : 0 < (n:ℝ))]
  exact_mod_cast Sweep.mem_square.mp hp

theorem mesh_box (hn : 0 < n) (hp : meshPoint n p ∈ openSquare) :
    p ∈ Moves.box n := by
  have h (j : ℤ) (hj : (j:ℝ)/n ∈ Set.Ioo (0:ℝ) 1) : 0 ≤ j ∧ j ≤ (n:ℤ) := by
    have ha := (le_div_iff₀ (by positivity : 0 < (n:ℝ))).mp hj.1.le
    have hb := (div_le_iff₀ (by positivity : 0 < (n:ℝ))).mp hj.2.le
    exact_mod_cast (show (0:ℝ) ≤ j ∧ (j:ℝ) ≤ n by constructor <;> linarith)
  have hx := h p.1 hp.1
  have hy := h p.2 hp.2
  exact Moves.in_box.mpr ⟨hx.1,hy.1,hx.2,hy.2⟩

theorem block_in {U : Set Plane} (hu : U ∈ 𝓝 z) (hx : Tendsto x atTop (𝓝 z))
    {s : ℕ → ℕ} (hs : Tendsto (fun n : ℕ => (s n:ℝ)/n) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, ∀ p ∈ Sweep.square (location x n) (s n), meshPoint n p ∈ U := by
  obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhds_iff.mp hu
  have h := hs.add (tendsto_iff_dist_tendsto_zero.mp (base_tendsto hx))
  rw [zero_add] at h
  filter_upwards [h.eventually_lt_const hδ,eventually_gt_atTop 0] with n hn hN
  intro p hp
  apply hd
  exact (dist_triangle _ _ _).trans_lt ((add_le_add_left (mesh_close hN hp) _).trans_lt hn)

theorem block_inside (hz : z ∈ liquid) (hx : Tendsto x atTop (𝓝 z)) :
    ∀ᶠ n in atTop, Sweep.square (location x n) (width n) ⊆ Moves.box n := by
  filter_upwards [block_in (open_liquid.mem_nhds hz) hx width_sublinear,
    eventually_gt_atTop 0] with n h hn
  exact fun _ hp => mesh_box hn (h _ hp).1

end AlternatingHeight.Point
