module

public import ASMPoint.Penalty
public import ASMCLT.Heat.GridPinnedSlope

/-! A buffered square inside the liquid, with a uniform moment estimate at each site. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ASM.Paper.Surface Finset
open scoped Topology Classical BigOperators
namespace AlternatingHeight.Point
open Heat Contour Moves Descend SmoothGrid

variable {n d A : ℕ} {z : Plane} {x : ℕ → Plane} {p v : Lattice} {C : ℝ}

theorem div_radius (ha : 0 < A) (hn : 0 < n) : (↑(n/A):ℝ)/n ≤ 1/(A:ℝ) := by
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact_mod_cast Nat.div_mul_le_self n A

theorem within_radius {U : Set Plane} (hU : U ∈ 𝓝 z) (hx : Tendsto x atTop (𝓝 z))
    (a : ℕ) : ∃ A ≥ a, 0 < A ∧ ∀ᶠ n in atTop,
    ∀ p ∈ Sweep.square (location x n) (n/A), ∀ y ∈ Sweep.square p (n/A),
      meshPoint n y ∈ U := by
  obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨B,hB⟩ := exists_nat_gt (4/δ)
  let A := max a B
  have h : 4/δ < (A:ℝ) := hB.trans_le (Nat.cast_le.mpr (le_max_right ..))
  have ha : 0 < A := Nat.cast_pos.mp (lt_trans (by positivity) h)
  have h₁ : 1/(A:ℝ) < δ/4 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num),one_mul,mul_comm]
    exact (div_lt_iff₀ hδ).mp h
  refine ⟨A,le_max_left ..,ha,?_⟩
  filter_upwards [eventually_gt_atTop 0,
    Metric.tendsto_nhds.mp (base_tendsto hx) (δ/2) (by positivity)] with n hn hv
  intro p hp y hy
  apply hd
  exact (dist_triangle _ _ _).trans_lt
    ((add_le_add ((mesh_close hn hy).trans (div_radius ha hn))
      ((dist_triangle _ _ _).trans (add_le_add ((mesh_close hn hp).trans
      (div_radius ha hn)) hv.le))).trans_lt (by linarith only [h₁]))

structure Interior (W : ASM n) (v : Lattice) (d : ℕ) (C : ℝ) : Prop where
  positive : 0 < d
  constant : 0 < C
  buffer : ∀ p ∈ Sweep.square v d, Sweep.square p d ⊆ sites n
  runs : ∀ p ∈ Sweep.square v d, RunControl W p d C

theorem interior (hz : z ∈ liquid) (hx : Tendsto x atTop (𝓝 z)) :
    ∃ A : ℕ, 0 < A ∧ ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, ∀ W : ASM n,
      Interior W (location x n) (n/A) C := by
  have hb : 0 < 49 * Real.log 2 := by positivity
  obtain ⟨ρ,hρ,a,C,ha,hC,h⟩ := StrongRun.around (liquid_regular hz) hb
  obtain ⟨A,hAa,hA,he⟩ := within_radius (inter_mem (open_liquid.mem_nhds hz)
    (Metric.ball_mem_nhds _ hρ)) hx a
  refine ⟨A,hA,C,hC,?_⟩
  filter_upwards [he,h,eventually_ge_atTop A] with n hn hu hN W
  refine ⟨Nat.div_pos hN hA,hC,?_,?_⟩
  · exact fun p hp _ hy => mesh_open_site (hA.trans_le hN) (hn p hp _ hy).1.1
  intro p hp k hk
  have hk' := hk.trans (Nat.div_le_div_left hAa ha)
  simpa only [min_eq_left hk'] using hu p (hn p hp p (by simp [Sweep.mem_square]; positivity)).2 W k

theorem width_interior (ha : 0 < A) : ∀ᶠ n in atTop, width n ≤ n/A := by
  filter_upwards [width_sublinear.eventually_le_const (show 0 < 1 / (A:ℝ) by positivity),
    eventually_gt_atTop 0] with n h hn
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul] at h
  exact (Nat.le_div_iff_mul_le ha).mpr (by exact_mod_cast h)

theorem twice_radius (ha : 0 < A) (h : A ≤ n) : n ≤ n/A * (2*A) := by
  have h' : n < (n/A+1)*A := (Nat.div_lt_iff_lt_mul ha).mp (Nat.lt_succ_self _)
  apply h'.le.trans
  rw [← mul_assoc]
  have := Nat.div_pos h ha
  exact Nat.mul_le_mul_right _ (by omega)

def supBound (n : ℕ) (B : ℝ) := (2*(n:ℝ)^2+2)*(2*(9216*(n:ℝ)^2)*B)

theorem cheap_sup (ha : 0 < A) {B : ℝ} (hb : 0 ≤ B) :
    ∀ᶠ n : ℕ in atTop, (n:ℝ)^2 * (4*(supBound n B)^2 / Descend.penalty (n/A)) ≤ 1 := by
  let L := 8*9216*B
  have ht := (tendsto_pow_const_div_const_pow_of_one_lt 10
    (show (1:ℝ) < 2^24 by norm_num)).mul_const ((2*(A:ℝ))^10 * (4*L^2))
  rw [zero_mul] at ht
  obtain ⟨k,hk⟩ := eventually_atTop.mp (ht.eventually_lt_const one_pos)
  filter_upwards [eventually_ge_atTop (k*A),eventually_ge_atTop A] with n hn hN
  have hd := (Nat.le_div_iff_mul_le ha).mpr hn
  have hh : (1:ℝ) ≤ n := by exact_mod_cast ha.trans_le hN
  have he : supBound n B ≤ (n:ℝ)^4 * L := by
    have h₂ := mul_le_mul_of_nonneg_right (show 2*(n:ℝ)^2+2 ≤ 4*(n:ℝ)^2 by nlinarith)
      (show 0 ≤ 2*(9216*(n:ℝ)^2)*B by positivity)
    exact h₂.trans_eq (by unfold L; ring)
  calc
    _ ≤ (n:ℝ)^2 * (4*((n:ℝ)^4 * L)^2 / Descend.penalty (n/A)) := by
      have := penalty_pos (n/A)
      gcongr
      unfold supBound
      positivity
    _ = (n:ℝ)^10 * (4*L^2 / Descend.penalty (n/A)) := by ring
    _ ≤ ((↑(n/A):ℝ) * (2*A))^10 * (4*L^2 / Descend.penalty (n/A)) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg n)
      (by exact_mod_cast twice_radius ha hN) _) (div_nonneg (by positivity) (penalty_pos _).le)
    _ ≤ _ := by
      refine le_trans (le_of_eq ?_) (hk (n/A) hd).le
      simp only [Descend.penalty,pow_mul]
      ring

end AlternatingHeight.Point
