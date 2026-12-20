module

public import ASMPoint.TileLaw

/-! The density of rises through the moving observation square converges in mean.
Its limit is the activity of the four-rule graph at the limiting slope. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ASM.Paper.Surface Finset
open scoped Topology Classical BigOperators
namespace AlternatingHeight.Point
open Heat Contour Moves Embed SmoothGrid MassLaw

variable {n k r A : ℕ} {p : Lattice} {C c : ℝ} {W : ASM n}

def activity (z : Plane) := four.activity z

theorem activity_pos {z : Plane} (hz : z ∈ liquid) : 0 < activity z := by
  have h := liquid_regular hz
  obtain ⟨ρ,b,D,hρ,hb,hs⟩ := four.level_bounds h
  exact hb.trans_le (ge_of_tendsto (four.level_tendsto h)
    ((eventually_gt_atTop 0).mono fun k hk => (hs z h (by simpa using hρ) _ hk).1))

theorem read_tail (hk : 0 < k) (hn : k ≤ n) (s : States W) (p : Lattice) :
    |four.read n s p - four.read k s p| ≤
      (four.top / (k:ℝ)) * ∑ e ∈ Edge.through s p, (#e.support:ℝ) := by
  rw [abs_of_nonneg (sub_nonneg.mpr (four.read_mono hn s p)),Rule.read,Rule.read,
    ← sum_sub_distrib,mul_sum]
  have ht := four.top_pos
  refine sum_le_sum (fun e _ => ?_)
  by_cases h : e.lo = s
  · by_cases he : #e.support ≤ k
    · rw [ite_eq_left ⟨h,e.support_bound⟩,ite_eq_left ⟨h,he⟩,sub_self]
      positivity
    rw [ite_eq_left ⟨h,e.support_bound⟩,ite_eq_right (fun hy => he hy.2),sub_zero]
    have ht' : (k:ℝ) ≤ #e.support := by exact_mod_cast le_of_not_ge he
    exact (four.le_top e).trans ((div_mul_cancel₀ four.top (by positivity :
      (k:ℝ) ≠ 0)).symm.le.trans (mul_le_mul_of_nonneg_left ht' (by positivity)))
  simp only [h,false_and,ite_false,sub_self]
  positivity

theorem intensity_tail (hk : 0 < k) (hn : k ≤ n)
    (hf : ∀ y ∈ Sweep.square p r, Fits n (2*k) (lowerCorner y k))
    (ht : ∀ y ∈ Sweep.square p r, Edge.RunTail (sites n) W y A C c) :
    (𝔼 s : States W, |intensity p r s - window (four.tile k) p r s.val|) ≤
      four.top * (8 * Edge.budgetCost A 3 C c) / k := by
  simp only [intensity_eq,window,← expect_sub_distrib]
  apply (expect_le_expect (fun _ _ => abs_expect_le ..)).trans
  rw [expect_comm]
  apply expect_le (square_ne _ _)
  intro y hy
  simp_rw [← four.read_tile hk _ (hf y hy)]
  apply (expect_le_expect (fun s _ => read_tail hk hn s y)).trans
  rw [← mul_expect]
  have hv := four.top_pos
  apply (mul_le_mul_of_nonneg_left (show (𝔼 s : States W,
    ∑ e ∈ Edge.through s y, (#e.support:ℝ)) ≤ 8 * Edge.budgetCost A 3 C c by
      simpa using (ht y hy).through_moment 1 1) (by positivity : 0 ≤ four.top / (k:ℝ))).trans_eq
  ring

theorem local_activity {z : Plane} {x : ℕ → Plane} (hz : z ∈ liquid)
    (hx : Tendsto x atTop (𝓝 z)) (W : Background) :
    LocalMass W (location x) (activity z) := by
  obtain ⟨A,C,c,_,_,_,h⟩ := block_runs hz hx
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have he' : 0 < ε / 3 := by positivity
  have hδ := tendsto_const_div_atTop_nhds_zero_nat (four.top * (8 * Edge.budgetCost A 3 C c))
  obtain ⟨k,hk,h₁,h₂⟩ := ((eventually_gt_atTop 0).and
    ((hδ.eventually_lt_const he').and
    (Metric.tendsto_nhds.mp (four.level_tendsto (liquid_regular hz)) _ he'))).exists
  rw [Real.dist_eq] at h₂
  filter_upwards [eventually_ge_atTop k,h,fits_moving hz hx k,
    (window_limit hz hx (four.tile k)).eventually_lt_const he'] with n hn hr hf hw
  let g := window (four.tile k) (location x n) (width n) (n := n)
  have hb : (𝔼 s : States (W n), |intensity (location x n) (width n) s - g s.val|) < ε/3 :=
    (intensity_tail hk hn hf (hr (W n))).trans_lt h₁
  have hc : (𝔼 s : States (W n), |g s.val - four.level k z|) < ε/3 := by
    have ha := board_integral (W n) (fun M => |g M - four.level k z|)
    rw [← ha,mean_uniform]
    exact hw
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (show 0 ≤ meanError (W n)
    (location x n) (width n) (activity z) from expect_nonneg (fun _ _ => abs_nonneg _))]
  have ht (s : States (W n)) : |intensity (location x n) (width n) s - activity z| ≤
      |intensity (location x n) (width n) s - g s.val| +
      (|g s.val - four.level k z| + |four.level k z - four.activity z|) :=
    (abs_sub_le _ (g s.val) _).trans (add_le_add_right (abs_sub_le _ _ _) _)
  apply (expect_le_expect (fun s _ => ht s)).trans_lt
  rw [expect_add_distrib,expect_add_distrib,Fintype.expect_const]
  linarith only [hb,hc,h₂]

end AlternatingHeight.Point
