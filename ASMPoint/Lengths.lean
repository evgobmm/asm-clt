module

public import ASMPoint.Testing
public import ASMCLT.Heat.MassLaw

/-! Uniform moment estimates on all sites of the moving observation square.
The local intensity is the average over that square of the four-rule activity. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ASM.Paper.Surface Finset
open scoped Topology Classical BigOperators
namespace AlternatingHeight.Point
open Heat Contour Moves

variable {n r A : ℕ} {W : ASM n} {C c : ℝ} {p : Lattice}

def occupied (y : Lattice) (e : Rises W) := if y ∈ e.support then (1:ℝ) else 0

theorem crop_out (g : Rises W → ℝ) (s : States W) (p : Lattice) (r : ℕ) :
    out (fun e => g e * crop p r e) s =
      𝔼 y ∈ Sweep.square p r, out (fun e => g e * occupied y e) s := by
  unfold out
  rw [expect_sum_comm]
  apply sum_congr rfl
  intro e _
  by_cases he : e.lo = s
  · simp only [he,ite_true,← mul_expect]
    rfl
  · simp [he]

theorem site_out (y : Lattice) (g : Rises W → ℝ) (s : States W) :
    out (fun e => g e * occupied y e) s =
    ∑ e ∈ Edge.through s y, if e.lo = s then (net W).mult e * g e else 0 := by
  rw [out,Edge.through,sum_filter]
  apply sum_congr rfl
  intro e _
  by_cases he : e.lo = s <;> by_cases hy : y ∈ e.support <;> simp [he,hy,occupied]

theorem intensity_eq (p : Lattice) (r : ℕ) (s : States W) :
    intensity p r s = 𝔼 y ∈ Sweep.square p r, MassLaw.four.read n s y := by
  have h := crop_out (fun _ : Rises W => 1) s p r
  simp only [one_mul] at h
  refine h.trans (expect_congr rfl ?_)
  intro y _
  have hi := site_out y (fun _ => 1) s
  simp only [one_mul,mul_one] at hi
  rw [hi,MassLaw.Rule.read]
  apply sum_congr rfl
  intro e _
  simp only [e.support_bound,and_true,← (MassLaw.realizes_four _ _).mult e]

def traffic (p : Lattice) (s : States W) :=
  out (fun e => (net W).len e * occupied p e) s

theorem site_moment (p : Lattice) (s : States W) (i : ℕ) :
    out (fun e => (net W).len e ^ i * occupied p e) s ≤
      4 * ∑ e ∈ Edge.through s p, (#e.support:ℝ)^i := by
  rw [site_out,mul_sum]
  apply sum_le_sum
  intro e _
  rw [(Edge.bulk_four W).len]
  split
  · exact mul_le_mul_of_nonneg_right ((Edge.bulk_four W).mult _) (by positivity)
  · positivity

theorem site_power (hp : Edge.RunTail (sites n) W p A C c) (i j : ℕ) :
    (𝔼 s : States W, (out (fun e => (net W).len e ^ i * occupied p e) s)^j)
      ≤ 4^j * (8^j * Edge.budgetCost A ((2+i)*j) C c) := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (hp.through_moment i j) (by positivity))
  rw [mul_expect]
  apply expect_le_expect
  intro s _
  rw [← mul_pow]
  refine pow_le_pow_left₀ ?_ (site_moment p s i) _
  rw [site_out]
  apply sum_nonneg
  intro e _
  have h₁ := (net W).mult_pos e
  have h₂ := (net W).len_pos e
  split <;> positivity

theorem crop_moment (h : ∀ y ∈ Sweep.square p r, Edge.RunTail (sites n) W y A C c) (i : ℕ) :
    rising (fun e => (net W).len e ^ i * crop p r e) ≤
      4 * (8 * Edge.budgetCost A (2+i) C c) := by
  rw [rising_expect]
  simp_rw [crop_out]
  rw [expect_comm]
  apply expect_le (square_ne _ _)
  intro y hy
  simpa only [pow_one,mul_one] using site_power (h y hy) i 1

theorem block_runs {z : Plane} {x : ℕ → Plane} (hz : z ∈ liquid)
    (hx : Tendsto x atTop (𝓝 z)) :
    ∃ A C c, 0 < A ∧ 0 < C ∧ 0 < c ∧ ∀ᶠ n in atTop, ∀ W : ASM n,
      ∀ y ∈ Sweep.square (location x n) (width n), Edge.RunTail (sites n) W y A C c := by
  obtain ⟨ρ,hρ,A,C,c,hA,hC,hc,h⟩ := (SmoothGrid.liquid_regular hz).runs
  refine ⟨A,C,c,hA,hC,hc,?_⟩
  filter_upwards [block_in (Metric.ball_mem_nhds z hρ) hx width_sublinear,h] with n hn hr
  exact fun W y hy => hr _ (hn y hy) W

theorem length_bound {z : Plane} {x : ℕ → Plane} (hz : z ∈ liquid)
    (hx : Tendsto x atTop (𝓝 z)) (i : ℕ) :
    ∃ B > (0:ℝ), ∀ᶠ n in atTop, ∀ W : ASM n, rising (fun e =>
      (net W).len e ^ i * crop (location x n) (width n) e) ≤ B := by
  obtain ⟨A,C,c,_,_,_,h⟩ := block_runs hz hx
  exact ⟨_,lt_of_lt_of_le one_pos (le_max_left _ _),h.mono fun n hn W =>
    (crop_moment (hn W) i).trans (le_max_right 1 _)⟩

end AlternatingHeight.Point
