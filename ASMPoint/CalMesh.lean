module

public import ASMPoint.CalMean
public import ASMPoint.CalWave

/-! Sampling a physical packet. The calibration window has a fixed
macroscopic radius before diagonal selection. Its one-step enlargement
still lies within a buffered square. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ASM.Paper.Surface Finset
open scoped Topology Classical BigOperators
namespace AlternatingHeight.Point.Cell.Cal
open Heat Contour Moves Green

variable {n A : ℕ} {z : Plane} {V : Set Plane} {S : Finset Lattice} {p t : Lattice}
  {g : Lattice → ℝ} {a f : Plane → ℝ} {B : ℝ}

def Covers (S : Finset Lattice) (g : Lattice → ℝ) :=
  ∀ p, g p ≠ 0 → Sweep.square p 1 ⊆ S

theorem Covers.base (h : Covers S g) (hp : g p ≠ 0) : p ∈ S :=
  h p hp (square_center p 1)

theorem Covers.step (h : Covers S g) (hp : g p ≠ 0) (ht : UnitDir t) :
    p+t ∈ S := h p hp (by rw [radius,add_sub_cancel_left,unit_rad ht])

theorem Covers.minus (h : Covers S g) (hp : g p ≠ 0) (ht : UnitDir t) :
    p-t ∈ S := h p hp (by rw [radius,show p-t-p = -t by abel,rad_neg,unit_rad ht])

theorem Covers.delta (h : Covers S g) (ht : UnitDir t) (hp : inc t g p ≠ 0) : p ∈ S := by
  by_cases he : g p = 0
  · have hh : g (p+t) ≠ 0 := by simpa [inc,he] using hp
    simpa using h.minus hh ht
  exact h.base he

theorem Covers.mono (h : Covers S g) {T : Finset Lattice} (hs : S ⊆ T) : Covers T g :=
  fun p hp => (h p hp).trans hs

theorem Covers.wt (h : Covers S (site a n)) : Covers S (Cal.wt a n) :=
  fun p hp => h p (fun he => hp (by rw [Cal.wt,he,zero_div]))

theorem Covers.support (h : Covers S g) :
    ∀ p ∉ S, g p = 0 := fun _ hp => not_ne_iff.mp fun he => hp (h.base he)

theorem window (ha : 0 < A) (z : Plane) :
    ∃ V ∈ 𝓝 z, ∀ᶠ n in atTop, ∀ g, Effective.Test V g →
      Covers (Sweep.square (center z n) (n/A)) (site g n) := by
  let r := 1/(A:ℝ)
  have hr : 0 < r := by unfold r; positivity
  obtain ⟨V,hv,h⟩ := Medium.neighborhood_add (Metric.ball_mem_nhds z (half_pos hr)) 1
  have hz : Tendsto (fun n => meshPoint n (center z n)) atTop (𝓝 z) :=
    base_tendsto tendsto_const_nhds
  refine ⟨V,hv,?_⟩
  filter_upwards [h,eventually_gt_atTop 0,Metric.tendsto_nhds.mp hz _ (half_pos hr)]
    with n hn hn' hv' g hg p hp q hq
  have hd : dist (meshPoint n q) (meshPoint n (center z n)) ≤ r := by
    have hp' := hg.2.2 (subset_tsupport g (show g (meshPoint n p) ≠ 0 from hp))
    have hh := Metric.mem_ball.mp (hn p hp' q hq)
    rw [dist_comm] at hv'
    exact (dist_triangle _ _ _).trans ((add_le_add hh.le hv'.le).trans_eq (add_halves _))
  have ha' := SmoothGrid.square_of_near hn' hd
  rw [show r*(n:ℝ) = (n:ℝ)/A by unfold r; ring] at ha'
  have hh := (le_div_iff₀ (by positivity : 0 < (A:ℝ))).mp
    (Nat.floor_le (by positivity : 0 ≤ (n:ℝ)/A))
  apply radius.mpr
  apply (radius.mp ha').trans
  exact (Nat.le_div_iff_mul_le ha).mpr (by exact_mod_cast hh)

theorem wt_norm (ha : Effective.Test liquid a) :
    Tendsto (fun n => ∑ p ∈ sites n, wt a n p ^ 2) atTop (𝓝 (size a)) := by
  have hs := ha.mul ha.1
  have hu : liquid ⊆ openSquare := fun _ h => h.1
  have hh := Embed.quadrature hs.1.continuous hs.2.1 (hs.2.2.trans hu)
    (fun _ _ => 1) one_pos (by simp)
  rw [← tendsto_sub_nhds_zero_iff]
  simp only [wt,site,size,div_pow,← sum_div]
  simpa only [Pi.mul_apply,mul_one,sq] using hh

theorem cap_from_sum (hs : ∀ p ∉ sites n, g p = 0)
    (he : (∑ p ∈ sites n, g p^2) ≤ B) : Cap g B := by
  intro s
  rw [← sum_subset (inter_subset_left (s₁ := s) (s₂ := sites n)) (by
    intro p hp hn
    rw [hs p (fun h => hn (mem_inter.mpr ⟨hp,h⟩)),zero_pow (by decide : 2 ≠ 0)])]
  exact restricted inter_subset_right he

theorem cap_from_point (hn : 0 < n) (hs : ∀ p ∉ sites n, g p = 0)
    (he : ∀ p, |g p| ≤ B/n) : Cap g (B^2) := by
  apply cap_from_sum hs
  apply (sum_le_sum (fun p _ => show g p^2 ≤ (B/n)^2 from sq_le_sq.mpr
    ((he p).trans (le_abs_self _)))).trans
  rw [sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (Outer.card_sites_le n) (sq_nonneg _)).trans_eq (by field_simp)

end AlternatingHeight.Point.Cell.Cal
