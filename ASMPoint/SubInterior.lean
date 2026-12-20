module

public import ASMPoint.SubDensity

/-! Every fixed neighborhood of the support of a shrinking weight eventually lies in the buffered square where spatial energy is controlled. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ASM.Paper.Surface Finset
open scoped Topology Classical BigOperators
namespace AlternatingHeight.Point.Cell.Sublinear
open Heat Contour Moves Embed SmoothGrid Green

open Medium Real

variable {n A r d : ℕ} {p q v t : Lattice} {z : Plane} {a : Weights}

theorem square_of_dist (hn : 0 < n)
    (h : dist (meshPoint n p) (meshPoint n q) ≤ (r:ℝ) / n) :
    p ∈ Sweep.square q r := by
  simp only [meshPoint, Prod.dist_eq, Real.dist_eq, ← sub_div, abs_div, Nat.abs_cast,
    max_le_iff,div_le_div_iff_of_pos_right (by positivity : 0 < (n:ℝ))] at h
  exact Sweep.mem_square.mpr (by exact_mod_cast h)

theorem focus_square (h : Focus z a) (ha : 0 < A) (r : ℕ) :
    ∀ᶠ n in atTop, ∀ p, a n p ≠ 0 →
      Sweep.square p r ⊆ Sweep.square (base n z) (n/A) := by
  let δ := 1 / (2*(A:ℝ))
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨V,hV,he⟩ := neighborhood_add (Metric.ball_mem_nhds z (half_pos hδ)) r
  have hb := base_tendsto (x:=fun _ => z) tendsto_const_nhds
  filter_upwards [eventually_ge_atTop A,h V hV,he,Metric.tendsto_nhds.mp hb _ (half_pos hδ)]
    with n hn hs hu hd p hp q hq
  apply square_of_dist (ha.trans_le hn)
  have ht := Metric.mem_ball.mp (hu p (hs p hp) q hq)
  rw [dist_comm] at hd
  apply (dist_triangle _ z _).trans
  apply ((add_le_add ht.le hd.le).trans_eq (add_halves δ)).trans
  rw [show δ = 1 / (2*(A:ℝ)) from rfl,div_le_div_iff₀ (by positivity)
    (by exact_mod_cast ha.trans_le hn),one_mul]
  exact_mod_cast twice_radius ha hn

theorem translated_focus (h : Focus z a) (t : Lattice) :
    Focus z (fun n p => a n (p+t)) := by
  intro U hU
  obtain ⟨V,hV,he⟩ := neighborhood_add hU (rad t)
  filter_upwards [h V hV,he] with n hn hh p hp
  exact hh (p+t) (hn (p+t) hp) p (by simp [radius])

theorem difference_focus (h : Focus z a) (t : Lattice) :
    Focus z (fun n p => a n (p+t) - a n p) := by
  intro V hV
  filter_upwards [h V hV,translated_focus h t V hV] with n hn ht p hp
  by_cases ha : a n p = 0
  · exact ht p (by simpa [ha] using hp)
  exact hn p ha

def energyAt (b : Lattice → ℝ) (r : ℕ) (p : Lattice) :=
  ∑ y ∈ Sweep.square p r, (b y)^2

theorem energyAt_nn (b : Lattice → ℝ) (r : ℕ) (p : Lattice) :
    0 ≤ energyAt b r p := sum_nonneg fun _ _ => sq_nonneg _

theorem energyAt_sum {b : Lattice → ℝ} {S : Finset Lattice} {C : ℝ}
    (hs : ∀ p ∈ S, Sweep.square p r ⊆ sites n)
    (h : ∑ y ∈ sites n, (b y)^2 ≤ C) :
    ∑ p ∈ S, energyAt b r p ≤ #(Sweep.square 0 r) * C := by
  have he (p : Lattice) : energyAt b r p = ∑ t ∈ Sweep.square 0 r, (b (p+t))^2 := by
    have hi : (Sweep.square 0 r).image (fun t => p+t) = Sweep.square p r := by
      ext y
      rw [mem_image,radius]
      constructor
      · rintro ⟨t,ht,rfl⟩
        simpa only [radius,sub_zero,add_sub_cancel_left] using ht
      intro hy
      exact ⟨y-p,by simpa only [radius,sub_zero] using hy,by abel⟩
    rw [energyAt,← hi,sum_image (add_right_injective p).injOn]
  simp only [he]
  rw [sum_comm,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro t ht
  exact translated_sum (fun p hp => hs p hp (by simpa [Sweep.mem_square] using ht)) h

variable {W : ASM n} {Q : Rises W → ℝ} {C H : ℝ}

def multiplier (r : ℕ) := (4 * √(2*(r:ℝ)+1))^2

theorem multiplier_nn (r : ℕ) : 0 ≤ multiplier r := sq_nonneg _

theorem segment (h : Interior W v d C) (hH : 0 ≤ H) (hb : ∀ e, |Q e| ≤ H)
    (hp : Sweep.square p (rad t) ⊆ Sweep.square v d) (T : States W → ℝ) :
    (dual Q T (p+t) - dual Q T p)^2 ≤
       energyAt (density Q d H) (rad t) p * (multiplier (rad t) * (factor C T)^2) := by
  have hc : Controlled (dual Q T) (fun y => factor C T * density Q d H y)
      (Sweep.square v d) := by
    refine ⟨fun y => mul_nonneg (factor_nonneg ..) (density_nonneg ..),?_⟩
    intro y hy z hz hd
    rw [← mul_add]
    exact paired_step h hH hb hy hz hd T
  have hu := (hc.restrict hp).near (Finset.Subset.refl _)
    (show p+t ∈ Sweep.square p (rad t) by rw [radius,add_sub_cancel_left]) (square_center ..)
  rw [← sq_abs]
  apply (pow_le_pow_left₀ (abs_nonneg _) hu 2).trans_eq
  rw [mul_pow _ (√_),sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]
  simp only [mul_pow (factor C T),← mul_sum,energyAt,multiplier]
  ring

end AlternatingHeight.Point.Cell.Sublinear
