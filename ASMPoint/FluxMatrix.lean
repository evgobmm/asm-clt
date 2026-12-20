module

public import ASMPoint.FluxCurl
public import ASMPoint.Constitutive

/-! The weighted mean increments of the two Green probes form a symmetric
matrix in the limit. Their bounds use only the local deterministic energy. -/

@[expose] public section
noncomputable section

open Filter ASM.Paper.Surface Finset
open scoped Topology Classical BigOperators
namespace AlternatingHeight.Point.Cell
open Heat Contour Moves Green

variable {ω : Ultrafilter ℕ} {B : Background} {z : Plane} {v : Centers}
    {x : ℕ → Plane} {Q : Field B} {X : ℝ} {s t : Lattice} {n : ℕ}

def logWeight (M : Matrix2) (v : Centers) (t : Lattice) : Weights :=
  fun n => M.beta n (v n) t

theorem log_window (hx : Tendsto x atTop (𝓝 z)) {U : Set Plane} (hU : U ∈ 𝓝 z) :
    ∀ᶠ n in atTop, ∀ p ∈ Green.box n (location x n), meshPoint n p ∈ U := by
  have he : Tendsto (fun n => (↑(2*Green.outer n):ℝ)/n) atTop (𝓝 0) := by
    simpa only [Nat.cast_mul,Nat.cast_ofNat,mul_zero,mul_div_assoc] using
      outer_sublinear.const_mul 2
  exact block_in hU hx he

theorem log_focus (hx : Tendsto x atTop (𝓝 z)) (M : Matrix2) :
    Medium.Focus z (fun n => M.potential n (location x n)) := by
  intro U hU
  filter_upwards [log_window hx hU] with n hn p hp
  exact hn p (radius.mpr
    (le_of_not_gt fun h => hp (potential_support M n (location x n) p h)))

theorem box_in_sites (hz : z ∈ liquid) (hx : Tendsto x atTop (𝓝 z)) :
    ∀ᶠ n in atTop, Green.box n (location x n) ⊆ sites n := by
  filter_upwards [eventually_gt_atTop 0,log_window hx (open_liquid.mem_nhds hz)]
    with n hn hh p hp
  exact mesh_open_site hn (hh p hp).1

theorem log_slope (M : Matrix2) (Q : Field B) (s t : Lattice)
    (hs : Green.box n (v n) ⊆ sites n) :
    slope (logWeight M v s) Q t n =
      ∑ p ∈ Green.box n (v n), M.beta n (v n) s p * inc t (u (Q n)) p := by
  symm
  apply sum_subset hs
  intro p _ hp
  rw [M.beta_support n (v n) s p (lt_of_not_ge (mt radius.mpr hp)),zero_mul]

theorem slope_limit (hω : (ω : Filter ℕ) ≤ atTop)
    (hs : ∀ᶠ n in atTop, Green.box n (v n) ⊆ sites n)
    (he : ∀ᶠ n in atTop, LocalEnergy n (v n) (u (Q n)) X)
    (M : Matrix2) (hi : UnitDir s) (hj : UnitDir t) :
    ∃ r : ℝ, Tendsto (slope (logWeight M v s) Q t) (ω : Filter ℕ) (𝓝 r) := by
  obtain ⟨K,hK,hk⟩ := M.beta_stable v hi
  let D := Real.sqrt K * (2*X)
  have hh : ∀ᶠ n in atTop, slope (logWeight M v s) Q t n ∈ Set.Icc (-D) D := by
    filter_upwards [hs,he,hk] with n hn hl ht
    rw [log_slope M Q s t hn]
    exact abs_le.mp (product_sum _ _ _ (Real.sqrt_nonneg _) (mul_nonneg (by norm_num) hl.nn)
      (by rw [Real.sq_sqrt hK.le]; exact ht _) (hl.difference hj))
  obtain ⟨r,_,hr⟩ := isCompact_Icc.ultrafilter_le_nhds'
    (ω.map (slope (logWeight M v s) Q t))
    (show Set.Icc (-D) D ∈ ω.map (slope (logWeight M v s) Q t) from hh.filter_mono hω)
  exact ⟨r,hr⟩

theorem slope_symmetric (hs : ∀ᶠ n in atTop, Green.box n (v n) ⊆ sites n)
    (he : ∀ᶠ n in atTop, LocalEnergy n (v n) (u (Q n)) X) (M : Matrix2) :
    Tendsto (fun n => slope (logWeight M v ex) Q ey n - slope (logWeight M v ey) Q ex n)
      atTop (𝓝 0) := by
  apply (skew_zero M (f:=fun n => u (Q n)) he).congr'
  filter_upwards [hs] with n hn
  rw [log_slope M Q ex ey hn,log_slope M Q ey ex hn]

theorem pairing_slopes (M : Matrix2) (Q : Field B) (hs : Green.box n (v n) ⊆ sites n) :
    M.pairing n (v n) (u (Q n)) =
      M.a * slope (logWeight M v ex) Q ex n +
      M.b * slope (logWeight M v ex) Q ey n +
      M.b * slope (logWeight M v ey) Q ex n +
      M.d * slope (logWeight M v ey) Q ey n := by
  simp only [log_slope M Q _ _ hs,Matrix2.pairing,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun p _ => ?_
  unfold Matrix2.term
  ring

end AlternatingHeight.Point.Cell
