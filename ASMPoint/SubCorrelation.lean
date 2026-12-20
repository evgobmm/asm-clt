module

public import ASMPoint.SubMoment

/-! Limits of weighted spatial label differences. Small changes of the sampling weight vanish against each bounded test. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ASM.Paper.Surface Finset
open scoped Topology Classical BigOperators
namespace AlternatingHeight.Point.Cell.Sublinear
open Heat Contour Moves Embed SmoothGrid Green

open Medium Real

variable {W : Background} {ω : Ultrafilter ℕ} {z : Plane}
  {a : Weights} {Q : Field W} {F G : Obs W} {A B C : ℝ}

theorem mean_bound (hf : Bound F A) (n : ℕ) (p : Lattice) :
    |𝔼 x, F n (p,x)| ≤ A :=
  (abs_expect_le ..).trans (expect_le univ_nonempty fun _ _ => hf _ _)

theorem readout_bound (hf : Bound F A) (h : Cap (a n) B) :
    |readout a F n| ≤ B*A := by
  apply (abs_sum_le_sum_abs ..).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (h (sites n)) hf.nonneg)
  rw [sum_mul]
  apply sum_le_sum
  intro p _
  rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
  exact mul_le_mul_of_nonneg_left (mean_bound hf ..) (sq_nonneg _)

theorem asymptotic_moment (hω : (ω : Filter ℕ) ≤ atTop) (hz : z ∈ liquid)
    (hq : Modest ω Q) (ha : Stable a) (hf : Focus z a) (t : Lattice) :
    ∃ K ≥ (0:ℝ), ∀ᶠ n in (ω : Filter ℕ), ∀ F A, Bound F A →
      correlate a Q t F n ^ 2 ≤ K * A * √(readout a (fun n X => F n X ^ 2) n) := by
  obtain ⟨A,hA,C,hC,hi⟩ := interior (x:=fun _ => z) hz tendsto_const_nhds
  obtain ⟨j,H,hH,he⟩ := hq.density hω A hA
  obtain ⟨B,hB,hb⟩ := ha
  refine ⟨_,clusterNorm_nn hH.le B C (rad t),?_⟩
  filter_upwards [he,hi.filter_mono hω,hb.filter_mono hω,
    (focus_square hf hA (rad t)).filter_mono hω] with n hen hn hb hs F D hD
  exact finite_moment (hn (W n)) hs (by positivity : 0 ≤ (n:ℝ)^j)
    hen.1 hen.2 hH.le hB.le hD hb

theorem readout_tiny (h : Tiny a) (hf : Bdd F) : Tendsto (readout a F) atTop (𝓝 0) := by
  obtain ⟨A,hA⟩ := hf
  have hn := hA.nonneg
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [h (ε/(A+1)) (by positivity)] with n ht
  rw [Real.dist_eq,sub_zero]
  refine (readout_bound hA ht).trans_lt ?_
  have h₀ : 0 < A+1 := by positivity
  exact (mul_lt_mul_of_pos_left (lt_add_one A) (by positivity : 0 < ε/(A+1))).trans_eq
    (div_mul_cancel₀ _ h₀.ne')

theorem correlate_tiny (hω : (ω : Filter ℕ) ≤ atTop) (hz : z ∈ liquid)
    (hq : Modest ω Q) (ha : Tiny a) (hc : Focus z a) (t : Lattice) (hf : Bdd F) :
    Tendsto (correlate a Q t F) (ω : Filter ℕ) (𝓝 0) := by
  obtain ⟨K,_,hk⟩ := asymptotic_moment hω hz hq ha.stable hc t
  obtain ⟨A,hA⟩ := hf
  have ht := (readout_tiny ha (hA.pow 2).bdd).mono_left hω
  have hu := ht.sqrt.const_mul (K*A)
  rw [sqrt_zero,mul_zero] at hu
  exact zero_of_sq_le hu (hk.mono fun _ h => h F A hA)

def responseLimit (ω : Ultrafilter ℕ) (a : Weights) (Q : Field W)
    (t : Lattice) (F : Obs W) := limUnder (ω : Filter ℕ) (correlate a Q t F)

theorem correlate_limit (hω : (ω : Filter ℕ) ≤ atTop)
    (hq : Modest ω Q) (ha : Weight z a) (t : Lattice) (hf : Bdd F) :
    Tendsto (correlate a Q t F) (ω : Filter ℕ) (𝓝 (responseLimit ω a Q t F)) := by
  obtain ⟨K,hK,hk⟩ := asymptotic_moment hω ha.wet hq ha.stable ha.focus t
  obtain ⟨B,_,hb⟩ := ha.stable
  obtain ⟨A,hA⟩ := hf
  have := hA.nonneg
  let M := √(K*A*√(B*A^2))
  apply bounded_ultralimit (a:=-M) (b:=M)
  filter_upwards [hk,hb.filter_mono hω] with n hn hu
  have ht := readout_bound (hA.pow 2) hu
  apply abs_le.mp
  apply le_sqrt_of_sq_le
  rw [sq_abs]
  exact (hn F A hA).trans (mul_le_mul_of_nonneg_left
    (sqrt_le_sqrt ((le_abs_self _).trans ht)) (by positivity))

end AlternatingHeight.Point.Cell.Sublinear
