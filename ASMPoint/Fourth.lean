module

public import ASMPoint.Activity

/-! The fourth-moment assertion of (13.3). We use a bounded eighth moment
to upgrade the local law in mean to the one needed for the gradient estimate. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ASM.Paper.Surface Finset
open scoped Topology Classical BigOperators
namespace AlternatingHeight.Point
open Heat Contour Moves

section
variable {ι : Type} [Fintype ι]

theorem schwarz (g a b : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (h : ∀ i, g i ^ 2 ≤ a i * b i) :
    (𝔼 i, g i)^2 ≤ (𝔼 i, a i) * 𝔼 i, b i := by
  simp only [Fintype.expect_eq_sum_div_card,div_pow,div_mul_div_comm,sq (↑(Fintype.card ι):ℝ)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun i _ => ha i) (fun i _ => hb i) (fun i _ => h i)

theorem eighth_sub (x y : ℝ) : (x-y)^8 ≤ 256*(x^8+y^8) := by
  have he (a : ℝ) : |a|^8 = a^8 := by rw [show 8 = 2 * 4 by decide,pow_mul,sq_abs,pow_mul]
  have h : |x-y| ≤ 2*max |x| |y| :=
    (abs_sub _ _).trans ((add_le_add (le_max_left ..) (le_max_right ..)).trans_eq (two_mul _).symm)
  rw [← he (x-y)]
  apply (pow_le_pow_left₀ (abs_nonneg _) h 8).trans
  rw [mul_pow]
  norm_num
  rcases max_choice |x| |y| with h | h <;> rw [h,he] <;> linarith [show 0 ≤ x^8 by positivity,
    show 0 ≤ y^8 by positivity]

theorem moment_upgrade [Nonempty ι] (g : ι → ℝ) {m D : ℝ} (hg : (𝔼 i, (g i)^8) ≤ D) :
    (𝔼 i, (g i - m)^4) ≤
      Real.sqrt ((𝔼 i, |g i - m|) * (1 + 256*(D+m^8))) := by
  have h (x : ℝ) : (x^4)^2 ≤ |x| * (1 + 256*((x+m)^8+m^8)) := by
    have he : |x|^8 = x^8 := by rw [show 8 = 2 * 4 by decide,pow_mul,sq_abs,pow_mul]
    rw [← pow_mul,show 4*2=8 by decide,← he,pow_succ' _ 7]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    rcases le_total |x| 1 with h | h
    · exact (pow_le_one₀ (abs_nonneg _) h).trans (le_add_of_nonneg_right (by positivity))
    apply (pow_le_pow_right₀ h (show 7 ≤ 8 by decide)).trans
    rw [he]
    exact (by simpa only [add_sub_cancel_right] using eighth_sub (x+m) m :
      x^8 ≤ 256*((x+m)^8+m^8)).trans (le_add_of_nonneg_left zero_le_one)
  apply Real.le_sqrt_of_sq_le
  apply (schwarz (fun i => (g i - m)^4) (fun i => |g i - m|)
    (fun i => 1+256*((g i)^8+m^8)) (fun _ => abs_nonneg _)
    (fun _ => by positivity) (fun i => by simpa only [sub_add_cancel] using h (g i-m))).trans
  apply mul_le_mul_of_nonneg_left _ (expect_nonneg fun _ _ => abs_nonneg _)
  rw [expect_add_distrib,Fintype.expect_const,← mul_expect,expect_add_distrib,Fintype.expect_const]
  gcongr

end

variable {n A r : ℕ} {W : ASM n} {p : Lattice} {C c : ℝ}

theorem eighth_average {ι : Type} (s : Finset ι) (h : s.Nonempty) (g : ι → ℝ) :
    (𝔼 i ∈ s, g i)^8 ≤ 𝔼 i ∈ s, (g i)^8 := by
  have hs := square_expect h g
  have ht := square_expect h (fun i => (g i)^2)
  have hu := square_expect h (fun i => ((g i)^2)^2)
  simp only [show 8 = 2*2*2 by decide,pow_mul]
  exact (pow_le_pow_left₀ (sq_nonneg _) ((pow_le_pow_left₀ (sq_nonneg _) hs 2).trans ht) 2).trans hu

theorem intensity_power (h : ∀ y ∈ Sweep.square p r, Edge.RunTail (sites n) W y A C c) :
    (𝔼 s : States W, (intensity p r s)^8) ≤ 4^8 * (8^8 * Edge.budgetCost A 16 C c) := by
  have he (s : States W) : intensity p r s = 𝔼 y ∈ Sweep.square p r, out (occupied y) s := by
    simpa only [intensity,one_mul] using crop_out (fun _ : Rises W => 1) s p r
  simp_rw [he]
  refine (expect_le_expect (fun s _ => eighth_average _ (square_ne _ _) _)).trans ?_
  rw [expect_comm]
  apply expect_le (square_ne _ _)
  intro y hy
  simpa only [pow_zero,one_mul] using site_power (h y hy) 0 8

theorem local_fourth {z : Plane} {x : ℕ → Plane} (hz : z ∈ liquid)
    (hx : Tendsto x atTop (𝓝 z)) (W : Background) :
    Tendsto (fun n => 𝔼 s : States (W n),
      (intensity (location x n) (width n) s - activity z)^4) atTop (𝓝 0) := by
  obtain ⟨A,C,c,_,_,_,h⟩ := block_runs hz hx
  have hm := local_activity hz hx W
  unfold LocalMass at hm
  let D : ℝ := 4^8 * (8^8 * Edge.budgetCost A 16 C c)
  have ht := (hm.mul_const (1 + 256*(D+(activity z)^8))).sqrt
  rw [zero_mul,Real.sqrt_zero] at ht
  refine squeeze_zero' (Eventually.of_forall fun n => expect_nonneg (fun _ _ => by positivity)) ?_ ht
  filter_upwards [h] with n hn
  exact moment_upgrade _ (intensity_power (hn (W n)))

end AlternatingHeight.Point
