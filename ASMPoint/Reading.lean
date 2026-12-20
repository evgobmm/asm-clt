module

public import ASMPoint.Marks

/-! We compare each rise containing y directly with the elementary rise at y.
Every power of the rise length used in the comparison has a uniform moment. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ASM.Paper.Surface Finset
open scoped Topology Classical BigOperators
namespace AlternatingHeight.Point
open Heat Contour Moves Descend

variable {n r A : ℕ} {W : ASM n} {p : Lattice} {C c : ℝ}

def countAt (p : Lattice) (s : States W) := out (occupied p) s

def spot (p : Lattice) (q : Rises W → ℝ) := rising (fun e => q e * occupied p e)

def readAt (q : Rises W → ℝ) (p : Lattice) :=
  𝔼 s : States W, countAt p s * label q s p

theorem count_expect (p : Lattice) (r : ℕ) (s : States W) :
    intensity p r s = 𝔼 y ∈ Sweep.square p r, countAt y s := by
  simpa only [one_mul,countAt,intensity] using crop_out (fun _ : Rises W => 1) s p r

theorem count_power (h : Edge.RunTail (sites n) W p A C c) :
    (𝔼 s : States W, (countAt p s)^4) ≤ 4^4 * (8^4 * Edge.budgetCost A 8 C c) := by
  simpa only [countAt,pow_zero,one_mul,show (2+0)*4 = 8 by decide] using site_power h 0 4

theorem rising_block (q : Rises W → ℝ) (p : Lattice) (r : ℕ) :
    rising (fun e => crop p r e * q e) = 𝔼 y ∈ Sweep.square p r, spot y q := by
  simp only [spot,rising_expect]
  rw [expect_comm]
  simp_rw [mul_comm (crop p r _) _, crop_out]

theorem spot_sum (p : Lattice) (q : Rises W → ℝ) :
    spot p q = (∑ e : Rises W with p ∈ e.support, (net W).mult e * q e) /
      Fintype.card (States W) := by
  unfold spot rising
  simp only [occupied, sum_filter, mul_ite, mul_one,mul_zero]

theorem read_sum (p : Lattice) (q : Rises W → ℝ) :
    readAt q p = spot p (fun e => label q e.lo p) := by
  unfold readAt countAt
  rw [← rising_mul (occupied p) (fun s => label q s p)]
  simp only [spot,mul_comm (occupied p _)]

theorem fifth_at (h : Edge.RunTail (sites n) W p A C c) :
    spot p (fun e => (net W).len e ^ 5) ≤ 4 * (8 * Edge.budgetCost A 7 C c) := by
  rw [spot,rising_expect]
  simpa only [pow_one,mul_one] using site_power h 5 1

def unitCost (A : ℕ) (C c : ℝ) := 128 * (4 * (8 * Edge.budgetCost A 7 C c))

theorem reading_error (h : Edge.RunTail (sites n) W p A C c)
    {q : Rises W → ℝ} {F : States W → ℝ} (hq : Response W F q) :
    |spot p q - readAt q p| ≤ Real.sqrt (unitCost A C c * 𝔼 s, (F s)^2) := by
  let Z : ℝ := Fintype.card (States W)
  have hZ : 0 < Z := by unfold Z; positivity
  let S := (univ : Finset (Rises W)).filter (fun e => p ∈ e.support)
  let a (e : Rises W) := (net W).mass e * (q e - label q e.lo p)^2 / (#e.support:ℝ)^6
  let b (e : Rises W) := (net W).mult e * (net W).len e ^ 5
  let d (e : Rises W) := (net W).mult e * q e - (net W).mult e * label q e.lo p
  have ha (e : Rises W) : 0 ≤ a e := div_nonneg (mul_nonneg
    ((net W).mass_pos _).le (sq_nonneg _)) (by positivity)
  have hb (e : Rises W) : 0 ≤ b e := mul_nonneg ((net W).mult_pos _).le
    (pow_nonneg ((net W).len_pos _).le _)
  have hd (e : Rises W) : d e ^ 2 ≤ a e * b e := by
    unfold a b d
    rw [Network.mass,← (Edge.bulk_four W).len]
    have hl := (net W).len_pos e
    exact le_of_eq (by field_simp)
  have h₁ : (∑ e ∈ S, a e) / Z ≤ 128 * (𝔼 s, (F s)^2) := by
    rw [Fintype.expect_eq_sum_div_card,← mul_div_assoc,← hq.energy]
    exact div_le_div_of_nonneg_right (all_marks q p (by
      rw [hq.energy]; exact sum_nonneg (fun _ _ => sq_nonneg _))) hZ.le
  have h₂ : (∑ e ∈ S, b e) / Z ≤ 4 * (8 * Edge.budgetCost A 7 C c) := by
    have hi := fifth_at h
    rw [spot_sum] at hi
    exact hi
  have h₃ : (∑ e ∈ S, d e)^2 ≤ (∑ e ∈ S, a e)*(∑ e ∈ S, b e) :=
    sum_sq_le_sum_mul_sum_of_sq_le_mul S (fun e _ => ha e) (fun e _ => hb e) (fun e _ => hd e)
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs,read_sum,spot_sum,spot_sum,← sub_div,← sum_sub_distrib]
  change ((∑ e ∈ S, d e) / Z)^2 ≤ _
  rw [div_pow,sq Z]
  apply (div_le_div_of_nonneg_right h₃ (by positivity)).trans
  rw [← div_mul_div_comm]
  exact (mul_le_mul h₁ h₂ (div_nonneg (sum_nonneg (fun e _ => hb e)) hZ.le)
    (mul_nonneg (by norm_num) (expect_nonneg fun _ _ => sq_nonneg _))).trans_eq
      (by unfold unitCost; ring)

theorem block_reading (p : Lattice) {q : Rises W → ℝ} {F : States W → ℝ}
    (hq : Response W F q) (hr : ∀ y ∈ Sweep.square p r, Edge.RunTail (sites n) W y A C c) :
    |rising (fun e => crop p r e * q e) - 𝔼 y ∈ Sweep.square p r, readAt q y| ≤
      Real.sqrt (unitCost A C c * 𝔼 s, (F s)^2) := by
  rw [rising_block,← expect_sub_distrib]
  exact (abs_expect_le ..).trans (expect_le (square_ne _ _) fun y hy => reading_error (hr _ hy) hq)

end AlternatingHeight.Point
