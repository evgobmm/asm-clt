module

public import ASMPoint.Gradient

/-! Mean square of the dual pairing on a macroscopic square, using the marked spectral gap. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ASM.Paper.Surface Finset
open scoped Topology Classical BigOperators
namespace AlternatingHeight.Point
open Heat Contour Moves Descend Real

variable {n d : ℕ} {v p : Lattice} {W : ASM n} {F : States W → ℝ}
    {q : Rises W → ℝ} {B C : ℝ}

def localBudget (q : Rises W → ℝ) (d : ℕ) (B : ℝ) (p : Lattice) :=
  2^17 * budget q p / Fintype.card (States W) + B^2 / Descend.penalty d

theorem dual_square (h : Interior W v d C) (hB : 0 ≤ B) (hb : ∀ e, |q e| ≤ B)
    (hp : p ∈ Sweep.square v d) (T : States W → ℝ) :
    (dual q T p)^2 ≤ localBudget q d B p * (factor C T)^2 := by
  obtain _|d := d
  · exact absurd h.positive (lt_irrefl _)
  have hm := (h.runs p hp).weight_second h.constant.le
  have he := weighted_schwarz (fun s : States W => one_pos.trans_le (weight_one (d+1) s.val p))
    (hm.trans (show 1 + 3*C ≤ 4 * (1 + 3*C) by linarith [h.constant]))
    (fun s => label q s p) T
  rw [factor,sq_sqrt (sqrt_nonneg _)]
  apply he.trans
  apply mul_le_mul_of_nonneg_right _ (sqrt_nonneg _)
  have hp' := Moves.subset (h.local_site hp)
  change (𝔼 s, toll q p (d+1) s) ≤ _
  rw [Fintype.expect_eq_sum_div_card]
  exact (div_le_div_of_nonneg_right (toll_total q hp' hB hb d) (by positivity)).trans_eq
    (by rw [add_div,mul_div_cancel_left₀ _ (by positivity : (Fintype.card (States W):ℝ) ≠ 0)]
        rfl)

theorem budget_bound (hn : 0 < n) (hq : Response W F q) (S : Finset Lattice) (hs : S ⊆ sites n)
    (hsmall : (n:ℝ)^2 * (4*B^2/Descend.penalty d) ≤ 1) :
    (∑ p ∈ S, localBudget q d B p) ≤ (65536 * n * sd F)^2 := by
  have h := (budget_total q S).trans hq.mass
  have hc : (#S:ℝ) ≤ (n:ℝ)^2 :=
    (Nat.cast_le.mpr (card_le_card hs)).trans (Outer.card_sites_le n)
  have hh : (#S:ℝ) * (B^2 / Descend.penalty d) ≤ 1 := by
    apply le_trans _ hsmall
    have := penalty_pos d
    gcongr
    nlinarith
  simp only [localBudget,sum_add_distrib,← sum_div,← mul_sum,sum_const,nsmul_eq_mul]
  rw [mul_pow,sd_sq,Fintype.expect_eq_sum_div_card]
  rw [← mul_div_assoc] at hh
  apply (add_le_add (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2^17)) (by positivity)) hh).trans
  have h₁ : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h₂ : 0 ≤ (n:ℝ)^2 * ((∑ s, (F s)^2)/Fintype.card (States W)) := by positivity
  simp only [div_eq_mul_inv] at h₂ ⊢
  linarith only [one_le_pow₀ h₁ (n := 2),h₂]

theorem dual_total (hn : 0 < n) (h : Interior W v d C) (hq : Response W F q) (hB : 0 ≤ B)
    (hb : ∀ e, |q e| ≤ B) (hsmall : (n:ℝ)^2 * (4*B^2/Descend.penalty d) ≤ 1)
    (T : States W → ℝ) :
    (∑ p ∈ Sweep.square v d, (dual q T p)^2) ≤ (65536 * n * sd F * factor C T)^2 := by
  apply (sum_le_sum (fun p hp => dual_square h hB hb hp T)).trans
  rw [← sum_mul,mul_pow]
  exact mul_le_mul_of_nonneg_right (budget_bound hn hq _ h.local_sites hsmall) (sq_nonneg _)

end AlternatingHeight.Point
