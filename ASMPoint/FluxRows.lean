module

public import ASMPoint.Constitutive
public import ASMPoint.SiteLoad

/-! A weighted row bound. The polynomial loss in counting rises at a root is
absorbed by taking a higher moment of the straight-run estimate. -/

@[expose] public section
noncomputable section

open Filter ASM.Paper.Surface Finset
open scoped Topology Classical BigOperators
namespace AlternatingHeight.Point.Cell.Taylor
open Heat Contour Moves Green

variable {n A j : ℕ} {W : ASM n} {C c : ℝ}

theorem roots_sum (F : Labels W) :
    ∑ e, F e = ∑ p ∈ sites n, ∑ x : States W, ∑ e ∈ atRoot x p, F e := by
  have h (p) : ∑ x : States W, ∑ e ∈ atRoot x p, F e =
      ∑ e, if root e = p then F e else 0 := by
    simp only [atRoot,sum_filter]
    rw [sum_comm]
    simp only [ite_and,sum_ite_eq,mem_univ,ite_true]
  simp_rw [h]
  rw [sum_comm]
  simp only [sum_ite_eq,root_site,ite_true]

theorem root_budget (hA : 0 < A) (hC : 0 ≤ C) {S : Lattice → Prop}
    (ht : ∀ p, S p → Edge.RunTail (sites n) W p A C c)
    {F : Labels W} {M : Lattice → ℝ} (hm : ∀ p, 0 ≤ M p)
    (hf : ∀ e, F e ≤ if S (root e) then
      (Edge.budget A e.lo.val (root e):ℝ)^j * M (root e) else 0) :
    (∑ e, F e) / Fintype.card (States W) ≤
      Edge.budgetCost A (12+j) C c * ∑ p ∈ sites n, M p := by
  rw [roots_sum,sum_div,mul_sum]
  apply sum_le_sum
  intro p _
  rw [← Fintype.expect_eq_sum_div_card]
  by_cases hs : S p
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right ((ht p hs).moment (12+j)) (hm p))
    rw [expect_mul]
    apply expect_le_expect
    intro x _
    have hh (e) (he : e ∈ atRoot x p) :
        F e ≤ (Edge.budget A x.val p:ℝ)^j * M p := by
      obtain ⟨h₁,h₂⟩ := mem_atRoot.mp he
      simpa only [h₁,h₂,ite_eq_left hs] using hf e
    apply (sum_le_sum hh).trans
    rw [sum_const,nsmul_eq_mul,pow_add,mul_assoc]
    exact mul_le_mul_of_nonneg_right (roots_le hA x p)
      (mul_nonneg (by positivity) (hm p))
  apply le_trans _ (mul_nonneg (Edge.budgetCost_nonneg A (12+j) hC c) (hm p))
  apply expect_le univ_nonempty
  intro x _
  apply sum_nonpos
  intro e he
  simpa only [(mem_atRoot.mp he).2,ite_eq_right hs] using hf e

abbrev kill (e : Rises W) := (net W).kappa (rates W).z (rates W).coeff e

theorem kill_nn (e : Rises W) : 0 ≤ kill e := (Edge.bulk_four W).kill e

theorem kill_bound (e : Rises W) : kill e ≤ 32 * #e.support := by
  have h := Edge.bulk_four W
  rw [kill,(rates W).kappa_val _ _ (rates W).curl,← Rank.unitJump_eq]
  exact (mul_le_mul (h.mult e) (h.wall e) (abs_nonneg _) (by norm_num)).trans'
    (mul_le_mul_of_nonneg_left (le_abs_self _) ((net W).mult_pos e).le) |>.trans_eq (by ring)

theorem border_distance {e : Rises W} (hA : 0 < A)
    (hs : Sweep.square (root e) (n/A) ⊆ sites n) (hk : kill e ≠ 0) :
    n+1 ≤ #e.support * A := by
  apply (Nat.div_lt_iff_lt_mul hA).mp
  by_contra! hn
  apply hk
  rw [kill,(rates W).kappa_val _ _ (rates W).curl,← Rank.unitJump_eq]
  suffices Edge.Away e by rw [(Edge.bulk_four W).vanish e this,mul_zero]
  intro q hq
  have hi := Edge.small_diam (rooted e) hq
  have hx := Moves.interior.mp (hs (square_sub _ hn (hi.step (d := ex) (Or.inl rfl))))
  have hy := Moves.interior.mp (hs (square_sub _ hn (hi.step (d := ey) (Or.inr (Or.inl rfl)))))
  have hl := Moves.interior.mp (hs (square_sub _ hn (hi.step (d := -ex)
    (Or.inr (Or.inr (Or.inl rfl))))))
  have hr := Moves.interior.mp (hs (square_sub _ hn (hi.step (d := -ey)
    (Or.inr (Or.inr (Or.inr rfl))))))
  simp only [Edge.Border,Prod.fst_add,Prod.snd_add,Prod.fst_neg,Prod.snd_neg,ex,ey] at *
  omega

theorem kill_cost {D : ℕ} (hD : 0 < D) (hA : 0 < A) {e : Rises W}
    (hs : Sweep.square (root e) (n/D) ⊆ sites n) :
    kill e ≤ (Edge.budget A e.lo.val (root e):ℝ)^4 *
      (32*(D:ℝ)^3/((n:ℝ)+1)^3) := by
  by_cases hk : kill e = 0
  · rw [hk]; positivity
  have he : (#e.support : ℝ) ≤ Edge.budget A e.lo.val (root e) :=
    Nat.cast_le.mpr (Edge.length_le_budget hA
      (Edge.mem_through.mpr ⟨Or.inl rfl, rooted e⟩))
  have hb : (n:ℝ)+1 ≤ (#e.support : ℝ) * D := by
    exact_mod_cast border_distance hD hs hk
  refine (kill_bound e).trans ?_
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hb 3)
    (by positivity : 0 ≤ 32*(#e.support:ℝ))).trans ?_
  rw [mul_pow,show 32*(#e.support:ℝ)*((#e.support:ℝ)^3*(D:ℝ)^3) =
    (#e.support : ℝ)^4 * (32*(D:ℝ)^3) by ring]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) he 4) (by positivity)

end AlternatingHeight.Point.Cell.Taylor
