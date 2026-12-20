module

public import ASMPoint.CalResponse

/-! Elementary labels of a marked sample agree with the original function
where the full descendant set can be raised. Failure of this condition
in a buffered square pays the exponential penalty. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ASM.Paper.Surface Finset
open scoped Topology Classical BigOperators
namespace AlternatingHeight.Point.Cell.Cal
open Heat Moves Heat.Descend

variable {n d : ℕ} {V : ASM n} {p v : Lattice}
  {q : Labels V} {B C : ℝ} {f : Plane → ℝ}

theorem single_value {e : Rises V} (he : Single e.lo e.hi p) (f : Plane → ℝ) :
    value V f e = site f n p := by
  rw [value,Edge.sampled,(Edge.bulk_four V).avg_eq,SpatialBoard.single_iff.mp he]
  simp [site]

def readFee (q : Labels V) (f : Plane → ℝ) (p : Lattice) (d : ℕ) (x : States V) :=
  (label q x p - site f n p)^2 / weight d x.val p

theorem readFee_le (hp : p ∈ Moves.box n) (hb : Sweep.square p d ⊆ sites n)
    (hf : ∀ x, |f x| ≤ B) (q : Labels V) (x : States V) :
    readFee q f p (d+1) x ≤ toll (q - value V f) p (d+1) x + B^2 / Descend.penalty (d+1) := by
  unfold readFee toll
  by_cases h : Good x p
  · obtain ⟨e,he⟩ := h.exists_mark
    rw [he.label_eq,he.label_eq,Pi.sub_apply,single_value he.single]
    exact le_add_of_nonneg_right (div_nonneg (sq_nonneg _) (penalty_pos _).le)
  have hbad : ¬ Descend.all x.val p ⊆ Sweep.square p d :=
    fun hh => h ⟨hp,hh.trans hb,hh.trans hb⟩
  have hw := penalty_le hp (Nat.lt_succ_self d) hbad
  refine le_trans ?_ (le_add_of_nonneg_left
    (div_nonneg (sq_nonneg _) (one_pos.trans_le (weight_one ..)).le))
  rw [label,dite_eq_right h,zero_sub,neg_sq]
  exact div_le_div₀ (sq_nonneg _) (sq_le_sq.mpr ((hf _).trans (le_abs_self _))) (penalty_pos _) hw

def allowance (q : Labels V) (p : Lattice) (d : ℕ) (B : ℝ) :=
  2^17 * budget q p / Fintype.card (States V) + 5*B^2 / Descend.penalty d

theorem readFee_mean (h : Interior V v (d+1) C) (hp : p ∈ Sweep.square v (d+1))
    (hB : 0 ≤ B) (hf : ∀ x, |f x| ≤ B) (hq : ∀ e, |q e| ≤ B) :
    (𝔼 x, readFee q f p (d+1) x) ≤ allowance (q - value V f) p (d+1) B := by
  have hp' := Moves.subset (h.local_site hp)
  apply (expect_le_expect (fun x _ => readFee_le hp' (h.subbuffer hp) hf q x)).trans
  have h₁ (e) : |(q - value V f) e| ≤ 2*B := by
    rw [two_mul]
    exact (abs_sub ..).trans (add_le_add (hq e) ((Edge.bulk_four V).sample_abs hf e))
  rw [expect_add_distrib,Fintype.expect_const,Fintype.expect_eq_sum_div_card]
  apply (add_le_add (div_le_div_of_nonneg_right (toll_total (q - value V f) hp'
    (by positivity : 0 ≤ 2*B) h₁ d) (by positivity)) le_rfl).trans_eq
  rw [add_div,mul_div_cancel_left₀ _ (by positivity : (Fintype.card (States V):ℝ) ≠ 0)]
  unfold allowance
  ring

theorem mean_error (h : Interior V v d C) (hp : p ∈ Sweep.square v d)
    (hB : 0 ≤ B) (hf : ∀ x, |f x| ≤ B) (hq : ∀ e, |q e| ≤ B) :
    (u q p - site f n p)^2 ≤
      allowance (q - value V f) p d B * Real.sqrt (1+3*C) := by
  obtain _|d := d
  · exact absurd h.positive (lt_irrefl _)
  have hm := (h.runs p hp).weight_second h.constant.le
  have he := weighted_schwarz (fun x : States V => one_pos.trans_le (weight_one (d+1) x.val p))
    hm (fun x => label q x p - site f n p) (fun _ => 1)
  simp only [one_mul,one_pow,expect_sub_distrib,Fintype.expect_const] at he
  exact he.trans (mul_le_mul_of_nonneg_right (readFee_mean h hp hB hf hq) (Real.sqrt_nonneg _))

end AlternatingHeight.Point.Cell.Cal
