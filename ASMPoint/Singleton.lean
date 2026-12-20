module

public import ASMPoint.Penalty

/-! The value at an elementary rise can be read at the lower end of a singleton.
The cost of the many possible starting boards is controlled by the same run weight
as the comparison of neighboring sites. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ASM.Paper.Surface Finset
open scoped Topology Classical BigOperators
namespace AlternatingHeight.Point
open Heat Contour Moves Descend

variable {n r D : ℕ} {W : ASM n} {p : Lattice}

def atLow (q : Rises W → ℝ) (p : Lattice) (x : States W) :=
  ∑ e : Rises W, if e.lo = x ∧ Single e.lo e.hi p then (q e)^2 else 0

def budget (q : Rises W → ℝ) (p : Lattice) := ∑ x, atLow q p x

def toll (q : Rises W → ℝ) (p : Lattice) (D : ℕ) (x : States W) :=
  (label q x p)^2 / weight D x.val p

variable (q : Rises W → ℝ)

theorem low_nonneg (p : Lattice) (x : States W) : 0 ≤ atLow q p x := by
  apply sum_nonneg
  intro e _
  split
  · exact sq_nonneg _
  · exact le_rfl

theorem budget_nn (p : Lattice) : 0 ≤ budget q p :=
  sum_nonneg fun _ _ => low_nonneg q _ _

theorem budget_total (S : Finset Lattice) :
    (∑ p ∈ S, budget q p) ≤ ∑ e, (net W).mass e * (q e)^2 := by
  have he (p : Lattice) : budget q p =
      ∑ e : Rises W, if Single e.lo e.hi p then (q e)^2 else 0 := by
    unfold budget atLow
    rw [sum_comm]
    refine sum_congr rfl fun e _ => ?_
    by_cases h : Single e.lo e.hi p <;> simp [h]
  simp_rw [he]
  rw [sum_comm]
  refine sum_le_sum fun e _ => ?_
  apply le_trans _ (le_mul_of_one_le_left (sq_nonneg _) (mass_one e))
  by_cases h : ∃ p ∈ S, Single e.lo e.hi p
  · obtain ⟨p,hp,hs⟩ := h
    rw [sum_eq_single_of_mem p hp, ite_eq_left hs]
    intro a _ ha
    apply ite_eq_right
    intro h'
    have hh := h'.change p (Moves.subset hs.site)
    rw [ite_eq_right ha.symm] at hh
    have := hs.at_site
    omega
  rw [sum_eq_zero (fun p hp => ite_eq_right (fun he => h ⟨p,hp,he⟩))]
  exact sq_nonneg _

theorem atLow_read (p : Lattice) (x : States W) :
    (label q x p)^2 ≤ Descend.shifted (atLow q p) x ((all x.val p).erase p) := by
  by_cases h : Good x p
  · obtain ⟨e,he⟩ := h.exists_mark
    rw [he.label_eq,show (all x.val p).erase p = strict x.val p from rfl,he.1.shift]
    have hb (f : Rises W) (_ : f ∈ univ) :
        0 ≤ if f.lo = e.lo ∧ Single f.lo f.hi p then (q f)^2 else 0 := by
      split
      · exact sq_nonneg _
      · exact le_rfl
    have hh := single_le_sum hb (mem_univ e)
    rw [ite_eq_left ⟨rfl,he.single⟩] at hh
    exact hh
  rw [label,dite_eq_right h,zero_pow (by decide : 2 ≠ 0)]
  exact shifted_nonneg (low_nonneg q p) _ _

private theorem fee (r : ℕ) : (2:ℝ)^(16*(r+1)) ≤
    Descend.penalty r * (2^16 * (1/2)^r) := by
  rw [Descend.penalty,one_div,inv_pow,← div_eq_mul_inv,← mul_div_assoc,
    le_div_iff₀ (by positivity),← pow_add,← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem toll_shell {s : Finset (States W)}
    (hp : p ∈ Moves.box n) (hr : r ≤ D)
    (hs : ∀ x ∈ s, all x.val p ⊆ Sweep.square p r)
    (hh : ∀ x ∈ s, r = 0 ∨ ¬ all x.val p ⊆ Sweep.square p (r-1)) :
    (∑ x ∈ s, toll q p D x) ≤ 2^16 * (1/2)^r * budget q p := by
  apply le_of_mul_le_mul_left _ (penalty_pos r)
  rw [mul_sum]
  have h (x) (hx : x ∈ s) :
      Descend.penalty r * toll q p D x ≤ Descend.shifted (atLow q p) x ((all x.val p).erase p) := by
    apply le_trans _ (atLow_read q p x)
    have ha : Descend.penalty r ≤ weight D x.val p := by
      cases r with
      | zero => simpa only [Descend.penalty,Nat.mul_zero,pow_zero] using weight_one D x.val p
      | succ k => exact penalty_le hp hr ((hh x hx).resolve_left (by omega))
    unfold toll
    rw [← mul_div_assoc, div_le_iff₀ (one_pos.trans_le (weight_one ..)), mul_comm]
    exact mul_le_mul_of_nonneg_left ha (sq_nonneg _)
  apply (sum_le_sum h).trans
  have h₁ := sum_by_pair hp hp (fun x hx => ⟨hs x hx,hs x hx⟩)
    (low_nonneg q p) (fun L _ => L.erase p)
  rw [← mul_assoc]
  exact h₁.trans (mul_le_mul_of_nonneg_right (fee r) (budget_nn q p))

theorem toll_sum {s : Finset (States W)} (hp : p ∈ Moves.box n) (hr : r ≤ D)
    (hs : ∀ x ∈ s, all x.val p ⊆ Sweep.square p r) :
    (∑ x ∈ s, toll q p D x) ≤ 2^16 * (2 - (1/2)^r) * budget q p := by
  induction r generalizing s with
  | zero =>
    simpa [show (2:ℝ)-1=1 by norm_num] using
      toll_shell q hp hr hs (fun _ _ => Or.inl rfl)
  | succ r ih =>
    let P (x : States W) := all x.val p ⊆ Sweep.square p r
    rw [← sum_filter_add_sum_filter_not s P]
    have hh := ih (by omega) (s := s.filter P) (fun _ hx => (mem_filter.mp hx).2)
    have hg := toll_shell q hp hr (s := s.filter fun x => ¬ P x)
      (fun x hx => hs x (mem_filter.mp hx).1) (fun x hx => Or.inr (mem_filter.mp hx).2)
    exact (add_le_add hh hg).trans_eq (by rw [pow_succ]; ring)

theorem toll_total (hp : p ∈ Moves.box n) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ e, |q e| ≤ B) (r : ℕ) :
    (∑ x, toll q p (r+1) x) ≤
      2^17 * budget q p + Fintype.card (States W) * (B^2 / Descend.penalty (r+1)) := by
  let P (x : States W) := all x.val p ⊆ Sweep.square p r
  rw [← sum_filter_add_sum_filter_not univ P]
  apply add_le_add
  · apply (toll_sum q hp (Nat.le_succ r) (fun _ hx => (mem_filter.mp hx).2)).trans
    exact mul_le_mul_of_nonneg_right (by linarith [show 0 ≤ (1/2:ℝ)^r by positivity]) (budget_nn q p)
  have hpay (x : States W) (hx : ¬P x) : toll q p (r+1) x ≤ B^2 / Descend.penalty (r+1) := by
    unfold toll
    refine div_le_div₀ (sq_nonneg _) ?_ (penalty_pos _) (penalty_le hp (Nat.lt_succ_self _) hx)
    have h₁ : |label q x p| ≤ B := by
      unfold label
      split
      · exact hb _
      · simpa using hB
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h₁ 2
  apply (sum_le_sum (fun x hx => hpay x (mem_filter.mp hx).2)).trans
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_univ _))
    (div_nonneg (sq_nonneg _) (penalty_pos _).le)

end AlternatingHeight.Point
