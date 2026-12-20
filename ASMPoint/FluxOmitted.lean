module

public import ASMPoint.FluxCharges

/-! The energy of a local test on the links omitted by a finite window.
Both the window radius and the test radius are measured from the first root. -/

@[expose] public section
noncomputable section

open Filter ASM.Paper.Surface Finset
open scoped Topology Classical BigOperators
namespace AlternatingHeight.Point.Cell
open Heat Contour Moves Green

namespace Charges

variable {n k A r : ℕ} {W : ASM n} {p : Lattice} {x : States W} {e f u : Rises W}
    {B : Background} {z : Plane} {α : Fin k → Weights} {C c : ℝ}
variable {L : ℕ} {h : Lattice} {b : Labels W} {M : ℝ}

def seen (L : ℕ) (e f : Rises W) :=
  if #e.support ≤ L ∧ Inside (origin e) L f then innerLink (origin e) L e f else 0

def missed (L : ℕ) (e f : Rises W) := bond e f - seen L e f

theorem seen_mul (L : ℕ) (h : Lattice) (b : Labels W) (e f : Rises W) :
    finiteLink L h b e f = seen L e f * testDiff h b e f := by
  unfold finiteLink seen
  split <;> simp

theorem seen_nn (L : ℕ) (e f : Rises W) : 0 ≤ seen L e f :=
  ite_nonneg (inner_nonneg ..) le_rfl

theorem own (he : #e.support ≤ L) : Inside (origin e) L e :=
  starts rfl (square_center (root e) 0) (by omega)

theorem missed_nn (L : ℕ) (e f : Rises W) : 0 ≤ missed L e f := by
  apply sub_nonneg.mpr
  unfold seen
  split
  · next hh => exact inner_le (own hh.1) hh.2
  exact bond_nn ..

theorem missed_le (L : ℕ) (e f : Rises W) : missed L e f ≤ bond e f :=
  sub_le_self _ (seen_nn ..)

theorem missed_zero (he : #e.support ≤ L) (hf : Inside (origin e) L f)
    (h : innerLink (origin e) L e f = bond e f) : missed L e f = 0 :=
  by rw [missed,seen,ite_eq_left ⟨he,hf⟩,h,sub_self]

theorem near_exact (ha : 0 < A) (hb : 0 < bond e f) (hn : ¬Remote e f)
    (hs : budget A e ^ 2 ≤ (L:ℝ)) : missed L e f = 0 := by
  have ht : Edge.budget A e.lo.val (root e) ^ 2 ≤ L := by
    unfold budget at hs
    exact_mod_cast hs
  have he : Shield (origin e) L e :=
    of_budget ha (core_origin _ _) (rooted e) (square_sub _ ht)
  have hf := ((junction he hb).resolve_right hn).1
  have hl : (#e.support:ℝ) ≤ (L:ℝ) :=
    (size_le ha e).trans ((le_self_pow₀ (budget_one ha _) (by decide)).trans hs)
  exact missed_zero (Nat.cast_le.mp hl) hf (he.inner hf)

theorem test_le (ha : 0 < A) (hh : h = ex ∨ h = ey)
    (hb : ∀ g, |b g| ≤ M) (hk : 0 < bond e f) :
    |testDiff h b e f| ≤ (3+2*M) * budget A e ^ 2 := by
  have hq : |co h (root e) - co h (root f)| ≤ Taylor.span (root f-root e) := by
    rw [abs_sub_comm]
    rcases hh with rfl|rfl
    · simpa [co,ex] using Taylor.span_first (root f-root e)
    simpa [co,ey] using Taylor.span_second (root f-root e)
  have hm := (abs_sub _ _).trans (add_le_add (hb e) (hb f))
  rw [testDiff,add_mul,two_mul]
  refine (abs_add_le ..).trans (add_le_add (hq.trans (Taylor.offset_span ha hk)) ?_)
  exact hm.trans (le_mul_of_one_le_right ((abs_nonneg _).trans hm)
    (one_le_pow₀ (budget_one ha e)))

def tailRow (L : ℕ) (h : Lattice) (b : Labels W) (e f : Rises W) :=
  L * missed L e f * (testDiff h b e f)^2

def nearby (e f : Rises W) := if LocalBond.atHome e f then 0 else bond e f

theorem nearby_nn (e f : Rises W) : 0 ≤ nearby e f :=
  ite_nonneg le_rfl (bond_nn ..)

theorem nearby_le (ha : 0 < A) (e : Rises W) : ∑ f, nearby e f ≤ 512 * budget A e ^ 36 :=
  LocalBond.link_mass (Edge.bulk_four W).toLocalRule ha (rooted e)

theorem near_tail (ha : 0 < A) (hh : h = ex ∨ h = ey) (hb : ∀ g, |b g| ≤ M) (L : ℕ)
    (e f : Rises W) :
    (if Remote e f then 0 else tailRow L h b e f) ≤
      nearby e f * ((3+2*M)^2 * budget A e ^ 6) := by
  have hn := mul_nonneg (nearby_nn e f)
    (mul_nonneg (sq_nonneg (3+2*M)) (by positivity : 0 ≤ budget A e ^ 6))
  split
  · exact hn
  next hr =>
    by_cases hm : missed L e f = 0
    · rw [tailRow,hm,mul_zero,zero_mul]
      exact hn
    have hk := ((missed_nn ..).lt_of_ne (Ne.symm hm)).trans_le (missed_le ..)
    have hl : (L:ℝ) ≤ budget A e ^ 2 := le_of_not_ge (mt (near_exact ha hk hr) hm)
    have he : ¬LocalBond.atHome e f := by
      rintro (rfl|h)
      · simp [bond,Network.link] at hk
      exact hr h
    rw [nearby,ite_eq_right he,tailRow,← sq_abs]
    exact (mul_le_mul (mul_le_mul hl (missed_le ..) (missed_nn ..) (sq_nonneg _))
      (pow_le_pow_left₀ (abs_nonneg _) (test_le ha hh hb hk) 2) (sq_nonneg _)
      (mul_nonneg (sq_nonneg _) hk.le)).trans_eq (by ring)

theorem near_sum (ha : 0 < A) (hh : h = ex ∨ h = ey) (hb : ∀ g, |b g| ≤ M)
    (L : ℕ) (e : Rises W) :
    ∑ f, (if Remote e f then 0 else tailRow L h b e f) ≤
      (512 * (3+2*M)^2) * budget A e ^ 42 := by
  apply (sum_le_sum fun f _ => near_tail ha hh hb L e f).trans
  rw [← sum_mul]
  exact (mul_le_mul_of_nonneg_right (nearby_le ha _) (by positivity)).trans_eq (by ring)

theorem base_row (ha : 0 < A) (hh : h = ex ∨ h = ey) (e : Rises W) :
    ∑ f, bond e f * (testDiff h 0 e f)^2 ≤ (512 * 3^2) * budget A e ^ 40 := by
  apply le_trans (b:=∑ f, nearby e f * (3 * budget A e ^ 2)^2)
  · refine sum_le_sum fun f _ => ?_
    unfold nearby
    split
    · next hh => simp [testDiff,root_eq (LocalBond.same_mem hh)]
    rcases (bond_nn e f).eq_or_lt with h|h
    · rw [← h,zero_mul,zero_mul]
    rw [← sq_abs]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _)
      (by simpa only [mul_zero,add_zero] using
        test_le (e:=e) (f:=f) ha hh (b:=0) (M:=0) (by simp) h) 2) h.le
  rw [← sum_mul]
  exact (mul_le_mul_of_nonneg_right (nearby_le ha _) (sq_nonneg _)).trans_eq (by ring)

end Charges
end AlternatingHeight.Point.Cell
