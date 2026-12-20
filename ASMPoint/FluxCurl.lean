module

public import ASMPoint.Slow

/-! The skew part of a constant matrix drops out against the Green test. The
backward differences of the potential give an exact identity by summation
by parts. Local square-sum bounds then allow the slowly varying weights. -/

@[expose] public section
noncomputable section

open Filter ASM.Paper.Surface Finset
open scoped Topology Classical BigOperators
namespace AlternatingHeight.Point.Cell
open Heat Contour Moves Green

variable {t s : Lattice} {X : ℝ} {v : Centers} {f : Weights}

theorem potential_interior (M : Matrix2) (n : ℕ) (p : Lattice) :
    CompactAt (M.potential n p) p (2*Green.outer n-1) := by
  intro q hq
  have ho : 2*Green.outer n ≤ rad (q-p) := by omega
  have hi := (Nat.mul_le_mul_left 2 (width_outer n)).trans ho
  simp only [Matrix2.potential,Green.height,coneLog,disc,cone_zero ho,cone_zero hi,
    zero_mul,sub_zero,mul_zero]

theorem backward_taylor (M : Matrix2) (v : Centers) (ht : UnitDir t) :
    Tiny (fun n p => M.beta n (v n) t p +
      (M.potential n (v n) (p-t) - M.potential n (v n) p)) := by
  apply ((((M.taylor v ht).translate (-t)).add (M.slow v ht (-t))).neg).congr
  intro n p
  simp only [inc,← sub_eq_add_neg,sub_add_cancel]
  ring

theorem mixed_approximation (M : Matrix2) (ht : UnitDir t) (hs : UnitDir s)
    (h : ∀ᶠ n in atTop, LocalEnergy n (v n) (f n) X) :
    Tendsto (fun n => (∑ p ∈ Green.box n (v n), M.beta n (v n) t p * inc s (f n) p) +
      ∑ p ∈ Green.box n (v n), M.potential n (v n) p * inc t (inc s (f n)) p)
    atTop (𝓝 0) := by
  have he := (backward_taylor M v ht).vanish
    (s:=fun n => Green.box n (v n)) (g:=fun n => inc s (f n))
    (B:=(2*X)^2+1) (by positivity)
    (h.mono fun _ hn => (hn.difference hs).trans (le_add_of_nonneg_right zero_le_one))
  refine he.congr' (Eventually.of_forall fun n => ?_)
  have ho := outer_pos n
  have hh := parts (potential_interior M n (v n))
    (t:=t) (r:=2*Green.outer n) (by rw [unit_rad ht]; omega) (inc s (f n))
  simp only [add_mul,sum_add_distrib]
  exact congrArg (_ + ·) hh.symm

theorem skew_zero (M : Matrix2)
    (h : ∀ᶠ n in atTop, LocalEnergy n (v n) (f n) X) :
    Tendsto (fun n =>
      (∑ p ∈ Green.box n (v n), M.beta n (v n) ex p * inc ey (f n) p) -
      (∑ p ∈ Green.box n (v n), M.beta n (v n) ey p * inc ex (f n) p))
    atTop (𝓝 0) := by
  have hx : UnitDir ex := .inl rfl
  have hy : UnitDir ey := .inr (.inl rfl)
  have he := (mixed_approximation M hx hy h).sub (mixed_approximation M hy hx h)
  rw [sub_zero] at he
  refine he.congr' (Eventually.of_forall fun n => ?_)
  have hh : inc ex (inc ey (f n)) = inc ey (inc ex (f n)) := by
    ext p
    simp only [inc,add_right_comm p ex ey]
    ring
  simp only [hh,add_sub_add_right_eq_sub]

end AlternatingHeight.Point.Cell
