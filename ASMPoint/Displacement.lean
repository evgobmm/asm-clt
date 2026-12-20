module

public import ASMPoint.Site
public import ASMCLT.Heat.GridPinned

/-! Anchored positive association gives a direct second-moment bound for
centered height differences. It avoids a separate choice of a diagonal scale in (13.2). -/

@[expose] public section
noncomputable section

open ASM.Paper.Surface Finset Filter MeasureTheory
open scoped Classical Topology BigOperators
namespace AlternatingHeight.Point
open Heat Moves Contour Sweep

variable {n : ℕ} {p q : Lattice}

section

open Heat.Board

theorem split_covariance (S : Finset Lattice) (W : ASM n) (p q z : Lattice) :
    (𝔼 x : Board S W, Board.centered p q x * Board.centered q z x) ≤ 0 := by
  have hm (r : Lattice) (x y : Board S W) (e : anchored q x ≤ anchored q y) :
      Board.centered q r x ≤ Board.centered q r y :=
    sub_le_sub (Int.cast_le.mpr (e r)) le_rfl
  have h := anchored_fkg (S := S) (W := W) q (f := Board.centered p q) (g := Board.centered q z)
    (fun x y e => by rw [centered_swap p q, centered_swap p q]; exact neg_le_neg (hm p x y e))
    (hm z)
  simpa only [Board.centered,expect_sub_distrib,Fintype.expect_const,sub_self,zero_mul] using h

theorem split_disp (S : Finset Lattice) (W : ASM n) (p q z : Lattice) :
    (𝔼 x : Board S W, (Board.centered p z x)^2) ≤
    (𝔼 x : Board S W, (Board.centered p q x)^2) +
    (𝔼 x : Board S W, (Board.centered q z x)^2) := by
  have he (x : Board S W) : (Board.centered p z x)^2 = (Board.centered p q x)^2 +
      (Board.centered q z x)^2 + 2 * (Board.centered p q x * Board.centered q z x) := by
    rw [centered_add p q z]
    ring
  simp only [he, expect_add_distrib, ← mul_expect]
  linarith only [split_covariance S W p q z]

private theorem shorten (p q : Lattice) (hp : p ≠ q) :
    ∃ d, UnitDir d ∧ tax p q = tax (p+d) q + 1 := by
  by_cases hx : p.1 = q.1
  · have hy : p.2 ≠ q.2 := fun e => hp (Prod.ext hx e)
    rcases lt_or_gt_of_ne hy with h | h
    · exact ⟨ey,.inr (.inl rfl),by simp only [tax,ey,Prod.fst_add,Prod.snd_add,abs_eq_max_neg]; omega⟩
    · exact ⟨-ey,.inr (.inr (.inr rfl)),by simp [tax,ey,abs_eq_max_neg]; omega⟩
  rcases lt_or_gt_of_ne hx with h | h
  · exact ⟨ex,.inl rfl,by simp only [tax,ex,Prod.fst_add,Prod.snd_add,abs_eq_max_neg]; omega⟩
  · exact ⟨-ex,.inr (.inr (.inl rfl)),by simp [tax,ex,abs_eq_max_neg]; omega⟩

theorem disp_second (S : Finset Lattice) (W : ASM n) (p q : Lattice) :
    (𝔼 x : Board S W, (Board.centered p q x)^2) ≤ (tax p q:ℝ) := by
  induction hk : (tax p q).toNat using Nat.strong_induction_on generalizing p with
  | h k ih =>
    by_cases he : p = q
    · subst p
      simp [tax]
    obtain ⟨d,hd,ed⟩ := shorten p q he
    have hi : 0 ≤ tax (p+d) q := add_nonneg (abs_nonneg _) (abs_nonneg _)
    apply (split_disp S W p (p+d) q).trans
    have e := ih (tax (p+d) q).toNat (by omega) (p+d) rfl
    have h₀ : (𝔼 x : Board S W, (Board.centered p (p+d) x)^2) ≤ 1 := by
      apply expect_le univ_nonempty
      intro x _
      simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) (centered_step p hd x) 2
    rw [ed, Int.cast_add, Int.cast_one, add_comm (↑(tax (p+d) q) : ℝ)]
    exact add_le_add h₀ e

end

def latticeHeight (p : Lattice) (M : ASM n) : ℝ :=
  (table M p:ℝ) - ∫ B, (table B p:ℝ) ∂uniform n

theorem board_integral (W : ASM n) (g : ASM n → ℝ) :
    (∫ M, g M ∂uniform n) = 𝔼 x : Board (sites n) W, g x.val := by
  rw [Board.full_mean W, Fintype.expect_eq_sum_div_card]

theorem board_difference (p q : Lattice) (W : ASM n) (x : Board (sites n) W) :
    latticeHeight q x.val - latticeHeight p x.val = Board.centered p q x := by
  simp only [latticeHeight, board_integral W, Board.centered, Board.disp, Board.anchored,
    Int.cast_sub, expect_sub_distrib]
  ring

theorem lattice_difference (p q : Lattice) (n : ℕ) :
    (∫ M, (latticeHeight q M - latticeHeight p M)^2 ∂uniform n) ≤ (tax p q:ℝ) := by
  let W : ASM n := Classical.arbitrary _
  rw [board_integral W]
  simp_rw [board_difference]
  exact disp_second _ _ _ _

end AlternatingHeight.Point
