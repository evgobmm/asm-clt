module

public import ASMPoint.FluxRemainder
public import ASMPoint.FluxRows

/-! Pointwise control of the Taylor remainder on a link. Opposite sides of
a remote commuting square have the same root, so their remainder is zero. -/

@[expose] public section
noncomputable section

open Filter ASM.Paper.Surface Finset
open scoped Topology Classical BigOperators
namespace AlternatingHeight.Point.Cell.Taylor
open Heat Contour Moves Green

variable {n A : ℕ} {W : ASM n} {e g : Rises W} {f a b : Weights}

def residue (f a b : Weights) (e g : Rises W) :=
  rem f a b (root g - root e) n (root e)

def cost (f a b : Weights) (e g : Rises W) :=
  bond e g * (residue f a b e g ^ 2 + residue f a b g e ^ 2)

theorem cost_nn (f a b : Weights) (e g : Rises W) : 0 ≤ cost f a b e g :=
  mul_nonneg (bond_nn ..) (add_nonneg (sq_nonneg _) (sq_nonneg _))

theorem same_root (h : root e = root g) (f a b : Weights) : residue f a b e g = 0 := by
  simp [residue,rem,error,h,inc]

theorem home_cost (h : LocalBond.atHome e g) (f a b : Weights) : cost f a b e g = 0 := by
  have he := root_eq (LocalBond.same_mem h)
  simp only [cost,same_root he,same_root he.symm,zero_pow (by decide : 2 ≠ 0),add_zero,mul_zero]

theorem offset_site (e g : Rises W) : root g - root e ∈ Sweep.square 0 n := by
  have h₁ := Moves.interior.mp (root_site e)
  have h₂ := Moves.interior.mp (root_site g)
  simp only [radius,sub_zero,rad,Prod.fst_sub,Prod.snd_sub]
  omega

theorem offset_span (hA : 0 < A) (h : 0 < bond e g) :
    span (root g - root e) ≤ 3 * (Edge.budget A e.lo.val (root e) : ℝ)^2 := by
  have hh := (Edge.bulk_four W).link_range_side hA (rooted e)
    (x:=e.lo) (.inl rfl) h (rooted g)
  have hn := one_le_pow₀ (budget_high hA e.lo (root e)) (n:=2)
  rw [radius,rad] at hh
  unfold span
  exact_mod_cast (show (root g - root e).1.natAbs + (root g - root e).2.natAbs + 1 ≤
    3 * (Edge.budget A e.lo.val (root e))^2 by omega)

theorem residue_bound (f a b : Weights) (e g : Rises W) :
    residue f a b e g ^ 2 + residue f a b g e ^ 2 ≤
      span (root g-root e)^6 * envelope f a b n (root e) := by
  have he := Finset.single_le_sum (f:=fun t => both f a b t n (root e) / span t ^ 6)
    (fun _ _ => div_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))
      (by positivity)) (offset_site e g)
  rw [div_le_iff₀' (pow_pos (span_pos _) _)] at he
  simp only [both,add_sub_cancel,neg_sub] at he
  exact he

def rowBound (f a b : Weights) (n : ℕ) (p : Lattice) :=
  (512 * 3^6) * envelope f a b n p

theorem row_le (hA : 0 < A) (f a b : Weights) (e : Rises W) :
    (∑ g, cost f a b e g) ≤
      (Edge.budget A e.lo.val (root e):ℝ)^48 * rowBound f a b n (root e) := by
  let D := (Edge.budget A e.lo.val (root e):ℝ)
  let L := envelope f a b n (root e)
  have hn : 0 ≤ L := envelope_nn ..
  have h (g : Rises W) : cost f a b e g ≤
      (if LocalBond.atHome e g then 0 else bond e g) * ((3*D^2)^6*L) := by
    split
    · next h => rw [home_cost h,zero_mul]
    rcases (bond_nn e g).eq_or_lt with h|h
    · rw [cost,← h,zero_mul,zero_mul]
    exact mul_le_mul_of_nonneg_left ((residue_bound f a b e g).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (span_pos _).le (offset_span hA h) 6)
        hn)) h.le
  apply (sum_le_sum fun g _ => h g).trans
  rw [← sum_mul]
  apply (mul_le_mul_of_nonneg_right
    (LocalBond.link_mass (Edge.bulk_four W).toLocalRule hA (rooted e))
      (show 0 ≤ (3*D^2)^6 * L by positivity)).trans_eq
  unfold D L rowBound
  ring

end AlternatingHeight.Point.Cell.Taylor
