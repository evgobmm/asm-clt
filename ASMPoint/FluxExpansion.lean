module

public import ASMPoint.SubCentered
public import ASMPoint.FluxDuality

/-! Reindexing the weighted average over local frames by displacement
from each marked root. No edge correction is needed for a diffuse weight. -/

@[expose] public section
noncomputable section

open Filter ASM.Paper.Surface Finset
open scoped Topology Classical BigOperators
namespace AlternatingHeight.Point.Cell
open Heat Contour Moves Green

namespace Centering
open Sublinear

variable {n k r R L D : ℕ} {V : ASM n} {W : Background} {ω : Ultrafilter ℕ}
  {z : Plane} {α : Fin k → Weights} {Q : Fin k → Field W} {P : Plan} {κ : ℝ}
  {h t : Lattice} {b : Field W} {A : Ensemble V} {e f : Rises V}

theorem roots_at (p : Lattice) (R : ℕ) (F : Frame V → Labels V) :
    (∑ x, ∑ e ∈ active (p,x) R, F (p,x) e) =
      ∑ e, if root e ∈ Sweep.square p R ∧ #e.support ≤ R then F (p,e.lo) e else 0 := by
  simp only [active,sum_filter,ite_and]
  rw [sum_comm]
  simp
  refine sum_congr rfl fun e _ => ?_
  by_cases h : Scope (p,e.lo) R e
  · rw [ite_eq_left h,ite_eq_left h.1,ite_eq_left h.2]
  rw [ite_eq_right h]
  split_ifs <;> simp_all [Scope]

theorem sites_at (hi : ∀ p, 0 < sigma α n p → p ∈ (mixture W α D n).sites)
    (e : Rises (W n)) (R : ℕ) (F : Lattice → ℝ) :
    (∑ p ∈ (mixture W α D n).sites, sigma α n p *
      (if root e ∈ Sweep.square p R then F p else 0)) =
        ∑ t ∈ Sweep.square 0 R, sigma α n (root e+t) * F (root e+t) := by
  have hi' : ∀ p, p ∉ (mixture W α D n).sites → sigma α n p = 0 :=
    fun p hp => le_antisymm (not_lt.mp (mt (hi p) hp)) (sigma_nn ..)
  let f := fun p => sigma α n p * F p
  let g := fun t => root e + t
  change _ = ∑ t ∈ Sweep.square 0 R, f (g t)
  rw [← sum_image (show Set.InjOn g (↑(Sweep.square 0 R)) from
    (add_right_injective (root e)).injOn)]
  have mem (p) : p ∈ (Sweep.square 0 R).image g ↔ root e ∈ Sweep.square p R := by
    rw [mem_image]
    constructor
    · rintro ⟨t,ht,rfl⟩
      simp only [g,Sweep.mem_square,Prod.fst_add,Prod.snd_add,Prod.fst_zero,Prod.snd_zero,
        abs_le] at ht ⊢
      omega
    intro hp
    exact ⟨p-root e,by
      simp only [Sweep.mem_square,Prod.fst_sub,Prod.snd_sub,Prod.fst_zero,Prod.snd_zero,
        abs_le] at hp ⊢
      omega,add_sub_cancel ..⟩
  apply sum_congr_of_eq_on_inter
  · intro p _ hp
    rw [ite_eq_right (mt (mem p).mpr hp),mul_zero]
  · intro p _ hp
    simp only [f,hi' _ hp,zero_mul]
  intro p _ hp
  rw [ite_eq_left ((mem p).mp hp)]

def shifted (L : ℕ) (α : Fin k → Weights) (h : Lattice) (b : Labels V)
    (H : Data V) (t : Lattice) :=
  (∑ e, ∑ f, sigma α n (root e+t) *
    (H (root e+t,e.lo) e - H (root e+t,e.lo) f) * finiteLink L h b e f) /
      (Fintype.card (States V) : ℝ)

theorem expand (hi : ∀ p, 0 < sigma α n p → p ∈ (mixture W α D n).sites)
    (hR : L ≤ R) (h : Lattice) (b : Labels (W n)) (H : Data (W n)) :
    centerPair L R h b (mixture W α D n) H =
      𝔼 t ∈ Sweep.square 0 R, shifted L α h b H t := by
  let F : Frame (W n) → Labels (W n) := fun X e =>
    ∑ f, (H X e - H X f) * finiteLink L h b e f
  have he (X : Frame (W n)) (e : Rises (W n)) (hg : R < #e.support) : F X e = 0 := by
    have hi : ¬ #e.support ≤ L := by omega
    simp [F,finiteLink,hi]
  have ht (p : Lattice) : (∑ x, ∑ e ∈ active (p,x) R, F (p,x) e) =
      ∑ e, if root e ∈ Sweep.square p R then F (p,e.lo) e else 0 := by
    rw [roots_at]
    refine sum_congr rfl fun e _ => ?_
    by_cases hl : #e.support ≤ R
    · simp [hl]
    simp [he _ e (lt_of_not_ge hl)]
  rw [centerPair,law_at,expect_eq_sum_div_card,area_eq]
  change (∑ p ∈ (mixture W α D n).sites, sigma α n p *
    (𝔼 x, ∑ e ∈ active (p,x) R, F (p,x) e)) / area R = _
  simp only [Fintype.expect_eq_sum_div_card,ht,← mul_div_assoc,← sum_div,mul_sum]
  refine congrArg (· / area R) ?_
  simp only [shifted,← sum_div]
  refine congrArg (· / _) ?_
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  rw [sites_at hi e R (fun p => F (p,e.lo) e)]
  simp only [F,mul_sum,mul_assoc]

end Centering
end AlternatingHeight.Point.Cell
