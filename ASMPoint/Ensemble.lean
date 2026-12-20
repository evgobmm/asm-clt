module

public import ASMPoint.View

/-! A finite ensemble of conditional expectations. Sampling weights depend on position alone, so every legal change at a fixed position preserves weight. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ASM.Paper.Surface Finset
open scoped Topology Classical BigOperators
namespace AlternatingHeight.Point
open Heat Contour Moves Embed SmoothGrid

namespace Cell

variable {n m l r k : ℕ} {W : ASM n} {V : ASM m} {U : ASM l}
  {X : Frame W} {Y : Frame V} {Z : Frame U}
  {a b c d : States W} {a' b' c' d' : States V} {p q : Lattice}

structure Ensemble {n : ℕ} (W : ASM n) where
  sites : Finset Lattice
  w : Lattice → ℝ
  pos : ∀ p ∈ sites, 0 < w p
  D : ℕ
  wide : ∀ p ∈ sites, Sweep.square p (D+1) ⊆ Moves.box n

namespace Ensemble
variable {A : Ensemble W}

def space (A : Ensemble W) : Finset (Frame W) := A.sites ×ˢ univ

theorem present : X ∈ A.space ↔ X.1 ∈ A.sites := by simp [space]

theorem allowed (hx : X ∈ A.space) (hr : r ≤ A.D) : Wide X r :=
  Wide.iff.mpr ((square_sub X.1 (Nat.succ_le_succ hr)).trans (A.wide X.1 (present.mp hx)))

theorem reset_mem (hx : X ∈ A.space) (a : States W) : reset X a ∈ A.space := present.mpr ((present (X:=X)).mp hx)

def group (A : Ensemble W) (r : ℕ) (X : Frame W) :=
  A.space.filter fun Y => localTile X (r+1) = localTile Y (r+1)

theorem mem {X Y : Frame W} :
    Y ∈ A.group r X ↔ Y ∈ A.space ∧ localTile X (r+1) = localTile Y (r+1) :=
  mem_filter

theorem matching {X Y : Frame W} (hr : r ≤ A.D) (hx : X ∈ A.space) (hy : Y ∈ A.group r X) :
    Match r X Y :=
  ⟨allowed hx hr,allowed (mem.mp hy).1 hr,(mem.mp hy).2⟩

theorem group_eq {X Y : Frame W} (h : localTile X (r+1) = localTile Y (r+1)) :
    A.group r X = A.group r Y := by simp only [group,h]

def weight (A : Ensemble W) (X : Frame W) := A.w X.1

def total (A : Ensemble W) (r : ℕ) (X : Frame W) := ∑ Y ∈ A.group r X, A.weight Y

theorem weight_pos (h : X ∈ A.space) : 0 < A.weight X := A.pos _ (present.mp h)

theorem total_pos (h : X ∈ A.space) (r) : 0 < A.total r X :=
  sum_pos (fun _ hy => weight_pos (mem.mp hy).1) ⟨X,mem.mpr ⟨h,rfl⟩⟩

def law (A : Ensemble W) (f : Frame W → ℝ) :=
  ∑ X ∈ A.space, A.weight X * f X

def conditional (A : Ensemble W) (r : ℕ) (X : Frame W) (f : Frame W → ℝ) :=
  (∑ Y ∈ A.group r X, A.weight Y * f Y) / A.total r X

theorem law_congr {f g : Frame W → ℝ} (h : ∀ X ∈ A.space, f X = g X) :
    A.law f = A.law g :=
  sum_congr rfl (fun X hx => congrArg _ (h X hx))

theorem law_le {f g : Frame W → ℝ} (h : ∀ X ∈ A.space, f X ≤ g X) :
    A.law f ≤ A.law g :=
  sum_le_sum (fun X hx => mul_le_mul_of_nonneg_left (h X hx) (weight_pos hx).le)

theorem law_sum (A : Ensemble W) (f : Frame W → ℝ) :
    A.law f = ∑ p ∈ A.sites, A.w p * ∑ x, f (p,x) := by
  rw [law,space,sum_product]
  exact sum_congr rfl fun p _ => by rw [mul_sum]; rfl

theorem law_const (A : Ensemble W) (t : ℝ) :
    A.law (fun _ => t) = A.law (fun _ => 1) * t := by simp [law,sum_mul]

theorem law_add (A : Ensemble W) (f g : Frame W → ℝ) :
    A.law (fun X => f X + g X) = A.law f + A.law g := by simp [law,mul_add,sum_add_distrib]

theorem law_sub (A : Ensemble W) (f g : Frame W → ℝ) :
    A.law (fun X => f X - g X) = A.law f - A.law g := by simp [law,mul_sub,sum_sub_distrib]

theorem law_mul (A : Ensemble W) (t : ℝ) (f : Frame W → ℝ) :
    A.law (fun X => t * f X) = t * A.law f := by
  simp only [law,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem fold (A : Ensemble W) (r) (f : Frame W → ℝ) :
    A.law (fun X => A.conditional r X f) = A.law f := by
  have hf (X : Frame W) : A.conditional r X f =
      ∑ Y ∈ A.space, if localTile Y (r+1) = localTile X (r+1)
        then A.weight Y * f Y / A.total r Y else 0 := by
    rw [conditional,group,sum_div,sum_filter]
    apply sum_congr rfl
    intro Y _
    by_cases h : localTile X (r+1) = localTile Y (r+1)
    · rw [ite_eq_left h,ite_eq_left h.symm,total,group_eq h,total]
    rw [ite_eq_right h,ite_eq_right (Ne.symm h)]
  simp only [law,hf,mul_sum,mul_ite,mul_zero]
  rw [sum_comm]
  apply sum_congr rfl
  intro X hx
  rw [← sum_filter,← sum_mul]
  exact mul_div_cancel₀ _ (total_pos hx r).ne'

end Ensemble

end Cell
end AlternatingHeight.Point
