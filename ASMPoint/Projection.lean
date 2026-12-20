module

public import ASMPoint.Ensemble

/-! Project labels on the entire graph of modifications within a finite tile. Conditional averaging is a contraction on differences. -/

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
variable {e f : Rises W} {e' f' : Rises V}

abbrev Labels {n : ℕ} (W : ASM n) := Rises W → ℝ
abbrev Data {n : ℕ} (W : ASM n) := Frame W → Labels W

namespace Ensemble

variable {A : Ensemble W} {H : Data W} {F G : Frame W → ℝ} {s t : ℝ}

theorem conditional_const (hx : X ∈ A.space) (r : ℕ) (t : ℝ) :
    A.conditional r X (fun _ => t) = t := by
  rw [conditional,← sum_mul]
  exact mul_div_cancel_left₀ _ (total_pos hx r).ne'

theorem conditional_sub (A : Ensemble W) (X : Frame W) (r) (F G : Frame W → ℝ) :
    A.conditional r X (fun Y => F Y - G Y) = A.conditional r X F - A.conditional r X G := by
  simp only [conditional,mul_sub,sum_sub_distrib,sub_div]

theorem conditional_mul (A : Ensemble W) (X : Frame W) (r) (F : Frame W → ℝ) (s : ℝ) :
    A.conditional r X (fun Y => s * F Y) = s * A.conditional r X F := by
  rw [conditional,conditional,←mul_div_assoc,mul_sum]
  exact congrArg (· / _) (sum_congr rfl (fun _ _ => mul_left_comm _ _ _))

theorem conditional_le (hx : X ∈ A.space) (h : ∀ Y ∈ A.group r X, F Y ≤ G Y) :
    A.conditional r X F ≤ A.conditional r X G := by
  apply div_le_div_of_nonneg_right _ (total_pos hx r).le
  exact sum_le_sum fun _ hy => mul_le_mul_of_nonneg_left (h _ hy) (weight_pos (mem.mp hy).1).le

theorem conditional_sq (hx : X ∈ A.space) (r : ℕ) (F : Frame W → ℝ) :
    (A.conditional r X F)^2 ≤ A.conditional r X (fun Y => F Y ^ 2) := by
  let c := A.conditional r X F
  have hi : A.conditional r X (fun Y => 2*c*F Y - c^2) ≤
      A.conditional r X (fun Y => F Y^2) :=
    conditional_le hx fun Y _ => by nlinarith only [sq_nonneg (F Y - c)]
  rw [conditional_sub, conditional_mul,conditional_const hx] at hi
  have hv : c^2 = 2*c*c - c^2 := by ring
  exact hv.le.trans hi

theorem conditional_congr (h : ∀ Y ∈ A.group r X, F Y = G Y) :
    A.conditional r X F = A.conditional r X G :=
  congrArg (· / _) (sum_congr rfl fun Y hy => congrArg (A.weight Y * ·) (h Y hy))

theorem law_pair (A : Ensemble W) (r) (F G : Frame W → ℝ)
    (h : ∀ X ∈ A.space, ∀ Y ∈ A.group r X, F X = F Y) :
    A.law (fun X => F X * A.conditional r X G) = A.law (fun X => F X * G X) := by
  refine Eq.trans (b:=A.law (fun X => A.conditional r X (fun Y => F Y * G Y))) ?_
    (A.fold r _)
  exact law_congr fun X hx => (A.conditional_mul X r G (F X)).symm.trans
    (conditional_congr fun Y hy => by rw [h _ hx _ hy])

def seen (X : Frame W) (e : Rises W) (H : Data W) (Y : Frame W) :=
  if h : ∃ e', Twin X Y e e' then H Y h.choose else 0

def project (A : Ensemble W) (r : ℕ) (H : Data W) (X : Frame W) (e : Rises W) :=
  A.conditional r X (seen X e H)

theorem seen_eq {Y : Frame W} {g : Rises W} (h : Twin X Y e g) (H : Data W) :
    seen X e H Y = H Y g := by
  have he := Exists.intro (p:=fun g => Twin X Y e g) g h
  rw [seen,dite_eq_left he,(he.choose_spec.eq h).mp rfl]

theorem project_eq {Y : Frame W} {g : Rises W} (h : Match r X Y) (he : Twin X Y e g)
    (A : Ensemble W) (H : Data W) :
    A.project r H X e = A.project r H Y g := by
  have hs : seen X e H = seen Y g H := by
    ext Z
    by_cases hh : ∃ t, Twin X Z e t
    · rw [seen_eq hh.choose_spec,seen_eq (he.symm.trans hh.choose_spec)]
    have h' : ¬∃ t, Twin Y Z g t := by rintro ⟨t,ht⟩; exact hh ⟨t,he.trans ht⟩
    rw [seen,seen,dite_eq_right hh,dite_eq_right h']
  rw [project,project,conditional,conditional,total,total,group_eq h.eq,hs]
end Ensemble

end Cell
end AlternatingHeight.Point
